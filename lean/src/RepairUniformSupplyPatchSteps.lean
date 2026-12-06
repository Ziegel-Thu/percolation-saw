import RepairUniformSupplyRoutePieces

namespace Q23.Repair

/-- The undirected coarse edge equipped with the direction used by the
coarse path. Its two port labels are never identified. -/
structure UniformSupplyPatchStep {V : Set Vertex} (a b : V) where
  edge : UniformSupplyPatchEdge V
  forward : Bool
  start_eq : (if forward then edge.start else edge.finish) = a
  finish_eq : (if forward then edge.finish else edge.start) = b

theorem uniformSupply_coarse_step_exists {V : Set Vertex} (a b : V)
    (h : latticeAdj a.val b.val) : Nonempty (UniformSupplyPatchStep a b) := by
  have dir0 (u : Vertex) : uniformSupplyUnitEnd u 0 = (u.1+1,u.2) := rfl
  have dir1 (u : Vertex) : uniformSupplyUnitEnd u 1 = (u.1,u.2+1) := rfl
  have e1 : Int.natAbs (a.val.1-b.val.1) ≤ 1 := by unfold latticeAdj at h; omega
  have e2 : Int.natAbs (a.val.2-b.val.2) ≤ 1 := by unfold latticeAdj at h; omega
  have d1 : |a.val.1-b.val.1| ≤ 1 := by
    have hh : (Int.natAbs (a.val.1-b.val.1) : ℤ) ≤ 1 := by exact_mod_cast e1
    simpa only [Int.natCast_natAbs] using hh
  have d2 : |a.val.2-b.val.2| ≤ 1 := by
    have hh : (Int.natAbs (a.val.2-b.val.2) : ℤ) ≤ 1 := by exact_mod_cast e2
    simpa only [Int.natCast_natAbs] using hh
  obtain ⟨d1l,d1u⟩ := abs_le.mp d1
  obtain ⟨d2l,d2u⟩ := abs_le.mp d2
  have hz : Int.natAbs (a.val.1-b.val.1) = 0 ∨ Int.natAbs (a.val.2-b.val.2) = 0 := by
    unfold latticeAdj at h
    omega
  have ne : a.val ≠ b.val := by
    intro he
    simp [latticeAdj,he] at h
  have ee : a.val.1 = b.val.1 ∨ a.val.2 = b.val.2 := by
    simpa only [Int.natAbs_eq_zero, sub_eq_zero] using hz
  have cm (u v : V) (dir : Fin 2) (hu : uniformSupplyUnitEnd u.val dir = v.val) :
      ∃ e : UniformSupplyPatchEdge V, e.start = u ∧ e.finish = v := by
    let e : UniformSupplyPatchEdge V := ⟨(u.val,dir),u.property,hu ▸ v.property⟩
    exact ⟨e,rfl,Subtype.ext hu⟩
  have make (dir : Fin 2)
      (he : uniformSupplyUnitEnd a.val dir = b.val ∨ uniformSupplyUnitEnd b.val dir = a.val) :
      Nonempty (UniformSupplyPatchStep a b) := by
    rcases he with h|h
    · obtain ⟨e,ha,hb⟩ := cm a b dir h
      exact ⟨⟨e,true,ha,hb⟩⟩
    · obtain ⟨e,hb,ha⟩ := cm b a dir h
      exact ⟨⟨e,false,ha,hb⟩⟩
  rcases ee with he|he
  · apply make 1
    have hn : a.val.2 ≠ b.val.2 := fun hh => ne (Prod.ext he hh)
    rw [dir1,dir1]
    by_cases hh : a.val.2 < b.val.2
    · left; exact Prod.ext he (by omega)
    · right; exact Prod.ext he.symm (by omega)
  · apply make 0
    have hn : a.val.1 ≠ b.val.1 := fun hh => ne (Prod.ext hh he)
    rw [dir0,dir0]
    by_cases hh : a.val.1 < b.val.1
    · left; exact Prod.ext (by omega) he
    · right; exact Prod.ext (by omega) he.symm

theorem UniformSupplyPatchStep.actual_route {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) {a b : V}
    (U : UniformSupplyPatchStep a b) :
    ∃ m : ℕ, ∃ P : SAW (M.port (U.edge,!U.forward)) m,
      0 < m ∧ P.vertices (Fin.last m) = M.port (U.edge,U.forward) ∧
      isOpenWalk ω P ∧ endpointWalkTrace P = (M.connector U.edge).trace := by
  rcases U with ⟨e,f,ha,hb⟩
  let C := M.connector e
  have hlen : 0 < C.t.val-C.s.val := by have := C.st; omega
  obtain ⟨P,hfin,hopen,htrace⟩ := C.actual_piece
  cases f
  · change ∃ m : ℕ, ∃ P : SAW (C.walk.vertices C.t) m,
      0 < m ∧ P.vertices (Fin.last m) = C.walk.vertices C.s ∧
      isOpenWalk ω P ∧ endpointWalkTrace P = C.trace
    obtain ⟨Q,hq,hV,hE⟩ := endpoint_ii_reverse P
    have hQO : isOpenWalk ω Q := fun e he => hopen e (hE ▸ he)
    have hqt : endpointWalkTrace Q = C.trace := by
      rw [← htrace,uniformSupply_trace_eq_physical_support,
        uniformSupply_trace_eq_physical_support,hV,hE]
    let Q' : SAW (C.walk.vertices C.t) (C.t.val-C.s.val) := hfin ▸ Q
    refine ⟨_,Q',hlen,?_⟩
    generalize C.walk.vertices C.t = v at hfin Q' ⊢
    cases hfin
    exact ⟨hq,hQO,hqt⟩
  · exact ⟨_,P,hlen,hfin,hopen,htrace⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_coarse_step_exists
#print axioms Q23.Repair.UniformSupplyPatchStep.actual_route
