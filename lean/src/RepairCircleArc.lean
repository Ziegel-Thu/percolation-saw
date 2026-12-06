import RepairLatticeSegments
import RepairDiskCompact

namespace Q23.Repair

/-- A concrete directed arc of the actual lattice circle. Raw finite-index
construction only: no Jordan separation, endpoint repair, or probability input. -/
theorem lattice_circle_arc_indices (C : EndpointLatticeCircle) (i j : Fin C.length) :
    ∃ m : ℕ, ∃ ρ : SAW (C.vertex i) m,
      ρ.vertices (Fin.last m) = C.vertex j ∧
      Set.range ρ.vertices ⊆ Set.range C.vertex ∧
      ∀ e ∈ walkEdges ρ, ∃ k : Fin C.length,
        e = edgeOfAdjacent (C.vertex k)
          (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k))
          (C.adjacent k) := by
  classical
  have hL : 0 < C.length := by have := C.length_ge_four; omega
  letI : NeZero C.length := ⟨by omega⟩
  let d : ℕ := (j.val + C.length - i.val) % C.length
  have hdlt : d < C.length := Nat.mod_lt _ hL
  have hdsub : d = (j - i).val := by
    dsimp [d]
    rw [Fin.val_sub]
    congr 1
    have := i.isLt
    omega
  let f : Fin (d + 1) → Fin C.length := fun t =>
    i + ⟨t.val, by have := t.isLt; omega⟩
  have fval (t : Fin (d + 1)) : (f t).val = (i.val + t.val) % C.length := by
    simp only [f, Fin.val_add]
  have fdist (t : Fin (d + 1)) : (f t - i).val = t.val := by
    simp [f]
  have finj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have h := congrArg (fun x : Fin C.length => (x - i).val) hab
    simpa only [fdist] using h
  have ffirst : f 0 = i := by
    simp [f]
  have flast : f (Fin.last d) = j := by
    have heq : (⟨d, hdlt⟩ : Fin C.length) = j - i := Fin.ext hdsub
    dsimp [f]
    rw [heq]
    simp
  have fstep (t : Fin d) :
      f t.succ = cycleNext C.length hL (f t.castSucc) := by
    apply Fin.ext
    simp only [fval, cycleNext, Fin.val_mk, Fin.val_succ, Fin.val_castSucc]
    simp only [Nat.mod_add_mod, Nat.add_assoc]
  let ρ : SAW (C.vertex i) d := {
    vertices := fun t => C.vertex (f t)
    start := congrArg C.vertex ffirst
    adjacent := by
      intro t
      rw [fstep t]
      exact C.adjacent (f t.castSucc)
    injective := C.vertex_injective.comp finj }
  refine ⟨d, ρ, ?_, ?_, ?_⟩
  · exact congrArg C.vertex flast
  · rintro x ⟨t, rfl⟩
    exact ⟨f t, rfl⟩
  · intro e he
    change e ∈ Finset.univ.image (fun t : Fin d =>
      edgeOfAdjacent (ρ.vertices t.castSucc) (ρ.vertices t.succ) (ρ.adjacent t)) at he
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp he
    refine ⟨f t.castSucc, ?_⟩
    simpa only [ρ, fstep] using ht.symm

theorem EndpointLatticeCircle.vertex_on_boundary (C : EndpointLatticeCircle)
    (i : Fin C.length) : endpointVertexPoint (C.vertex i) ∈ C.disk.boundary := by
  rw [← C.trace_eq_boundary]
  exact ⟨i, left_mem_segment ℝ _ _⟩

theorem EndpointLatticeCircle.lattice_boundary_vertex (C : EndpointLatticeCircle)
    (x : Vertex) (hx : endpointVertexPoint x ∈ C.disk.boundary) :
    ∃ i : Fin C.length, C.vertex i = x := by
  rw [← C.trace_eq_boundary] at hx
  obtain ⟨i, hi⟩ := hx
  rcases lattice_vertex_on_segment_endpoint x _ _ (C.adjacent i) hi with h | h
  · exact ⟨i, h.symm⟩
  · exact ⟨cycleNext C.length (by have := C.length_ge_four; omega) i, h.symm⟩

theorem EndpointLatticeCircle.edgeTrace_boundary (C : EndpointLatticeCircle)
    (k : Fin C.length) :
    endpointEdgeTrace (edgeOfAdjacent (C.vertex k)
      (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k))
      (C.adjacent k)) ⊆ C.disk.boundary := by
  intro p hp
  obtain ⟨a, b, he, hseg⟩ := hp
  change s(C.vertex k, C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k)) = s(a, b) at he
  rw [← C.trace_eq_boundary]
  refine ⟨k, ?_⟩
  rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [ha, hb] using hseg
  · simpa only [ha, hb, segment_symm] using hseg

/-- Shared actual open circle arc used by the IO/OO endpoint cases. The only
raw children are lattice boundary incidence and the concrete directed arc. -/
theorem lattice_circle_arc (ω : Environment) (C : EndpointLatticeCircle) (x y : Vertex)
    (hopen : C.isOpen ω)
    (hx : endpointVertexPoint x ∈ C.disk.boundary)
    (hy : endpointVertexPoint y ∈ C.disk.boundary) :
    ∃ m : ℕ, ∃ ρ : SAW x m,
      ρ.vertices (Fin.last m) = y ∧
      (∀ i, endpointVertexPoint (ρ.vertices i) ∈ C.disk.boundary) ∧
      isOpenWalk ω ρ ∧
      (∀ e ∈ walkEdges ρ, endpointEdgeTrace e ⊆ C.disk.closedDisk) := by
  obtain ⟨i, rfl⟩ := C.lattice_boundary_vertex x hx
  obtain ⟨j, rfl⟩ := C.lattice_boundary_vertex y hy
  obtain ⟨m, ρ, hend, hvertices, hedges⟩ := lattice_circle_arc_indices C i j
  refine ⟨m, ρ, hend, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨k, hk⟩ := hvertices ⟨t, rfl⟩
    rw [← hk]
    exact C.vertex_on_boundary k
  · intro e he
    obtain ⟨k, rfl⟩ := hedges e he
    exact hopen k
  · intro e he p hp
    obtain ⟨k, rfl⟩ := hedges e he
    obtain ⟨u, _hu, hup⟩ := C.edgeTrace_boundary k hp
    exact ⟨u, hup⟩

end Q23.Repair

#print axioms Q23.Repair.lattice_circle_arc_indices
#print axioms Q23.Repair.lattice_circle_arc
