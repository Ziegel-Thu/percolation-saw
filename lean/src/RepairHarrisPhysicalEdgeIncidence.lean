import RepairHarrisCommonExitProper

open Set
namespace Q23.RepairPercolation.Harris
noncomputable section

private def hs (d : Bool) : ℝ := if d then 1/2 else 0

private theorem phy (d : Bool) (v : Vertex) : exitPoint d v = ((v.1 : ℝ)+hs d,(v.2 : ℝ)+hs d) := by
  cases d <;> simp [exitPoint,hs]

/-- The unoriented label has an exact physical line-segment carrier. -/
def physicalBondSegment (d : Bool) (e : Edge) : Set ExitPlane :=
  Sym2.lift ⟨fun x y => segment ℝ (exitPoint d x) (exitPoint d y),
    fun x y => segment_symm ℝ (exitPoint d x) (exitPoint d y)⟩ e.val

theorem physicalBondSegment_pair (d : Bool) (x y : Vertex) (h : latticeAdj x y) :
    physicalBondSegment d (edgeOfAdjacent x y h) = segment ℝ (exitPoint d x) (exitPoint d y) := rfl

private def hEdge (a : Vertex) : Edge :=
  edgeOfAdjacent a (a.1+1,a.2) (by
    simp [latticeAdj,show a.1-(a.1+1) = -1 by omega])

private def vEdge (a : Vertex) : Edge :=
  edgeOfAdjacent a (a.1,a.2+1) (by
    simp [latticeAdj,show a.2-(a.2+1) = -1 by omega])

private theorem hCarrier (d : Bool) {a : Vertex} {p : ExitPlane}
    (h : p ∈ physicalBondSegment d (hEdge a)) :
    (a.1 : ℝ)+hs d ≤ p.1 ∧ p.1 ≤ (a.1 : ℝ)+hs d+1 ∧ p.2 = (a.2 : ℝ)+hs d := by
  obtain ⟨t,u,ht,hu,huv,he⟩ := h
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  change t*(exitPoint d a).1+u*(exitPoint d (a.1+1,a.2)).1=p.1 at e1
  change t*(exitPoint d a).2+u*(exitPoint d (a.1+1,a.2)).2=p.2 at e2
  rw [phy,phy] at e1 e2
  simp only [Int.cast_add,Int.cast_one] at e1 e2
  have ee : p.1 = (a.1 : ℝ)+hs d+u := by
    nlinarith [congrArg (fun k : ℝ => k*((a.1 : ℝ)+hs d)) huv]
  have ff : p.2 = (a.2 : ℝ)+hs d := by
    nlinarith [congrArg (fun k : ℝ => k*((a.2 : ℝ)+hs d)) huv]
  exact ⟨by linarith,by linarith,ff⟩

private theorem vCarrier (d : Bool) {a : Vertex} {p : ExitPlane}
    (h : p ∈ physicalBondSegment d (vEdge a)) :
    p.1 = (a.1 : ℝ)+hs d ∧ (a.2 : ℝ)+hs d ≤ p.2 ∧ p.2 ≤ (a.2 : ℝ)+hs d+1 := by
  obtain ⟨t,u,ht,hu,huv,he⟩ := h
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  change t*(exitPoint d a).1+u*(exitPoint d (a.1,a.2+1)).1=p.1 at e1
  change t*(exitPoint d a).2+u*(exitPoint d (a.1,a.2+1)).2=p.2 at e2
  rw [phy,phy] at e1 e2
  simp only [Int.cast_add,Int.cast_one] at e1 e2
  have ee : p.1 = (a.1 : ℝ)+hs d := by
    nlinarith [congrArg (fun k : ℝ => k*((a.1 : ℝ)+hs d)) huv]
  have ff : p.2 = (a.2 : ℝ)+hs d+u := by
    nlinarith [congrArg (fun k : ℝ => k*((a.2 : ℝ)+hs d)) huv]
  exact ⟨ee,by linarith,by linarith⟩

private theorem not_integer_eq_shift (a b : ℤ) : (a : ℝ) ≠ (b : ℝ)+1/2 := by
  intro he
  have eq : (2*(a : ℝ)) = 2*(b : ℝ)+1 := by linarith
  have ez : 2*a = 2*b+1 := by exact_mod_cast eq
  omega

private theorem half_inside_unit_label {a b : ℤ}
    (h1 : (a : ℝ) ≤ (b : ℝ)+1/2) (h2 : (b : ℝ)+1/2 ≤ (a : ℝ)+1) : a = b := by
  have h1' : 2*(a : ℝ) ≤ 2*(b : ℝ)+1 := by linarith
  have h2' : 2*(b : ℝ)+1 ≤ 2*(a : ℝ)+2 := by linarith
  have k1 : 2*a ≤ 2*b+1 := by exact_mod_cast h1'
  have k2 : 2*b+1 ≤ 2*a+2 := by exact_mod_cast h2'
  omega

private theorem integer_inside_shifted_unit {a b : ℤ}
    (h1 : (b : ℝ)+1/2 ≤ (a : ℝ)) (h2 : (a : ℝ) ≤ (b : ℝ)+1/2+1) : b = a-1 := by
  have h1' : 2*(b : ℝ)+1 ≤ 2*(a : ℝ) := by linarith
  have h2' : 2*(a : ℝ) ≤ 2*(b : ℝ)+3 := by linarith
  have k1 : 2*b+1 ≤ 2*a := by exact_mod_cast h1'
  have k2 : 2*a ≤ 2*b+3 := by exact_mod_cast h2'
  omega

/-- Actual intersection of a drawn primal bond and a shifted dual
bond identifies the latter as exactly the complementary dual edge. -/
theorem physical_bonds_intersect_only_dual {e f : Edge} {p : ExitPlane}
    (hp : p ∈ physicalBondSegment false e)
    (hd : p ∈ physicalBondSegment true f) : f = dualEdge e := by
  have orient (e : Edge) : (∃ a, e = hEdge a) ∨ (∃ a, e = vEdge a) := edge_cases e
  rcases orient e with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases orient f with ⟨b,rfl⟩|⟨b,rfl⟩
  · have h := hCarrier false hp
    have k := hCarrier true hd
    simp only [hs,Bool.false_eq_true,if_false,if_true,add_zero] at h k
    exact (not_integer_eq_shift a.2 b.2 (h.2.2.symm.trans k.2.2)).elim
  · have h := hCarrier false hp
    have k := vCarrier true hd
    simp only [hs,Bool.false_eq_true,if_false,if_true,add_zero] at h k
    have e1 : a.1 = b.1 := half_inside_unit_label (k.1 ▸ h.1) (k.1 ▸ h.2.1)
    have e2 : b.2 = a.2-1 := integer_inside_shifted_unit (h.2.2 ▸ k.2.1) (h.2.2 ▸ k.2.2)
    have eq : b = (a.1,a.2-1) := Prod.ext e1.symm e2
    exact (congrArg vEdge eq).trans (dual_horizontal a).symm
  · have h := vCarrier false hp
    have k := hCarrier true hd
    simp only [hs,Bool.false_eq_true,if_false,if_true,add_zero] at h k
    have e1 : b.1 = a.1-1 := integer_inside_shifted_unit (h.1 ▸ k.1) (h.1 ▸ k.2.1)
    have e2 : a.2 = b.2 := half_inside_unit_label (k.2.2 ▸ h.2.1) (k.2.2 ▸ h.2.2)
    have eq : b = (a.1-1,a.2) := Prod.ext e1 e2.symm
    exact (congrArg hEdge eq).trans (dual_vertical a).symm
  · have h := vCarrier false hp
    have k := vCarrier true hd
    simp only [hs,Bool.false_eq_true,if_false,if_true,add_zero] at h k
    exact (not_integer_eq_shift a.1 b.1 (h.1.symm.trans k.1)).elim

theorem open_physical_bonds_disjoint (ω : Environment) {e f : Edge}
    (ho : ω e = true) (hc : dualEnvironment ω f = true) :
    Disjoint (physicalBondSegment false e) (physicalBondSegment true f) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain rfl := physical_bonds_intersect_only_dual hp hq
  have he : dualEdge e = dualEdgeEquiv e := rfl
  simp [dualEnvironment,he,ho] at hc

private theorem actualExit_carrier_in_bond_cover
    {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4}
    (w : ActualExitData n d ω s) {z : ExitPlane} (hz : z ∈ w.carrier) :
    ∃ e : Edge, ω e = true ∧ z ∈ physicalBondSegment d e := by
  rcases hz with h|h
  · obtain ⟨adj,openStep⟩ := w.openStep
    refine ⟨edgeOfAdjacent _ _ adj,openStep,?_⟩
    rw [physicalBondSegment_pair]
    have p := openSegment_subset_segment ℝ _ _ w.onStep
    have y := right_mem_segment ℝ (exitPoint d w.originVertex) (exitPoint d w.tip)
    exact (convex_segment _ _).segment_subset p y h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨adj,he⟩ := (w.tail i).1
    exact ⟨edgeOfAdjacent _ _ adj,he,hi⟩

theorem actual_cross_color_exit_disjointness : CrossColorExitDisjointness := by
  intro n ω out
  have pair {s t : Fin 4} (p : ActualExitData n false ω s)
      (q : ActualExitData n true (dualEnvironment ω) t) : Disjoint p.carrier q.carrier := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨e,he,hep⟩ := actualExit_carrier_in_bond_cover p hz
    obtain ⟨f,hf,hfp⟩ := actualExit_carrier_in_bond_cover q hz'
    exact Set.disjoint_left.mp (open_physical_bonds_disjoint ω he hf) hep hfp
  exact ⟨pair out.west out.north,pair out.west out.south,pair out.east out.north,pair out.east out.south⟩

private def oneBondSaw (x y : Vertex) (h : latticeAdj x y) : SAW x 1 where
  vertices i := if i=0 then x else y
  start := rfl
  adjacent := by
    intro i
    fin_cases i
    exact h
  injective := by
    have ne : x ≠ y := by intro h'; subst y; simp [latticeAdj] at h
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim

private theorem oneBond_edges (x y : Vertex) (h : latticeAdj x y) :
    walkEdges (oneBondSaw x y h) = {edgeOfAdjacent x y h} := by
  ext e
  rw [walkEdges,Finset.mem_image,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi,he⟩
    fin_cases i
    exact he.symm
  · rintro rfl
    exact ⟨0,Finset.mem_univ _,rfl⟩

private theorem open_on_oneBond (ω : Environment) (x y : Vertex) (h : latticeAdj x y)
    (ho : ω (edgeOfAdjacent x y h) = true) : isOpenWalk ω (oneBondSaw x y h) := by
  intro e he
  rw [oneBond_edges,Finset.mem_singleton] at he
  exact he.symm ▸ ho

theorem actual_complementary_edge_realization : ComplementaryEdgeRealization := by
  intro ω w q ht
  obtain ⟨z,hz,hz'⟩ := ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
  obtain ⟨a,ha⟩ := w.isOpen i
  obtain ⟨b,hb⟩ := q.isOpen j
  let e := edgeOfAdjacent (w.vertices i.castSucc) (w.vertices i.succ) a
  let f := edgeOfAdjacent (q.vertices j.castSucc) (q.vertices j.succ) b
  have hf : f = dualEdge e := physical_bonds_intersect_only_dual hi hj
  refine ⟨⟨w.vertices i.castSucc,q.vertices j.castSucc,1,1,oneBondSaw _ _ a,
    oneBondSaw _ _ b,open_on_oneBond ω _ _ a ha,open_on_oneBond (dualEnvironment ω) _ _ b hb,
    e,?_,?_⟩⟩
  · rw [oneBond_edges]
    exact Finset.mem_singleton_self _
  · rw [oneBond_edges,← hf]
    exact Finset.mem_singleton_self _

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.physical_bonds_intersect_only_dual
#print axioms Q23.RepairPercolation.Harris.actual_cross_color_exit_disjointness

#print axioms Q23.RepairPercolation.Harris.actual_complementary_edge_realization
