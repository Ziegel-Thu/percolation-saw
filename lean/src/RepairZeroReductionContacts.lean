import RepairNormalizationBoundarySides
import RepairNormalizationCycleArcs

open Set
namespace Q23.Repair

/-- A graph path whose endpoints are strictly on opposite sides must meet the
drawn Jordan cycle at a vertex, even when some of its edges are undrawn. -/
theorem LocalDiskEmbedding.path_meets_circle_of_opposite_sides
    {G : FiniteMultigraph} (D : LocalDiskEmbedding G) (J : EmbeddedJordanCycle D.drawing)
    (hsub : J.disk.closedDisk ⊆ D.disk.closedDisk) (P : GraphPath G)
    (hs : (D.drawing.vertexPoint P.start ∈ J.disk.openDisk) ≠
      (D.drawing.vertexPoint P.finish ∈ J.disk.openDisk)) :
    (P.vertexSet ∩ J.cycle.vertexSet).Nonempty := by
  by_contra h
  have hd : Disjoint P.vertexSet J.cycle.vertexSet := by
    apply Set.disjoint_left.mpr
    intro x hx hJ
    exact h ⟨x,hx,hJ⟩
  apply hs
  exact propext (D.circle_inside_iff_along_path J hsub P hd (Fin.last P.length))

/-- The two true arcs of S cut at the protected interior vertex and an
exterior terminal both meet each specified circle. Their contact sets are
disjoint. No drawing of the exterior portion of S is used. -/
theorem cycle_circle_contacts_on_both_protected_arcs
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    (C : NestedJordanCycles D r) (hr : 0 < r) (S : GraphCycle G)
    (v t : G.Vertex) (hv : v ∈ S.vertexSet) (ht : t ∈ S.vertexSet)
    (hvinside : ∀ i : Fin r, i.val = 0 →
      D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (htout : D.drawing.vertexPoint t ∉ D.disk.closedDisk) (i : Fin r) :
    ∃ P Q : GraphPath G,
      P.start = v ∧ P.finish = t ∧ Q.start = t ∧ Q.finish = v ∧
      P.edgeSet ⊆ S.edgeSet ∧ Q.edgeSet ⊆ S.edgeSet ∧
      P.vertexSet ∪ Q.vertexSet = S.vertexSet ∧
      (P.vertexSet ∩ (C.circle i).cycle.vertexSet).Nonempty ∧
      (Q.vertexSet ∩ (C.circle i).cycle.vertexSet).Nonempty ∧
      Disjoint (P.vertexSet ∩ (C.circle i).cycle.vertexSet)
        (Q.vertexSet ∩ (C.circle i).cycle.vertexSet) := by
  let z : Fin r := ⟨0,hr⟩
  have hin0 := hvinside z rfl
  have hvc : D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk := by
    by_cases h : i.val = 0
    · exact hvinside i h
    · apply C.nesting z i (by change 0 < i.val; omega)
      obtain ⟨w,_,hw⟩ := hin0
      exact ⟨w,hw⟩
  have htc : D.drawing.vertexPoint t ∉ (C.circle i).disk.closedDisk :=
    fun h => htout (C.disks_in_disk i h)
  have hvout : D.drawing.vertexPoint v ∈ D.disk.closedDisk := by
    apply C.disks_in_disk i
    obtain ⟨w,_,hw⟩ := hvc
    exact ⟨w,hw⟩
  have hvt : v ≠ t := by
    intro h
    exact htout (h ▸ hvout)
  obtain ⟨P,Q,hsP,hfP,hsQ,hfQ,_,_,heP,heQ,hcover,hint⟩ :=
    graphCycle_two_complementary_paths S v t hv ht hvt
  have htno : D.drawing.vertexPoint t ∉ (C.circle i).disk.openDisk := by
    rintro ⟨w,_,hw⟩
    exact htc ⟨w,hw⟩
  have hP := D.path_meets_circle_of_opposite_sides (C.circle i) (C.disks_in_disk i) P (by
    rw [hsP,hfP]
    intro h
    exact htno (h ▸ hvc))
  have hQ := D.path_meets_circle_of_opposite_sides (C.circle i) (C.disks_in_disk i) Q (by
    rw [hsQ,hfQ]
    intro h
    exact htno (h.symm ▸ hvc))
  refine ⟨P,Q,hsP,hfP,hsQ,hfQ,heP,heQ,hcover,hP,hQ,Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hends := hint ⟨hx.1,hy.1⟩
  have hb := ((C.circle i).mem_boundary_iff_vertex x).mpr hx.2
  rw [(C.circle i).disk.boundary_eq_closed_sdiff_open] at hb
  rcases hends with h | h
  · exact hb.2 ((show x = v from h).symm ▸ hvc)
  · exact htc ((show x = t from h) ▸ hb.1)

#print axioms LocalDiskEmbedding.path_meets_circle_of_opposite_sides
#print axioms cycle_circle_contacts_on_both_protected_arcs

end Q23.Repair
