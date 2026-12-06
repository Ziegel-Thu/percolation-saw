import RepairPositiveRiverClippedRail

open Set
namespace Q23.Repair

theorem LocalDrawing.edgeImage_subset_graphImage_of_mem {G : FiniteMultigraph}
    (d : LocalDrawing G) (V : Set G.Vertex) (E : Set G.Edge) {e : G.Edge} (h : e ∈ E) :
    d.edgeImage e ⊆ d.graphImage V E :=
  fun _ hx => Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨h,hx⟩⟩)

def EmbeddedJordanCycle.restrictClosedAnnulus {G : FiniteMultigraph}
    {d : LocalDrawing G} (B : EmbeddedJordanCycle d) (O I : JordanDisk)
    (hB : B.disk.boundary ⊆ closedAnnulus O I) :
    EmbeddedJordanCycle (d.restrictClosedAnnulus O I) := by
  have hloc : B.cycle.edgeSet ⊆ (d.restrictClosedAnnulus O I).localEdges := by
    intro e he
    refine ⟨B.edges_local he, ?_⟩
    have hs := d.edgeImage_subset_graphImage_of_mem B.cycle.vertexSet B.cycle.edgeSet he
    change d.edgeImage e ⊆ d.cycleImage B.cycle at hs
    rw [B.image_eq_boundary] at hs
    exact hs.trans hB
  refine ⟨B.cycle,B.disk,hloc,?_⟩
  exact (d.restrictClosedAnnulus_graphImage_eq O I _ _ hloc).trans B.image_eq_boundary

/-- Whether at either rim or strictly between, a retained physical circle
lies wholly in the new annular drawing. -/
theorem positiveRiver_clipped_row_boundary {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : RailedAnnulus A a s)
    (c d i : Fin a) (hci : c.val ≤ i.val) (hid : i.val ≤ d.val) :
    (R.circle i).disk.boundary ⊆ closedAnnulus (R.circle c).disk (R.circle d).disk := by
  intro x hx
  rw [(R.circle i).disk.boundary_eq_closed_sdiff_open] at hx
  constructor
  · by_cases h : c = i
    · simpa [h] using hx.1
    · have hlt : c.val < i.val := lt_of_le_of_ne hci (fun he => h (Fin.ext he))
      exact combing_openDisk_subset_closedDisk _ (R.nested c i hlt hx.1)
  · by_cases h : i = d
    · simpa [h] using hx.2
    · have hlt : i.val < d.val := lt_of_le_of_ne hid (fun he => h (Fin.ext he))
      exact fun hm => hx.2 (R.nested i d hlt (combing_openDisk_subset_closedDisk _ hm))

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {R : RailedAnnulus A a s} {j : Fin s} {c d : Fin a}

theorem PositiveRiverClippedRail.edges_local (X : PositiveRiverClippedRail R j c d) :
    X.P.edgeSet ⊆ (A.drawing.restrictClosedAnnulus (R.circle c).disk (R.circle d).disk).localEdges := by
  intro e he
  refine ⟨R.rail_edges_local j ?_, (fun _ h => X.path_inside (
    A.drawing.edgeImage_subset_graphImage_of_mem X.P.vertexSet X.P.edgeSet he h))⟩
  rw [X.edges] at he
  obtain ⟨i,_,_,rfl⟩ := he
  exact ⟨i,rfl⟩

theorem PositiveRiverClippedRail.pathImage_restrict (X : PositiveRiverClippedRail R j c d) :
    (A.drawing.restrictClosedAnnulus (R.circle c).disk (R.circle d).disk).pathImage X.P =
      A.drawing.pathImage X.P :=
  A.drawing.restrictClosedAnnulus_graphImage_eq _ _ _ _ X.edges_local

theorem PositiveRiverClippedRail.outer_contact (X : PositiveRiverClippedRail R j c d)
    (hcd : c.val < d.val) :
    A.drawing.cycleImage (R.circle c).cycle ∩ A.drawing.pathImage X.P =
      {A.drawing.vertexPoint X.P.start} := by
  have hs := (R.circle c).mem_boundary_iff_vertex _ |>.mpr (X.start_eq.symm ▸ X.lo_to_c)
  have hf := (R.circle d).mem_boundary_iff_vertex _ |>.mpr (X.finish_eq.symm ▸ X.hi_to_d)
  rw [(R.circle c).disk.boundary_eq_closed_sdiff_open] at hs
  rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hf
  rw [(R.circle c).image_eq_boundary, (R.circle c).disk.boundary_eq_closed_sdiff_open]
  apply subset_antisymm
  · intro p hp
    change p = A.drawing.vertexPoint X.P.start
    by_contra hp'
    by_cases hpf : p = A.drawing.vertexPoint X.P.finish
    · exact hp.1.2 (hpf.symm ▸ R.nested c d hcd hf.1)
    · exact hp.1.2 (X.interior_inside ⟨hp.2, fun h => h.elim hp' hpf⟩).1
  · rintro p (rfl : p = _)
    exact ⟨hs,Or.inl ⟨X.P.start, ⟨0,rfl⟩, rfl⟩⟩

theorem PositiveRiverClippedRail.inner_contact (X : PositiveRiverClippedRail R j c d)
    (hcd : c.val < d.val) :
    A.drawing.cycleImage (R.circle d).cycle ∩ A.drawing.pathImage X.P =
      {A.drawing.vertexPoint X.P.finish} := by
  have hs := (R.circle c).mem_boundary_iff_vertex _ |>.mpr (X.start_eq.symm ▸ X.lo_to_c)
  have hf := (R.circle d).mem_boundary_iff_vertex _ |>.mpr (X.finish_eq.symm ▸ X.hi_to_d)
  rw [(R.circle c).disk.boundary_eq_closed_sdiff_open] at hs
  rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hf
  rw [(R.circle d).image_eq_boundary, (R.circle d).disk.boundary_eq_closed_sdiff_open]
  apply subset_antisymm
  · intro p hp
    change p = A.drawing.vertexPoint X.P.finish
    by_contra hp'
    by_cases hps : p = A.drawing.vertexPoint X.P.start
    · exact hs.2 (R.nested c d hcd (hps ▸ hp.1.1))
    · exact (X.interior_inside ⟨hp.2, fun h => h.elim hps hp'⟩).2 hp.1.1
  · rintro p (rfl : p = _)
    exact ⟨hf,Or.inl ⟨X.P.finish, ⟨Fin.last _,rfl⟩, rfl⟩⟩

end Q23.Repair
#print axioms Q23.Repair.EmbeddedJordanCycle.restrictClosedAnnulus
#print axioms Q23.Repair.positiveRiver_clipped_row_boundary

#print axioms Q23.Repair.PositiveRiverClippedRail.pathImage_restrict
#print axioms Q23.Repair.PositiveRiverClippedRail.outer_contact
#print axioms Q23.Repair.PositiveRiverClippedRail.inner_contact
