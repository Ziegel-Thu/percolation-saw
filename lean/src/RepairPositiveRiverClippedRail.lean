import RepairPositiveRiverClipAnnulus
import RepairPositiveRiverBilateral
import RepairAnnularContactImage

open Set
namespace Q23.Repair

private theorem clipped_graphImage_mono {G : FiniteMultigraph} (d : LocalDrawing G)
    {V W : Set G.Vertex} {E F : Set G.Edge} (hV : V ⊆ W) (hE : E ⊆ F) :
    d.graphImage V E ⊆ d.graphImage W F := by
  rintro z (⟨v,hv,rfl⟩ | hz)
  · exact Or.inl ⟨v,hV hv,rfl⟩
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hef,hz⟩ := Set.mem_iUnion.mp he
    exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hE hef,hz⟩⟩)


/-- The true rail between two chosen rows. The terminal contacts are points;
all strictly intervening nontrivial contacts are retained in full. -/
structure PositiveRiverClippedRail {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (j : Fin s) (c d : Fin a) where
  P : GraphPath G
  lo : Fin ((R.rail j).length+1)
  hi : Fin ((R.rail j).length+1)
  lo_lt_hi : lo.val < hi.val
  length_eq : P.length = hi.val - lo.val
  vertex_aligned : ∀ k : Fin (P.length+1), ∃ t : Fin ((R.rail j).length+1),
    t.val = lo.val + k.val ∧ P.vertex k = (R.rail j).vertex t
  lo_to_c : (R.rail j).vertex lo ∈ (R.circle c).cycle.vertexSet
  hi_to_d : (R.rail j).vertex hi ∈ (R.circle d).cycle.vertexSet
  lo_last : ∀ k, (R.rail j).vertex k ∈ (R.circle c).cycle.vertexSet → k.val ≤ lo.val
  hi_first : ∀ k, (R.rail j).vertex k ∈ (R.circle d).cycle.vertexSet → hi.val ≤ k.val
  start_eq : P.start = (R.rail j).vertex lo
  finish_eq : P.finish = (R.rail j).vertex hi
  vertices : P.vertexSet = {x | ∃ i : Fin ((R.rail j).length+1),
    lo.val ≤ i.val ∧ i.val ≤ hi.val ∧ (R.rail j).vertex i = x}
  edges : P.edgeSet = {e | ∃ i : Fin (R.rail j).length,
    lo.val ≤ i.val ∧ i.val < hi.val ∧ (R.rail j).edge i = e}
  path_inside : A.drawing.pathImage P ⊆ closedAnnulus (R.circle c).disk (R.circle d).disk
  interior_inside : A.drawing.pathInterior P ⊆ openAnnulus (R.circle c).disk (R.circle d).disk
  inner_contacts : ∀ i, c.val < i.val → i.val < d.val →
    A.drawing.cycleImage (R.circle i).cycle ∩ A.drawing.pathImage P =
      A.drawing.cycleImage (R.circle i).cycle ∩ A.drawing.pathImage (R.rail j)

theorem positiveRiver_clipped_rail_exists {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (j : Fin s) (c d : Fin a)
    (h : c.val < d.val) : Nonempty (PositiveRiverClippedRail R j c d) := by
  let W := R.toWeakRailedAnnulus
  obtain ⟨X⟩ := W.physical_contact_exists c j
  obtain ⟨Y⟩ := W.physical_contact_exists d j
  let lo := X.hi
  let hi := Y.lo
  have hlo : ∀ k, (R.rail j).vertex k ∈ (R.circle c).cycle.vertexSet → k.val ≤ lo.val := by
    intro k hk
    have hm : (R.rail j).vertex k ∈ X.arc.path.vertexSet :=
      X.vertices.symm ▸ ⟨⟨k,rfl⟩,hk⟩
    rw [X.arc.vertices] at hm
    obtain ⟨t,_,ht,he⟩ := hm
    exact (R.rail j).vertex_injective he ▸ ht
  have hhi : ∀ k, (R.rail j).vertex k ∈ (R.circle d).cycle.vertexSet → hi.val ≤ k.val := by
    intro k hk
    have hm : (R.rail j).vertex k ∈ Y.arc.path.vertexSet :=
      Y.vertices.symm ▸ ⟨⟨k,rfl⟩,hk⟩
    rw [Y.arc.vertices] at hm
    obtain ⟨t,ht,_,he⟩ := hm
    exact (R.rail j).vertex_injective he ▸ ht
  have hlt := W.contact_indices_lt c d h j lo hi X.hi_row Y.lo_row
  obtain ⟨P,hps,hpf,hV,hE,hInside,hLen,hPos⟩ :=
    positiveRiver_rail_bridge_aligned R j c d h lo hi X.hi_row Y.lo_row hlo hhi
  refine ⟨⟨P,lo,hi,hlt,hLen,hPos,X.hi_row,Y.lo_row,hlo,hhi,hps,hpf,hV,hE,?_,hInside,?_⟩⟩
  · intro p hp
    by_cases hs : p = A.drawing.vertexPoint P.start
    · have hb := (R.circle c).mem_boundary_iff_vertex _ |>.mpr (hps.symm ▸ X.hi_row)
      rw [(R.circle c).disk.boundary_eq_closed_sdiff_open] at hb
      rw [hs]
      exact ⟨hb.1,fun hi => hb.2 (R.nested c d h (combing_openDisk_subset_closedDisk _ hi))⟩
    · by_cases hf : p = A.drawing.vertexPoint P.finish
      · have hb := (R.circle d).mem_boundary_iff_vertex _ |>.mpr (hpf.symm ▸ Y.lo_row)
        rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hb
        rw [hf]
        exact ⟨combing_openDisk_subset_closedDisk _ (R.nested c d h hb.1),hb.2⟩
      · have hh := hInside ⟨hp,fun h => h.elim hs hf⟩
        exact ⟨combing_openDisk_subset_closedDisk _ hh.1,
          fun hi => hh.2 (combing_openDisk_subset_closedDisk _ hi)⟩
  · intro i hci hid
    have hP : A.drawing.pathImage P ⊆ A.drawing.pathImage (R.rail j) := by
      unfold LocalDrawing.pathImage
      apply clipped_graphImage_mono A.drawing
      · rw [hV]; rintro _ ⟨k,_,_,rfl⟩; exact ⟨k,rfl⟩
      · rw [hE]; rintro _ ⟨k,_,_,rfl⟩; exact ⟨k,rfl⟩
    apply subset_antisymm (inter_subset_inter_right _ hP)
    obtain ⟨Z⟩ := W.physical_contact_exists i j
    have hl := W.contact_indices_lt c i hci j lo Z.lo X.hi_row Z.lo_row
    have hr := W.contact_indices_lt i d hid j Z.hi hi Z.hi_row Y.lo_row
    have hZ : A.drawing.pathImage Z.arc.path ⊆ A.drawing.pathImage P := by
      unfold LocalDrawing.pathImage
      apply clipped_graphImage_mono A.drawing
      · rw [Z.arc.vertices,hV]
        rintro _ ⟨k,ha,hb,rfl⟩
        exact ⟨k,by omega,by omega,rfl⟩
      · rw [Z.arc.edges,hE]
        rintro _ ⟨k,ha,hb,rfl⟩
        exact ⟨k,by omega,by omega,rfl⟩
    intro p hp
    refine ⟨hp.1,hZ ?_⟩
    rw [Z.image_exact]
    exact ⟨hp.2,hp.1⟩

end Q23.Repair
#print axioms Q23.Repair.positiveRiver_clipped_rail_exists
