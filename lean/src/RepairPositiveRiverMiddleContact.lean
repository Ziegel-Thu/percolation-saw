import RepairPositiveRiverClipTrace
import RepairPathOps

open Set
namespace Q23.Repair

theorem LocalDrawing.pathImage_of_exact_union {G : FiniteMultigraph} (D : LocalDrawing G)
    (p q z : GraphPath G) (hv : z.vertexSet = p.vertexSet ∪ q.vertexSet)
    (he : z.edgeSet = p.edgeSet ∪ q.edgeSet) :
    D.pathImage z = D.pathImage p ∪ D.pathImage q := by
  unfold LocalDrawing.pathImage LocalDrawing.graphImage
  rw [hv,he,image_union]
  ext x
  simp only [mem_union,mem_iUnion]
  aesop

/-- Keep the middle rail through the entire connected contact on the inner
trim rim, rather than identifying the first contact with the last one. -/
theorem PositiveRiverClippedRail.extend_through_inner_contact {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} {R : RailedAnnulus A a s}
    {c d : Fin a} {j : Fin s} (X : PositiveRiverClippedRail R j c d)
    (Y : AnnularPhysicalContact R.toWeakRailedAnnulus d j) (hcd : c.val < d.val) :
    ∃ P : GraphPath G, P.start = X.P.start ∧ P.finish = (R.rail j).vertex Y.hi ∧
      P.vertexSet ⊆ (R.rail j).vertexSet ∧
      A.drawing.pathImage P = A.drawing.pathImage X.P ∪ A.drawing.pathImage Y.arc.path ∧
      A.drawing.pathImage P ⊆ closedAnnulus (R.circle c).disk (R.circle d).disk ∧
      A.drawing.pathImage P \ {A.drawing.vertexPoint P.start} ⊆ (R.circle c).disk.openDisk := by
  have hh : X.hi = Y.lo := by
    apply Fin.ext
    apply le_antisymm (X.hi_first Y.lo Y.lo_row)
    have hm : (R.rail j).vertex X.hi ∈ Y.arc.path.vertexSet :=
      Y.vertices.symm ▸ ⟨⟨X.hi,rfl⟩,X.hi_to_d⟩
    rw [Y.arc.vertices] at hm
    obtain ⟨k,hk,_,he⟩ := hm
    exact (R.rail j).vertex_injective he ▸ hk
  have hjoin : X.P.finish = Y.arc.path.start :=
    X.finish_eq.trans ((congrArg (R.rail j).vertex hh).trans Y.arc.starts.symm)
  have hmeet : X.P.vertexSet ∩ Y.arc.path.vertexSet = {X.P.finish} := by
    apply subset_antisymm
    · intro v hv
      obtain ⟨i,hi,hix,hiv⟩ := X.vertices ▸ hv.1
      obtain ⟨k,hyk,hk,hkv⟩ := Y.arc.vertices ▸ hv.2
      have he := R.rail j |>.vertex_injective (hiv.trans hkv.symm)
      have he' : i = X.hi := by
        apply Fin.ext
        have hkez := congrArg Fin.val he
        have hxlo := congrArg Fin.val hh
        omega
      exact hiv.symm.trans ((congrArg (R.rail j).vertex he').trans X.finish_eq.symm)
    · intro v hv
      have he : v = X.P.finish := hv
      subst v
      exact ⟨⟨Fin.last _,rfl⟩,hjoin.symm ▸ ⟨0,rfl⟩⟩
  obtain ⟨P,_,hs,hf,hV,hE⟩ := graphPath_concat_exists X.P Y.arc.path hjoin hmeet
  have hIm := A.drawing.pathImage_of_exact_union X.P Y.arc.path P hV hE
  have hcontact : A.drawing.pathImage Y.arc.path ⊆ (R.circle d).disk.boundary := by
    rw [Y.image_exact,(R.circle d).image_eq_boundary]
    exact inter_subset_right
  have hrC : A.drawing.pathImage Y.arc.path ⊆ (R.circle c).disk.openDisk := by
    intro p hp
    have hz := hcontact hp
    rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hz
    exact R.nested c d hcd hz.1
  refine ⟨P,hs,hf.trans Y.arc.finishes,?_,hIm,?_,?_⟩
  · rw [hV]
    apply union_subset
    · rw [X.vertices]
      rintro _ ⟨k,_,_,rfl⟩
      exact ⟨k,rfl⟩
    · rw [Y.vertices]
      exact inter_subset_left
  · rw [hIm]
    apply union_subset X.path_inside
    intro p hp
    have hz := hcontact hp
    rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hz
    exact ⟨combing_openDisk_subset_closedDisk _ (hrC hp),hz.2⟩
  · rw [hIm,hs]
    intro p hp
    rcases hp.1 with hX | hY
    · by_cases hpf : p = A.drawing.vertexPoint X.P.finish
      · have hb := (R.circle d).mem_boundary_iff_vertex _ |>.mpr (X.finish_eq.symm ▸ X.hi_to_d)
        rw [(R.circle d).disk.boundary_eq_closed_sdiff_open] at hb
        exact hpf.symm ▸ R.nested c d hcd hb.1
      · exact (X.interior_inside ⟨hX,fun h => h.elim hp.2 hpf⟩).1
    · exact hrC hY

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverClippedRail.extend_through_inner_contact
