import RepairAnnularActualCylinder
import RepairPositiveRiverClippedRows

open Set
namespace Q23.Repair
open AnnularSlit

/-- Give the full physical working band one angular direction. The two
seams are genuine intervals of two disjoint supplied rails, even when
their untrimmed contacts with the actual working rims are intervals. -/
theorem RailedAnnulus.work_signed_chart {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (hwork : 2*1+2 ≤ a) (hs : 2 ≤ s) :
    let c := R.toWeakRailedAnnulus.trimOuterIndex 1 hwork
    let d := R.toWeakRailedAnnulus.trimInnerIndex 1 hwork
    Nonempty (SignedAnnulusChart (R.circle c).disk (R.circle d).disk) := by
  let c := R.toWeakRailedAnnulus.trimOuterIndex 1 hwork
  let d := R.toWeakRailedAnnulus.trimInnerIndex 1 hwork
  let e : Fin 2 ↪ Fin s := ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (congrArg (fun z : Fin s => z.val) h)⟩
  have hcd : c.val < d.val := by dsimp [c,d,WeakRailedAnnulus.trimOuterIndex,WeakRailedAnnulus.trimInnerIndex]; omega
  let X (j : Fin 2) := Classical.choice (positiveRiver_clipped_rail_exists R (e j) c d hcd)
  have paths (j : Fin 2) : ∃ F : Path (A.drawing.vertexPoint (X j).P.start) (A.drawing.vertexPoint (X j).P.finish),
      Function.Injective F ∧ range F = A.drawing.pathImage (X j).P := by
    apply A.drawing.drawn_path_arc
    · rw [(X j).length_eq]; have := (X j).lo_lt_hi; omega
    · exact fun _ hf => ((X j).edges_local hf).1
  choose F hInj hF using paths
  let J : PathLinkage G :=
    ⟨2,fun j => (X j).P,by
      intro i j hne
      apply (R.rails_disjoint _ _ (e.injective.ne hne)).mono
      · rw [(X i).vertices]; rintro _ ⟨k,_,_,rfl⟩; exact ⟨k,rfl⟩
      · rw [(X j).vertices]; rintro _ ⟨k,_,_,rfl⟩; exact ⟨k,rfl⟩⟩
  have hDis : Disjoint (range (F 0)) (range (F 1)) := by
    rw [hF,hF]
    exact J.pathImage_disjoint A.drawing (by decide : (0 : Fin 2) ≠ 1)
  have hOut (j : Fin 2) : range (F j) ∩ (R.circle c).disk.boundary =
      {A.drawing.vertexPoint (X j).P.start} := by
    rw [hF,← (R.circle c).image_eq_boundary,inter_comm]
    exact (X j).outer_contact hcd
  have hIn (j : Fin 2) : range (F j) ∩ (R.circle d).disk.closedDisk =
      {A.drawing.vertexPoint (X j).P.finish} := by
    rw [hF,← (X j).inner_contact hcd,(R.circle d).image_eq_boundary,
      (R.circle d).disk.boundary_eq_closed_sdiff_open]
    ext x
    constructor
    · intro h
      exact ⟨⟨h.2,((X j).path_inside h.1).2⟩,h.1⟩
    · exact fun h => ⟨h.2,h.1.1⟩
  have hB (j : Fin 2) : A.drawing.vertexPoint (X j).P.finish ∈ (R.circle d).disk.boundary :=
    (R.circle d).mem_boundary_iff_vertex _ |>.mpr ((X j).finish_eq.symm ▸ (X j).hi_to_d)
  exact actual_annulus_signed_chart _ _ (R.nested c d hcd) (F 0) (F 1)
    (hInj 0) (hInj 1) hDis (hOut 0) (hOut 1) (hIn 0) (hIn 1)
    (hF 0 ▸ (X 0).path_inside) (hF 1 ▸ (X 1).path_inside) (hB 0) (hB 1)

end Q23.Repair
#print axioms Q23.Repair.RailedAnnulus.work_signed_chart
