import RepairDryWellPreparationPendantProjection

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {I : Type} [Finite I]
variable (P : PendantGraphInput D I)
variable (A : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val))

/-- Tightness passes to the genuinely drawn auxiliary graph: every forbidden
inner chord or intermediate circle lies in the old closed disk, so neither
uses a pendant edge and its exact physical pullback is an old obstruction. -/
theorem tight_liftNestedCycles {r : ℕ}
    (C : NestedJordanCycles D r) (hC : nestedCircleEdges C ⊆ P.selected) (ht : TightCycles C)
    (B : LocalDiskEmbedding P.graph) (hB : B.drawing = P.drawing A)
    (hD : D.disk.closedDisk ⊆ B.disk.openDisk) :
    TightCycles (P.liftNestedCycles A C hC B hB hD) := by
  let F := P.liftNestedCycles A C hC B hB hD
  have oldPts (i : Fin r) {v : P.graph.Vertex} (hv : v ∈ (F.circle i).cycle.vertexSet) :
      (P.drawing A).vertexPoint v ∈ D.disk.closedDisk := by
    have hh : B.drawing.vertexPoint v ∈ B.drawing.cycleImage (F.circle i).cycle := Or.inl ⟨v,hv,rfl⟩
    rw [(F.circle i).image_eq_boundary] at hh
    change B.drawing.vertexPoint v ∈ (C.circle i).disk.boundary at hh
    rw [hB] at hh
    rw [(C.circle i).disk.boundary_eq_closed_sdiff_open] at hh
    exact C.disks_in_disk i hh.1
  have reflPts (i : Fin r) {v : InteriorVertices D}
      (hv : P.oldVertex v ∈ (F.circle i).cycle.vertexSet) :
      v.val ∈ (C.circle i).cycle.vertexSet := by
    dsimp [F,liftNestedCycles] at hv
    rw [P.liftOldCycle_vertices] at hv
    obtain ⟨w,hw,hww⟩ := hv
    exact P.oldVertex_injective hww ▸ hw
  constructor
  · intro i hi R _ hR hne hs hf hinner
    change R.start ∈ (F.circle i).cycle.vertexSet at hs
    change R.finish ∈ (F.circle i).cycle.vertexSet at hf
    change B.drawing.pathInterior R ⊆ (C.circle i).disk.openDisk at hinner
    rw [hB] at hinner
    have hclip : (P.drawing A).pathImage R ⊆ D.disk.closedDisk := by
      intro z hz
      by_cases h₁ : z = (P.drawing A).vertexPoint R.start
      · exact h₁.symm ▸ oldPts i hs
      by_cases h₂ : z = (P.drawing A).vertexPoint R.finish
      · exact h₂.symm ▸ oldPts i hf
      have hh : z ∈ (P.drawing A).pathInterior R :=
        ⟨hz,by simp [h₁,h₂]⟩
      exact C.disks_in_disk i (by
        rw [← (C.circle i).disk.closure_openDisk]
        exact subset_closure (hinner hh))
    obtain ⟨Q,hE,hV,hlen,hstart,hfinish,_,_,himg⟩ := P.exists_projectOldPath A R hclip
    rw [P.liftOldPath_start] at hstart
    rw [P.liftOldPath_finish] at hfinish
    have hqs : Q.start ∈ (C.circle i).cycle.vertexSet := reflPts i (hstart.symm ▸ hs)
    have hqf : Q.finish ∈ (C.circle i).cycle.vertexSet := reflPts i (hfinish.symm ▸ hf)
    have hqne : Q.start ≠ Q.finish := by
      intro h
      exact hne (hstart.symm.trans ((congrArg P.oldVertex (Subtype.ext h)).trans hfinish))
    have hsv : D.drawing.vertexPoint Q.start = (P.drawing A).vertexPoint R.start := by
      have he := congrArg (P.drawing A).vertexPoint hstart
      exact (P.point_old A _).symm.trans he
    have hfv : D.drawing.vertexPoint Q.finish = (P.drawing A).vertexPoint R.finish := by
      have he := congrArg (P.drawing A).vertexPoint hfinish
      exact (P.point_old A _).symm.trans he
    apply ht.1 i hi Q (hE.trans P.selected_local) (hlen.symm ▸ hR) hqne hqs hqf
    unfold LocalDrawing.pathInterior at hinner ⊢
    rwa [himg,hsv,hfv]
  · intro i j hij R hR hi hj
    change (C.circle i).disk.closedDisk ⊂ R.disk.closedDisk at hi
    change R.disk.closedDisk ⊂ (C.circle j).disk.closedDisk at hj
    change B.drawing.cycleImage R.cycle ⊆
      (C.circle j).disk.closedDisk \ (C.circle i).disk.closedDisk at hR
    have hd := congrArg (fun d : LocalDrawing P.graph => d.cycleImage R.cycle) hB
    rw [hd] at hR
    have hc := hR.trans (sdiff_subset.trans (C.disks_in_disk j))
    obtain ⟨Q,hE,_,_,_,_,himg⟩ := P.exists_projectOldCycle A R.cycle hc
    let R' : EmbeddedJordanCycle D.drawing :=
      ⟨Q,R.disk,hE.trans P.selected_local,himg.trans (hd.symm.trans R.image_eq_boundary)⟩
    exact ht.2 i j hij R' (himg.symm ▸ hR) hi hj

#print axioms tight_liftNestedCycles
end PendantGraphInput
end Q23.Repair
