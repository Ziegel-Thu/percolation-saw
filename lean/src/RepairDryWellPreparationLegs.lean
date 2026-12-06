import RepairDryWellPreparationPendantCheapness
import RepairDryWellPreparationProperChord
import RepairDrawingPathInclusion

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

/-- A true old-graph proper leg cut out of the whole closed-disc branch.
Only the outer Jordan boundary can remain in the discarded fringe. -/
structure PreparedLeg (Q : GraphPath G) (D : LocalDiskEmbedding G) where
  path : GraphPath G
  positive : 0 < path.length
  edges_subset : path.edgeSet ⊆ Q.edgeSet
  vertices_subset : path.vertexSet ⊆ Q.vertexSet
  edges_local : path.edgeSet ⊆ D.drawing.localEdges
  start_boundary : D.drawing.vertexPoint path.start ∈ D.disk.boundary
  finish_boundary : D.drawing.vertexPoint path.finish ∈ D.disk.boundary
  image_subset : D.drawing.pathImage path ⊆ D.drawing.pathImage Q
  interior_exact : D.drawing.pathInterior path = D.drawing.pathImage Q ∩ D.disk.openDisk

theorem PreparedLeg.fringe_boundary {Q : GraphPath G} (L : PreparedLeg Q D)
    (hQ : D.drawing.pathImage Q ⊆ D.disk.closedDisk) :
    D.drawing.pathImage Q \ D.drawing.pathImage L.path ⊆ D.disk.boundary := by
  intro z hz
  rw [D.disk.boundary_eq_closed_sdiff_open]
  refine ⟨hQ hz.1,?_⟩
  intro hin
  have hh : z ∈ D.drawing.pathInterior L.path := L.interior_exact.symm ▸ ⟨hz.1,hin⟩
  exact hz.2 hh.1

/-- A branch entering the outer disk has exactly one actual proper old
subpath when its open outer chord components are a subsingleton. -/
theorem ActualConvexInputs.exists_preparedLeg
    (Y : ActualConvexInputs C S) (o : Fin r) (hO : (C.circle o).disk = D.disk)
    (j : Fin Y.branches.count)
    (henter : (D.drawing.pathImage (Y.branches.path j) ∩ D.disk.openDisk).Nonempty)
    (hunique : (diskChords (D.drawing.pathImage (Y.branches.path j)) D.disk).Subsingleton) :
    Nonempty (PreparedLeg (Y.branches.path j) D) := by
  let Q := Y.branches.path j
  let W := D.drawing.pathImage Q
  let A := Y.ambient.drawing
  let J := Y.cycles.circle o
  have hJ : J.disk = D.disk := hO
  have hW : W ∈ diskSegments (Y.linkage.image A) J.disk := by
    rw [hJ,Y.whole_disc_segments]
    exact ⟨j,rfl⟩
  obtain ⟨x,hx⟩ := henter
  let X := connectedComponentIn (W ∩ D.disk.openDisk) x
  have hX : X ∈ diskChords W D.disk := ⟨x,hx,rfl⟩
  have hX' : X ∈ diskChords W J.disk := by rwa [hJ]
  have hends (i : Fin Y.linkage.count) :
      A.vertexPoint (Y.linkage.path i).start ∉ J.disk.closedDisk ∧
      A.vertexPoint (Y.linkage.path i).finish ∉ J.disk.closedDisk := by
    rw [hJ]
    exact Y.endpoints_outside i
  obtain ⟨p,hp,_,hpl,hps,hpf,_,hPW,hPX⟩ :=
    diskChord_has_proper_chord Y.cycles Y.linkage Y.local_edges o o le_rfl hends hW hX'
  have hauxClosed : (Y.input.drawing Y.arcs).pathImage p ⊆ D.disk.closedDisk := by
    have he : A.pathImage p = (Y.input.drawing Y.arcs).pathImage p :=
      congrArg (fun d : LocalDrawing Y.input.graph => d.pathImage p) Y.drawing_eq
    exact he ▸ hPW.trans (Y.branch_closed j)
  obtain ⟨P,hE,hV,hLen,hpStart,hpFinish,_,_,hImg⟩ :=
    Y.input.exists_projectOldPath Y.arcs p hauxClosed
  have hps' := (J.mem_boundary_iff_vertex p.start).mpr hps
  have hpf' := (J.mem_boundary_iff_vertex p.finish).mpr hpf
  rw [hJ] at hps' hpf'
  have hstart : D.drawing.vertexPoint P.start = A.vertexPoint p.start := by
    have hpoint := congrArg (Y.input.drawing Y.arcs).vertexPoint hpStart
    rw [Y.input.liftOldPath_start] at hpoint
    exact (Y.input.point_old Y.arcs _).symm.trans (hpoint.trans
      (congrArg (fun d : LocalDrawing Y.input.graph => d.vertexPoint p.start) Y.drawing_eq).symm)
  have hfinish : D.drawing.vertexPoint P.finish = A.vertexPoint p.finish := by
    have hpoint := congrArg (Y.input.drawing Y.arcs).vertexPoint hpFinish
    rw [Y.input.liftOldPath_finish] at hpoint
    exact (Y.input.point_old Y.arcs _).symm.trans (hpoint.trans
      (congrArg (fun d : LocalDrawing Y.input.graph => d.vertexPoint p.finish) Y.drawing_eq).symm)
  have hOldImage : D.drawing.pathImage P = A.pathImage p := by
    exact hImg.trans (congrArg (fun d : LocalDrawing Y.input.graph => d.pathImage p) Y.drawing_eq).symm
  have hOldInside : D.drawing.pathInterior P ⊆ X := by
    unfold LocalDrawing.pathInterior
    rw [hOldImage,hstart,hfinish]
    exact hPX
  have hOldPos : 0 < P.length := hLen.symm ▸ hp
  have hQlocal : Q.edgeSet ⊆ D.drawing.localEdges := (Y.branch_on_cycle j).trans inter_subset_right
  have hPlocal : P.edgeSet ⊆ D.drawing.localEdges := hE.trans Y.input.selected_local
  have hQpos : 0 < Q.length := by
    by_contra! h
    have heq := D.drawing.pathImage_eq_singleton_of_length_zero Q (by omega)
    have hx' : x ∈ W := hx.1
    change x ∈ D.drawing.pathImage Q at hx'
    rw [heq,mem_singleton_iff] at hx'
    have hb := (Y.branch_ends j).1
    rw [D.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 (hx' ▸ hx.2)
  have hin : D.drawing.pathImage P ⊆ D.drawing.pathImage Q := hOldImage.symm ▸ hPW
  have hstartB : D.drawing.vertexPoint P.start ∈ D.disk.boundary := hstart.symm ▸ hps'
  have hfinishB : D.drawing.vertexPoint P.finish ∈ D.disk.boundary := hfinish.symm ▸ hpf'
  have hEqX := proper_subpath_in_chord_eq D.drawing D.disk P Q hOldPos hQpos hPlocal hQlocal
    hin hstartB hfinishB hX hOldInside
  have hWhole : X = W ∩ D.disk.openDisk := by
    apply Subset.antisymm (connectedComponentIn_subset _ _)
    intro z hz
    have hZ : connectedComponentIn (W ∩ D.disk.openDisk) z ∈ diskChords W D.disk :=
      ⟨z,hz,rfl⟩
    have he := hunique hZ hX
    change z ∈ X
    exact he ▸ mem_connectedComponentIn hz
  have hSupport := D.drawing.path_support_subset_of_image_subset P Q hPlocal hin
  exact ⟨⟨P,hOldPos,hSupport.2,hSupport.1,hPlocal,hstartB,hfinishB,hin,hEqX.trans hWhole⟩⟩

/-- Actual convexity supplies all proper legs, not an ad hoc subpath choice:
the outermost chord is unique for every branch that enters the disk. -/
theorem ActualConvexInputs.preparedLeg_of_convex
    (Y : ActualConvexInputs C S) (o i : Fin r) (ho : o.val + 1 = r) (hi : i.val = 0)
    (hop : 0 < o.val) (hO : (C.circle o).disk = D.disk)
    (hc : ConvexLinkage Y.cycles Y.linkage) (j : Fin Y.branches.count)
    (henter : (D.drawing.pathImage (Y.branches.path j) ∩ D.disk.openDisk).Nonempty) :
    Nonempty (PreparedLeg (Y.branches.path j) D) := by
  have hW : D.drawing.pathImage (Y.branches.path j) ∈
      diskSegments (Y.linkage.image Y.ambient.drawing) (Y.cycles.circle o).disk := by
    change _ ∈ diskSegments _ (C.circle o).disk
    rw [hO,Y.whole_disc_segments]
    exact ⟨j,rfl⟩
  have hu := ((hc i o hi ho _ hW).2.1 o hop).1
  change (diskChords _ (C.circle o).disk).Subsingleton at hu
  rw [hO] at hu
  exact Y.exists_preparedLeg o hO j henter hu

#print axioms ActualConvexInputs.exists_preparedLeg
#print axioms ActualConvexInputs.preparedLeg_of_convex
end PendantGraphInput
end Q23.Repair
