import RepairZeroReductionAmbientAssembly
import RepairZeroReductionBoundarySelection
import RepairJordanBoundaryImage

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private theorem nontrivial_branch_trace_in_closed
    (P : PhysicalPiecePartition C S) (x : P.quotientGraph.Vertex)
    (hp : 0 < (P.branch x).length) : P.physicalBranchImage x ⊆ D.disk.closedDisk :=
  drawn_positive_path_in_disk _ hp (P.physicalBranch_edgesLocal x)

private theorem center_not_on_other_branch_trace (P : PhysicalPiecePartition C S)
    (v : G.Vertex) (hvS : v ∈ S.vertexSet) (hr : 0 < r)
    (hvin : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (x : P.quotientGraph.Vertex) (hp : 0 < (P.branch x).length) :
    D.drawing.vertexPoint v ∉ P.physicalBranchImage x := by
  intro h
  have hvr := (D.drawing.vertex_mem_pathImage_iff (P.branch x) v).mp h
  let y := P.branchAt v hvS
  have hY : (P.branch y).vertexSet = {v} := P.branchAt_innermost_singleton v hvS hr hvin
  have hy : v ∈ (P.branch y).vertexSet := by rw [hY]; exact mem_singleton _
  have he : x = y := by
    by_contra hn; exact disjoint_left.mp (P.branch_disjoint _ _ hn) hvr hy
  have hsingle : (P.branch x).vertexSet = {v} := he.symm ▸ hY
  have hst : (P.branch x).start = v := mem_singleton_iff.mp
    (hsingle ▸ (show (P.branch x).start ∈ (P.branch x).vertexSet from ⟨0,rfl⟩))
  have hfn : (P.branch x).finish = v := mem_singleton_iff.mp
    (hsingle ▸ (show (P.branch x).finish ∈ (P.branch x).vertexSet from ⟨Fin.last _,rfl⟩))
  have h01 := congrArg Fin.val ((P.branch x).vertex_injective (hst.trans hfn.symm))
  change 0 = (P.branch x).length at h01
  omega

/-- Global fiber collapse fixing every required original point, without
incorrectly requiring that it preserve the old outer boundary. -/
theorem exists_protected_plane_fiber_collapse (P : PhysicalPiecePartition C S)
    (v : G.Vertex) (hvS : v ∈ S.vertexSet) (hr : 0 < r)
    (hvin : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk) :
    ∃ F : BranchFiberCollapse P, IsProperMap F.map ∧ Function.Surjective F.map ∧
      ∀ x ∈ protectedPointMarks (D := D) (S := S) v, F.map x = x := by
  let Q := protectedPointMarks (D := D) (S := S) v
  have hQ : IsClosed Q := (protectedPointMarks_finite (D := D) (S := S) v).isClosed
  have hsub (x : P.quotientGraph.Vertex) (hx : 0 < (P.branch x).length) :
      P.physicalBranchImage x ⊆ (univ : Set Plane) \ Q := by
    intro p hp
    refine ⟨mem_univ _,?_⟩
    rintro (⟨u,⟨_,hout⟩,rfl⟩|hv)
    · exact hout (nontrivial_branch_trace_in_closed P x hx hp)
    · exact center_not_on_other_branch_trace P v hvS hr hvin x hx ((mem_singleton_iff.mp hv) ▸ hp)
  obtain ⟨f,hf,hprop,hsur,hfix,hfib⟩ :=
    P.physicalBranchCollapse_exists univ Q isOpen_univ hQ hsub
  exact ⟨⟨f,hf,hfib⟩,hprop,hsur,fun x hx => hfix x (Or.inr hx)⟩

/-- Exact target for the two remaining geometric constructors: collar with
one mark per boundary branch, and real ambient homeomorphism with protected
point matching. No other drawing/quotient proof remains in this glue. -/
theorem exists_computed_drawing_from_collar_and_alignment
    (P : PhysicalPiecePartition C S) (A : SpanningSeams P)
    (K : ∀ i : Fin r, CircleOrderCertificate P i)
    (v : G.Vertex) (hvS : v ∈ S.vertexSet) (hr : 0 < r)
    (hvin : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (collar : ∃ B : JordanDisk, D.disk.closedDisk ⊆ B.closedDisk ∧
      B.boundary ∩ D.disk.closedDisk = boundaryMarks P ∧
      Disjoint (outsideVertexMarks (D := D) (S := S)) B.closedDisk)
    (align : ∀ J : JordanDisk, D.drawing.vertexPoint v ∈ J.openDisk →
      Disjoint (outsideVertexMarks (D := D) (S := S)) J.closedDisk →
      ∃ e : Plane ≃ₜ Plane, e '' J.closedDisk = D.disk.closedDisk ∧
        ∀ x ∈ protectedPointMarks (D := D) (S := S) v, e x = x) :
    Nonempty (ComputedQuotientDrawing P A K v hvS) := by
  obtain ⟨B,hContains,hMeet,hAvoid⟩ := collar
  obtain ⟨F,hprop,hsur,hfix⟩ := exists_protected_plane_fiber_collapse P v hvS hr hvin
  have hSat := F.saturated_of_contains_old hContains
  have hSat' (x y : Plane) (h : F.map x = F.map y) : x ∈ B.closedDisk ↔ y ∈ B.closedDisk := by
    rw [← hSat]
    change F.map x ∈ F.map '' B.closedDisk ↔ F.map y ∈ F.map '' B.closedDisk
    rw [h]
  obtain ⟨J,hJb,hJc⟩ := B.exists_closed_boundary_image_disk hprop hsur
    (F.injOn_expanded_boundary B hMeet) hSat'
  have hfixV := hfix (D.drawing.vertexPoint v) (Or.inr (mem_singleton _))
  have hvJ : D.drawing.vertexPoint v ∈ J.openDisk := by
    have h := (F.protected_center_in_image_interior B v hvS hr hvin hContains hMeet).2
    rw [hfixV,← hJc,← hJb,J.boundary_eq_closed_sdiff_open] at h
    exact Classical.byContradiction (fun hn => h.2 ⟨h.1,hn⟩)
  have hAvoidJ : Disjoint (outsideVertexMarks (D := D) (S := S)) J.closedDisk := by
    apply disjoint_left.mpr
    intro p hpo hJ
    have hpfix := hfix p (Or.inl hpo)
    have hpre : p ∈ F.map ⁻¹' (F.map '' B.closedDisk) := by
      change F.map p ∈ F.map '' B.closedDisk
      rwa [hpfix,← hJc]
    rw [hSat] at hpre
    exact disjoint_left.mp hAvoid hpo hpre
  obtain ⟨e,hEc,hefix⟩ := align J hvJ hAvoidJ
  have hEo : e '' J.openDisk = D.disk.openDisk := by
    rw [← J.interior_closedDisk_eq_openDisk,e.image_interior,hEc,D.disk.interior_closedDisk_eq_openDisk]
  have hc : MapsTo F.map D.disk.closedDisk J.closedDisk := by
    intro p hp
    rw [hJc]
    exact ⟨p,hContains hp,rfl⟩
  have hover {p : Plane} (h : p ∈ F.map '' B.boundary ∨ p ∉ F.map '' B.closedDisk) :
      p ∉ J.openDisk := by
    rw [← hJb,← hJc,J.boundary_eq_closed_sdiff_open] at h
    intro hp
    rcases h with h|h
    · exact h.2 hp
    · obtain ⟨q,_,hq⟩ := hp
      exact h ⟨q,hq⟩
  have hPlace := F.postcompose_placement J e hEc hEo hc
    (fun f hf => by
      have h := F.undrawn_edge_endpoints_placement B hContains hMeet hAvoid f hf
      exact ⟨hover h.1,hover h.2⟩)
  have hClosed : MapsTo (F.postcompose e).map D.disk.closedDisk D.disk.closedDisk := by
    intro p hp
    change e (F.map p) ∈ D.disk.closedDisk
    rw [← hEc]
    exact ⟨_,hc hp,rfl⟩
  refine (F.postcompose e).exists_computed_drawing_of_placement (e.isProperMap.comp hprop)
    (e.surjective.comp hsur) hPlace hClosed A K v hvS hvin ?_
  intro u hu h
  have hm : D.drawing.vertexPoint u ∈ protectedPointMarks (D := D) (S := S) v := by
    rcases h with h|h
    · subst u
      exact Or.inr (mem_singleton _)
    · exact Or.inl ⟨u,⟨hu,h⟩,rfl⟩
  change e (F.map (D.drawing.vertexPoint u)) = D.drawing.vertexPoint u
  rw [hfix _ hm,hefix _ hm]

#print axioms exists_protected_plane_fiber_collapse
#print axioms exists_computed_drawing_from_collar_and_alignment
end Q23.Repair.Normalization
