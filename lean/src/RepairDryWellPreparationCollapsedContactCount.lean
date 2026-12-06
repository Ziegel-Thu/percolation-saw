import RepairDryWellPreparationLegCollapseTransport
import RepairDryWellPreparationContactClassification
import Mathlib.Topology.Connected.TotallyDisconnected

open Set
namespace Q23.Repair
open Normalization
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r s : ℕ}
variable {C : NestedJordanCycles D r} {F : NestedJordanCycles D s} {S : GraphCycle G}
variable {P : PhysicalPiecePartition F S} {T : Set G.Vertex} {hT : TerminalCycle G T S}
variable {A : SpanningSeams P} {K : ∀ i, CircleOrderCertificate P i}

/-- Because S spans and all its circle-contact edges are actual branch
edges, every point of a leg's retained-circle contact maps to a quotient
vertex. This is a label-bearing geometric statement, not a finite-image
premise. -/
theorem PreparedLeg.collapsed_contact_subset_vertices (Y : ActualConvexInputs C S)
    (j : Fin Y.branches.count) (L : PreparedLeg (Y.branches.path j) D) (i : Fin s)
    (X : InternalContactCollapse P T hT A K) (hSpan : S.vertexSet = univ) :
    X.collapse.map '' (D.drawing.pathImage L.path ∩ (F.circle i).disk.boundary) ⊆
      range X.collapse.vertexPosition := by
  rintro _ ⟨x,hx,rfl⟩
  have byVertex (v : G.Vertex) :
      X.collapse.map (D.drawing.vertexPoint v) ∈ range X.collapse.vertexPosition := by
    have hv : v ∈ S.vertexSet := hSpan ▸ mem_univ v
    let j := P.branchAt v hv
    have hj : D.drawing.vertexPoint v ∈ P.physicalBranchImage j :=
      Or.inl ⟨_,P.branchAt_mem v hv,rfl⟩
    exact ⟨j,(X.collapse.map_of_branch_mem j hj).symm⟩
  have hB := hx.2
  rw [← (F.circle i).image_eq_boundary] at hB
  rcases hB with ⟨v,hv,rfl⟩|h
  · exact byVertex v
  obtain ⟨e,he⟩ := mem_iUnion.mp h
  obtain ⟨heC,he⟩ := mem_iUnion.mp he
  obtain ⟨hl,t,rfl⟩ := mem_iUnion.mp he
  by_cases h0 : t = intervalZero
  · rw [h0,D.drawing.arc_start]
    exact byVertex _
  by_cases h1 : t = intervalOne
  · rw [h1,D.drawing.arc_end]
    exact byVertex _
  have hp := hx.1
  rcases hp with ⟨v,_,hv⟩|hp
  · exact (D.drawing.arc_avoids_vertices e hl t h0 h1 v hv.symm).elim
  obtain ⟨f,hf⟩ := mem_iUnion.mp hp
  obtain ⟨hfL,hf⟩ := mem_iUnion.mp hf
  obtain ⟨hfl,u,hu⟩ := mem_iUnion.mp hf
  have hef : e = f := by
    by_contra h
    exact (D.drawing.arcs_intersect_at_ends e f hl hfl h t u hu.symm).1.elim h0 h1
  subst f
  have heS : e ∈ S.edgeSet := (Y.branch_on_cycle j (L.edges_subset hfL)).1
  have hc : e ∈ S.edgeSet ∩ circleEdges F := ⟨heS,mem_iUnion.mpr ⟨i,heC⟩⟩
  obtain ⟨w,hw,_⟩ := P.edge_owner e (Or.inl heS)
  cases w with
  | inl q =>
    have hq : D.drawing.edgeArc e hl t ∈ P.physicalBranchImage q :=
      Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hw,mem_iUnion.mpr ⟨hl,t,rfl⟩⟩⟩)
    exact ⟨q,(X.collapse.map_of_branch_mem q hq).symm⟩
  | inr q => exact (P.route_contains_no_contact_edge q e hw hc).elim

private theorem collapsed_connected_contact_singleton
    (Y : ActualConvexInputs C S) (j : Fin Y.branches.count)
    (L : PreparedLeg (Y.branches.path j) D) (i : Fin s)
    (X : InternalContactCollapse P T hT A K) (hSpan : S.vertexSet = univ)
    {E : Set Plane} (hE : E ⊆ D.drawing.pathImage L.path ∩ (F.circle i).disk.boundary)
    (he : IsConnected E) :
    ∃ x : Plane, X.collapse.map '' E = {x} := by
  letI : Finite P.quotientGraph.Vertex := inferInstanceAs (Finite (Fin P.quotientGraph.vertexCount))
  have hf : (X.collapse.map '' E).Finite :=
    (finite_range X.collapse.vertexPosition).subset
      ((image_mono hE).trans (L.collapsed_contact_subset_vertices Y j i X hSpan))
  have hcon := he.image X.collapse.map X.collapse.continuous.continuousOn
  have hs := hcon.isPreconnected.isDiscrete_iff_subsingleton.mp hf.isDiscrete
  obtain ⟨x,hx⟩ := hcon.nonempty
  exact ⟨x,hs.eq_singleton_of_mem hx⟩

/-- The exact collapsed contact set is one physical point whenever the
entire old contact trace is connected. -/
theorem PreparedLeg.collapsed_top_contact_singleton
    (Y : ActualConvexInputs C S) (j : Fin Y.branches.count)
    (L : PreparedLeg (Y.branches.path j) D) (i : Fin s)
    (X : InternalContactCollapse P T hT A K) (hSpan : S.vertexSet = univ)
    (hStrict : ∀ k, (F.circle k).disk.closedDisk ⊆ D.disk.openDisk)
    (hc : IsConnected (D.drawing.pathImage L.path ∩ (F.circle i).disk.boundary)) :
    ∃ x : Plane, (X.collapse.map '' D.drawing.pathImage L.path) ∩ (X.circleDisk i).boundary = {x} := by
  rw [← Y.preparedLeg_contact_image_eq j L X hStrict i]
  exact collapsed_connected_contact_singleton Y j L i X hSpan Subset.rfl hc

/-- A genuine two-piece contact trace gives two distinct physical points
after suppression. Connected fibers cannot identify the pieces across
their missing interval. -/
theorem PreparedLeg.collapsed_higher_contact_pair
    (Y : ActualConvexInputs C S) (j : Fin Y.branches.count)
    (L : PreparedLeg (Y.branches.path j) D) (i : Fin s)
    (X : InternalContactCollapse P T hT A K) (hSpan : S.vertexSet = univ)
    (hStrict : ∀ k, (F.circle k).disk.closedDisk ⊆ D.disk.openDisk)
    (E₀ E₁ : Set Plane) (hE₀ : IsConnected E₀) (hE₁ : IsConnected E₁)
    (hC₀ : IsClosed E₀) (hC₁ : IsClosed E₁) (hDis : Disjoint E₀ E₁)
    (hEq : D.drawing.pathImage L.path ∩ (F.circle i).disk.boundary = E₀ ∪ E₁) :
    ∃ a b : Plane, a ≠ b ∧
      (X.collapse.map '' D.drawing.pathImage L.path) ∩ (X.circleDisk i).boundary = {a,b} := by
  obtain ⟨a,ha⟩ := collapsed_connected_contact_singleton Y j L i X hSpan
    (hEq.symm ▸ subset_union_left) hE₀
  obtain ⟨b,hb⟩ := collapsed_connected_contact_singleton Y j L i X hSpan
    (hEq.symm ▸ subset_union_right) hE₁
  refine ⟨a,b,?_,?_⟩
  · intro h
    subst b
    let R := X.collapse.map ⁻¹' ({a} : Set Plane)
    have hR : IsPreconnected R := (internalCollapse_fibers_connected X a).isPreconnected
    have hCover : R ⊆ E₀ ∪ E₁ := by
      intro u hu
      change X.collapse.map u = a at hu
      have hLeg := Y.preparedLeg_saturated j L P hStrict X.collapse
      have hCircle := X.collapse.input_circle_boundary_saturated i
      have hHit : a ∈ X.collapse.map '' (D.drawing.pathImage L.path ∩ (F.circle i).disk.boundary) := by
        rw [hEq,image_union,ha,hb]
        exact Or.inl (mem_singleton _)
      obtain ⟨w,hw,hwa⟩ := hHit
      have huL : u ∈ X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L.path) :=
        ⟨w,hw.1,hwa.trans hu.symm⟩
      have huC : u ∈ X.collapse.map ⁻¹' (X.collapse.map '' (F.circle i).disk.boundary) :=
        ⟨w,hw.2,hwa.trans hu.symm⟩
      exact hEq ▸ ⟨hLeg ▸ huL,hCircle ▸ huC⟩
    have ha' : a ∈ X.collapse.map '' E₀ := ha.symm ▸ mem_singleton _
    have hb' : a ∈ X.collapse.map '' E₁ := hb.symm ▸ mem_singleton _
    obtain ⟨u,hu,hua⟩ := ha'
    obtain ⟨v,hv,hva⟩ := hb'
    obtain ⟨w,_,hw₀,hw₁⟩ := (isPreconnected_closed_iff.mp hR) E₀ E₁ hC₀ hC₁ hCover
      ⟨u,mem_singleton_iff.mpr hua,hu⟩ ⟨v,mem_singleton_iff.mpr hva,hv⟩
    exact disjoint_left.mp hDis hw₀ hw₁
  · rw [← Y.preparedLeg_contact_image_eq j L X hStrict i,hEq,image_union,ha,hb]
    ext z; simp [or_comm]

theorem PreparedLeg.contact_trace_eq_on_inside
    (Y : ActualConvexInputs C S) (j : Fin Y.branches.count)
    (L : PreparedLeg (Y.branches.path j) D) {E : Set Plane} (hE : E ⊆ D.disk.openDisk) :
    D.drawing.pathImage L.path ∩ E = D.drawing.pathImage (Y.branches.path j) ∩ E := by
  refine inter_subset_inter L.image_subset Subset.rfl |>.antisymm ?_
  rintro z ⟨hz,he⟩
  have hh : z ∈ D.drawing.pathInterior L.path := L.interior_exact.symm ▸ ⟨hz,hE he⟩
  exact ⟨hh.1,he⟩

/-- The actual first-contact interval gives exactly one quotient point. -/
theorem ActualConvexInputs.collapsed_firstContact_geometry
    (Y : ActualConvexInputs C S) (j : Fin Y.branches.count) (L : PreparedLeg (Y.branches.path j) D)
    (o z h : Fin r) (ho : o.val+1 = r) (hz : z.val = 0) (hO : (C.circle o).disk = D.disk)
    (hh : h.val < o.val) (hc : ConvexLinkage Y.cycles Y.linkage)
    (hHit : (D.drawing.pathImage (Y.branches.path j) ∩ (C.circle h).disk.boundary).Nonempty)
    (hMiss : ∀ t : Fin r, t.val < h.val →
      D.drawing.pathImage (Y.branches.path j) ∩ (C.circle t).disk.boundary = ∅)
    (i : Fin s) (hMatch : (F.circle i).disk = (C.circle h).disk)
    (X : InternalContactCollapse P T hT A K) (hSpan : S.vertexSet = univ)
    (hStrict : ∀ k, (F.circle k).disk.closedDisk ⊆ D.disk.openDisk) :
    ∃ x : Plane, (X.collapse.map '' D.drawing.pathImage L.path) ∩ (X.circleDisk i).boundary = {x} := by
  obtain ⟨a,b,f,p,q,_,hpq,hEq⟩ := Y.first_contact_closed_interval o z h ho hz hO hh j hc hHit hMiss
  have hInside : (F.circle i).disk.boundary ⊆ D.disk.openDisk := by
    rw [(F.circle i).disk.boundary_eq_closed_sdiff_open]
    exact sdiff_subset.trans (hStrict i)
  apply L.collapsed_top_contact_singleton Y j i X hSpan hStrict
  rw [L.contact_trace_eq_on_inside Y j hInside,hMatch,hEq]
  exact (isConnected_Icc hpq).image f f.continuous.continuousOn

/-- The actual two separated upper contact intervals give exactly two
distinct quotient points. -/
theorem ActualConvexInputs.collapsed_higherContact_geometry
    (Y : ActualConvexInputs C S) (j : Fin Y.branches.count) (L : PreparedLeg (Y.branches.path j) D)
    (o z h : Fin r) (ho : o.val+1 = r) (hz : z.val = 0) (hO : (C.circle o).disk = D.disk)
    (hhp : 0 < h.val) (hh : h.val < o.val) (hc : ConvexLinkage Y.cycles Y.linkage)
    (hVisit : (D.drawing.pathImage (Y.branches.path j) ∩ (C.circle h).disk.openDisk).Nonempty)
    (i : Fin s) (hMatch : (F.circle i).disk = (C.circle h).disk)
    (X : InternalContactCollapse P T hT A K) (hSpan : S.vertexSet = univ)
    (hStrict : ∀ k, (F.circle k).disk.closedDisk ⊆ D.disk.openDisk) :
    ∃ a b : Plane, a ≠ b ∧
      (X.collapse.map '' D.drawing.pathImage L.path) ∩ (X.circleDisk i).boundary = {a,b} := by
  obtain ⟨a,b,f,p,q,u,v,hf,hpu,huv,hvq,hEq⟩ :=
    Y.higher_contact_two_closed_intervals o z h ho hz hO hhp hh j hc hVisit
  have hInside : (F.circle i).disk.boundary ⊆ D.disk.openDisk := by
    rw [(F.circle i).disk.boundary_eq_closed_sdiff_open]
    exact sdiff_subset.trans (hStrict i)
  apply L.collapsed_higher_contact_pair Y j i X hSpan hStrict
    (f '' Icc p u) (f '' Icc v q)
    ((isConnected_Icc hpu).image f f.continuous.continuousOn)
    ((isConnected_Icc hvq).image f f.continuous.continuousOn)
    ((isCompact_Icc.image f.continuous).isClosed)
    ((isCompact_Icc.image f.continuous).isClosed)
  · apply disjoint_left.mpr
    rintro y ⟨c,hc,he⟩ ⟨d,hd,he'⟩
    have hcd := hf (he.trans he'.symm)
    subst d
    exact not_le_of_gt huv (hd.1.trans hc.2)
  · rw [L.contact_trace_eq_on_inside Y j hInside,hMatch]
    exact hEq

#print axioms ActualConvexInputs.collapsed_firstContact_geometry
#print axioms ActualConvexInputs.collapsed_higherContact_geometry

#print axioms PreparedLeg.collapsed_top_contact_singleton
#print axioms PreparedLeg.collapsed_higher_contact_pair
end PendantGraphInput
end Q23.Repair
