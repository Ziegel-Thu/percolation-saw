import RepairZeroReductionCircleOrders

open Set
namespace Q23.Repair.Normalization

/-- The remaining task is an embedded realization of the *computed* graph
and circle orders. No graph partition, order, terminal set, forward image,
or edge correspondence is assumed by this geometry interface. -/
structure ComputedQuotientDrawing {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G} (P : PhysicalPiecePartition C S)
    (A : SpanningSeams P) (K : ∀ i : Fin r, CircleOrderCertificate P i)
    (v : G.Vertex) (hvS : v ∈ S.vertexSet) where
  disk : LocalDiskEmbedding P.quotientGraph
  circles : NestedJordanCycles disk r
  circle_exact : ∀ i, (circles.circle i).cycle = (K i).order.toGraphCycle
  disk_unchanged : disk.disk = D.disk
  singleton_fixed : ∀ x u, (P.branch x).vertexSet = {u} →
    (u = v ∨ D.drawing.vertexPoint u ∉ D.disk.closedDisk) →
    disk.drawing.vertexPoint x = D.drawing.vertexPoint u
  central_inside : ∀ i : Fin r, i.val = 0 →
    disk.drawing.vertexPoint (P.branchAt v hvS) ∈ (circles.circle i).disk.openDisk
  exterior_iff : ∀ f ∈ A.toCycleOrder.toGraphCycle.edgeSet,
    f ∉ disk.drawing.localEdges ↔ ∃ e ∈ (P.route f).edgeSet, e ∉ D.drawing.localEdges

private noncomputable def computedOutsideEdge
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G} (P : PhysicalPiecePartition C S)
    (e : ExteriorSEdge (D := D) S) : P.quotientGraph.Edge :=
  Classical.choose (P.exists_unique_route_for_exterior_S_edge e)

private theorem computedOutsideEdge_spec
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G} (P : PhysicalPiecePartition C S)
    (e : ExteriorSEdge (D := D) S) :
    (P.route (computedOutsideEdge P e)).length = 1 ∧
      (P.route (computedOutsideEdge P e)).edgeSet = {e.val} :=
  (Classical.choose_spec (P.exists_unique_route_for_exterior_S_edge e)).1

/-- All protection checks follow from the exact remaining drawing data and
the original terminal/central hypotheses. Exterior route labels and both
terminal mappings are derived, not extra geometric proof obligations. -/
noncomputable def ComputedQuotientDrawing.protected
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G} {P : PhysicalPiecePartition C S}
    {A : SpanningSeams P} {K : ∀ i : Fin r, CircleOrderCertificate P i}
    {v : G.Vertex} {hvS : v ∈ S.vertexSet}
    (Q : ComputedQuotientDrawing P A K v hvS)
    (T : Set G.Vertex) (hT : TerminalCycle G T S)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hv : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk) :
    ProtectedChecks C S A.toCycleOrder.toGraphCycle T
      {x | ∃ t ∈ T, (P.branch x).vertexSet = {t}} v Q.disk Q.circles P.quotientModel := by
  let x₀ := P.branchAt v hvS
  have hfix : (P.branch x₀).vertexSet = {v} := P.branchAt_innermost_singleton v hvS hr hv
  have spans (x : P.quotientGraph.Vertex) : x ∈ A.toCycleOrder.toGraphCycle.vertexSet := by
    rw [A.toCycleOrder_spans]; exact mem_univ _
  have onS (e : ExteriorSEdge (D := D) S) : computedOutsideEdge P e ∈ A.toCycleOrder.toGraphCycle.edgeSet := by
    apply (A.toCycleOrder_exact_image _).mpr
    have hz : e.val ∉ circleEdges C := by
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact e.property.2 ((C.circle i).edges_local hi)
    exact ⟨e.val,e.property.1,hz,computedOutsideEdge_spec P e⟩
  refine {
    disk_unchanged := Q.disk_unchanged
    vImage := x₀
    v_singleton := hfix
    v_on_cycle := spans _
    v_position := Q.singleton_fixed x₀ v hfix (Or.inl rfl)
    v_innermost := Q.central_inside
    outside_vertex := ?_
    terminal_forward := ?_
    terminal_backward := ?_
    outsideEdge := computedOutsideEdge P
    outsideEdge_injective := ?_
    outsideEdge_forward := ?_
    outsideEdge_backward := ?_ }
  · intro u hu hout
    have hs := P.branchAt_exterior_singleton u hu hout
    exact ⟨P.branchAt u hu,spans _,hs,Q.singleton_fixed _ _ hs (Or.inr hout)⟩
  · intro t ht
    have hst := P.branchAt_exterior_singleton t (hT ht) (hTout t ht)
    exact ⟨P.branchAt t (hT ht),⟨t,ht,hst⟩,hst,Q.singleton_fixed _ _ hst (Or.inr (hTout t ht))⟩
  · intro x hx
    exact hx
  · intro e f h
    apply Subtype.ext
    have h₁ := (computedOutsideEdge_spec P e).2
    have h₂ := (computedOutsideEdge_spec P f).2
    rw [h,h₂] at h₁
    exact (Set.singleton_eq_singleton_iff.mp h₁).symm
  · intro e
    have h := computedOutsideEdge_spec P e
    refine ⟨onS e,(Q.exterior_iff _ (onS e)).mpr ⟨e.val,?_,e.property.2⟩,h⟩
    rw [h.2]; exact mem_singleton _
  · intro f hf hfl
    obtain ⟨edge,hedge,hext⟩ := (Q.exterior_iff f hf).mp hfl
    obtain ⟨e,heS,_,hlen,hsingle⟩ := (A.toCycleOrder_exact_image f).mp hf
    have heq : edge = e := mem_singleton_iff.mp (hsingle ▸ hedge)
    let ext : ExteriorSEdge (D := D) S := ⟨e,heS,heq ▸ hext⟩
    refine ⟨ext,?_⟩
    have hu := (Classical.choose_spec (P.exists_unique_route_for_exterior_S_edge ext)).2
    exact (hu f ⟨hlen,hsingle⟩).symm

/-- The original zero-cost reduction follows from a verified geometric
realization of the already-computed branch, route and cyclic order data. -/
theorem local_zero_cost_reduction_of_computed_geometry
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G}
    (T : Set G.Vertex) (v : G.Vertex) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet)
    (geom : ∀ (P : PhysicalPiecePartition C S) (A : SpanningSeams P)
      (K : ∀ i : Fin r, CircleOrderCertificate P i),
      Nonempty (ComputedQuotientDrawing P A K v hvS)) :
    Nonempty (LocalZeroCostReduction D T r C S v) := by
  obtain ⟨P⟩ := physical_piece_partition_of_reduction_inputs T v hT hTout hr hvinside hS hvS
  obtain ⟨A⟩ := spanning_seams_of_reduction_inputs (P := P) T v hT hTout hr hvinside hS hvS
  let K (i : Fin r) := Classical.choice
    (circle_orders_of_reduction_inputs P T v hT hTout hr hvinside hS hvS i)
  obtain ⟨Q⟩ := geom P A K
  have himg : ActualCircleImages C S A.toCycleOrder.toGraphCycle Q.disk Q.circles P.quotientModel := by
    unfold ActualCircleImages
    simp only [Q.circle_exact]
    exact verified_imageChecks_of_cycleOrders A K
  exact ⟨P.composeLocalZeroCostReduction A.toCycleOrder Q.disk _ Q.circles himg
    (Q.protected T hS.1 hTout hr hvinside)⟩

/-- Only one realization of the computed combinatorics is needed.
This existential interface avoids imposing any requirement on unrelated
choices of presentations of the same physical quotient. -/
theorem local_zero_cost_reduction_of_some_computed_drawing
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G}
    (T : Set G.Vertex) (v : G.Vertex)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : TerminalCycle G T S) (hvS : v ∈ S.vertexSet)
    (geom : ∃ (P : PhysicalPiecePartition C S) (A : SpanningSeams P)
      (K : ∀ i : Fin r, CircleOrderCertificate P i), Nonempty (ComputedQuotientDrawing P A K v hvS)) :
    Nonempty (LocalZeroCostReduction D T r C S v) := by
  obtain ⟨P,A,K,Q⟩ := geom
  obtain ⟨Q⟩ := Q
  have himg : ActualCircleImages C S A.toCycleOrder.toGraphCycle Q.disk Q.circles P.quotientModel := by
    unfold ActualCircleImages
    simp only [Q.circle_exact]
    exact verified_imageChecks_of_cycleOrders A K
  exact ⟨P.composeLocalZeroCostReduction A.toCycleOrder Q.disk _ Q.circles himg
    (Q.protected T hS hTout hr hvinside)⟩

#print axioms local_zero_cost_reduction_of_some_computed_drawing
#print axioms ComputedQuotientDrawing.protected
#print axioms local_zero_cost_reduction_of_computed_geometry
end Q23.Repair.Normalization
