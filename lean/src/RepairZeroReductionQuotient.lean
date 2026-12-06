import RepairZeroReductionComponents
import RepairNormalizationLiftBuildPath
import RepairNormalizationData

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable (C : NestedJordanCycles D r) (S : GraphCycle G)

/-- An intermediate stage with independent indices for the maximal contact
paths and suppressed routes. Their endpoints and physical edge ownership
are stated in the original graph. There is not yet any quotient graph,
edge incidence, quotient cycle, or topological drawing. -/
structure PhysicalPiecePartition where
  branchCount : ℕ
  routeCount : ℕ
  branch : Fin branchCount → GraphPath G
  route : Fin routeCount → GraphPath G
  branch_in_S : ∀ x, (branch x).vertexSet ⊆ S.vertexSet
  branch_zero : ∀ x, (branch x).edgeSet ⊆ S.edgeSet ∩ circleEdges C
  branch_disjoint : ∀ x y, x ≠ y → Disjoint (branch x).vertexSet (branch y).vertexSet
  covers_S : ∀ u ∈ S.vertexSet, ∃ x, u ∈ (branch x).vertexSet
  route_nonempty : ∀ f, 0 < (route f).length
  route_allowed : ∀ f, (route f).edgeSet ⊆ retainedEdges C S
  route_start_on_S : ∀ f, (route f).start ∈ S.vertexSet
  route_finish_on_S : ∀ f, (route f).finish ∈ S.vertexSet
  route_inner_off_S : ∀ f j, pathInside (route f) j → (route f).vertex j ∉ S.vertexSet
  route_inner_avoids_routes : ∀ f g, f ≠ g → ∀ j,
    pathInside (route f) j → (route f).vertex j ∉ (route g).vertexSet
  route_contains_no_contact_edge : ∀ f e, e ∈ (route f).edgeSet →
    e ∉ S.edgeSet ∩ circleEdges C
  edge_owner : ∀ e ∈ retainedEdges C S, ∃! k : Sum (Fin branchCount) (Fin routeCount),
    e ∈ (Sum.elim branch route k).edgeSet

namespace PhysicalPiecePartition

variable {C S} (P : PhysicalPiecePartition C S)

theorem branch_unique {u : G.Vertex} {x y : Fin P.branchCount}
    (hx : u ∈ (P.branch x).vertexSet) (hy : u ∈ (P.branch y).vertexSet) : x = y := by
  by_contra h
  exact Set.disjoint_left.mp (P.branch_disjoint x y h) hx hy

/-- Incidence is not supplied by a hypothetical quotient. It is obtained from
the unique branch containing the actual endpoint of each original route. -/
noncomputable def branchAt (u : G.Vertex) (h : u ∈ S.vertexSet) : Fin P.branchCount :=
  (P.covers_S u h).choose

theorem branchAt_mem (u : G.Vertex) (h : u ∈ S.vertexSet) :
    u ∈ (P.branch (P.branchAt u h)).vertexSet := (P.covers_S u h).choose_spec

theorem branchAt_eq_iff (u : G.Vertex) (h : u ∈ S.vertexSet) (x : Fin P.branchCount) :
    P.branchAt u h = x ↔ u ∈ (P.branch x).vertexSet := by
  constructor
  · rintro rfl
    exact P.branchAt_mem u h
  · exact P.branch_unique (P.branchAt_mem u h)

noncomputable def quotientGraph : FiniteMultigraph where
  vertexCount := P.branchCount
  edgeCount := P.routeCount
  src f := P.branchAt (P.route f).start (P.route_start_on_S f)
  dst f := P.branchAt (P.route f).finish (P.route_finish_on_S f)

theorem quotient_src_iff (f : P.quotientGraph.Edge) (x : P.quotientGraph.Vertex) :
    P.quotientGraph.src f = x ↔ (P.route f).start ∈ (P.branch x).vertexSet :=
  P.branchAt_eq_iff _ (P.route_start_on_S f) _

theorem quotient_dst_iff (f : P.quotientGraph.Edge) (x : P.quotientGraph.Vertex) :
    P.quotientGraph.dst f = x ↔ (P.route f).finish ∈ (P.branch x).vertexSet :=
  P.branchAt_eq_iff _ (P.route_finish_on_S f) _

/-- An orientation-free physical route endpoint check suffices to prove an
edge step of a cycle in the computed quotient. -/
theorem quotient_incident_iff (f : P.quotientGraph.Edge) (x y : P.quotientGraph.Vertex) :
    P.quotientGraph.Incident f x y ↔
      (((P.route f).start ∈ (P.branch x).vertexSet ∧
        (P.route f).finish ∈ (P.branch y).vertexSet) ∨
       ((P.route f).start ∈ (P.branch y).vertexSet ∧
        (P.route f).finish ∈ (P.branch x).vertexSet)) := by
  unfold FiniteMultigraph.Incident
  rw [P.quotient_src_iff,P.quotient_dst_iff,P.quotient_src_iff,P.quotient_dst_iff]

private theorem path_axes_mem (Q : GraphPath G) (e : G.Edge) (he : e ∈ Q.edgeSet) :
    G.src e ∈ Q.vertexSet ∧ G.dst e ∈ Q.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases Q.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨i.castSucc,h₁.symm⟩,⟨i.succ,h₂.symm⟩⟩
  · exact ⟨⟨i.succ,h₁.symm⟩,⟨i.castSucc,h₂.symm⟩⟩

private theorem owner_eq {e : G.Edge} (he : e ∈ retainedEdges C S)
    {u v : Sum (Fin P.branchCount) (Fin P.routeCount)}
    (hu : e ∈ (Sum.elim P.branch P.route u).edgeSet)
    (hv : e ∈ (Sum.elim P.branch P.route v).edgeSet) : u = v := by
  obtain ⟨w,_,hw⟩ := P.edge_owner e he
  exact (hw u hu).trans (hw v hv).symm

/-- The actual branch/route model follows from the physical partition.
In particular contact maximality and all three disjointness/accounting
obligations are derived, not listed again as hypotheses of the quotient. -/
noncomputable def quotientModel :
    ZeroBranchRouteChecks (H := P.quotientGraph) C S where
  branchPath := P.branch
  branch_in_S := P.branch_in_S
  branch_zero := P.branch_zero
  branch_disjoint := P.branch_disjoint
  covers_S := P.covers_S
  contact_maximal := by
    intro x e heS heC htouch
    obtain ⟨k,hk,_⟩ := P.edge_owner e (Or.inl heS)
    cases k with
    | inl y =>
      have hyd := path_axes_mem (P.branch y) e hk
      have hxy : x = y := htouch.elim
        (fun hx => P.branch_unique hx hyd.1) (fun hx => P.branch_unique hx hyd.2)
      exact hxy.symm ▸ hk
    | inr f => exact (P.route_contains_no_contact_edge f e hk ⟨heS,heC⟩).elim
  route := P.route
  route_nonempty := P.route_nonempty
  route_allowed := P.route_allowed
  route_incidence := fun f => Or.inl ⟨P.branchAt_mem _ (P.route_start_on_S f),
    P.branchAt_mem _ (P.route_finish_on_S f)⟩
  route_inner_avoids_branches := fun f j hj x hmem =>
    P.route_inner_off_S f j hj (P.branch_in_S x hmem)
  route_inner_avoids_routes := P.route_inner_avoids_routes
  route_edge_disjoint := by
    intro f g hne
    apply Set.disjoint_left.mpr
    intro e hf hg
    have he : Sum.inr f = Sum.inr g := P.owner_eq (P.route_allowed f hf) hf hg
    exact hne (Sum.inr.inj he)
  branch_route_edge_disjoint := by
    intro x f
    apply Set.disjoint_left.mpr
    intro e hx hf
    have he : Sum.inl x = Sum.inr f := P.owner_eq (P.route_allowed f hf) hx hf
    cases he
  retained_edge_accounting := by
    intro e he
    obtain ⟨k,hk,_⟩ := P.edge_owner e he
    cases k with
    | inl x => exact Or.inl ⟨x,hk⟩
    | inr f => exact Or.inr ⟨f,hk⟩

private theorem cycle_axes_mem (Q : GraphCycle G) (e : G.Edge) (he : e ∈ Q.edgeSet) :
    G.src e ∈ Q.vertexSet ∧ G.dst e ∈ Q.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases Q.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨i,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨i,h₂.symm⟩⟩

/-- Once a zero branch meets a given specified circle, all vertices of that
branch lie on that exact circle, since distinct circles have disjoint vertices. -/
theorem branch_in_circle_of_contact (x : Fin P.branchCount) (i : Fin r)
    {u : G.Vertex} (hu : u ∈ (P.branch x).vertexSet) (hi : u ∈ (C.circle i).cycle.vertexSet) :
    (P.branch x).vertexSet ⊆ (C.circle i).cycle.vertexSet := by
  let B := P.branch x
  let V := (C.circle i).cycle.vertexSet
  have hstep (j : Fin B.length) : B.vertex j.castSucc ∈ V ↔ B.vertex j.succ ∈ V := by
    have he : B.edge j ∈ circleEdges C := (P.branch_zero x (⟨j,rfl⟩ : B.edge j ∈ B.edgeSet)).2
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp he
    have hEnds := cycle_axes_mem (C.circle k).cycle _ hk
    have hVₖ : B.vertex j.castSucc ∈ (C.circle k).cycle.vertexSet ∧
        B.vertex j.succ ∈ (C.circle k).cycle.vertexSet := by
      rcases B.incidence j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact ⟨h₁ ▸ hEnds.1,h₂ ▸ hEnds.2⟩
      · exact ⟨h₂ ▸ hEnds.2,h₁ ▸ hEnds.1⟩
    by_cases hik : i = k
    · subst k
      exact ⟨fun _ => hVₖ.2,fun _ => hVₖ.1⟩
    · have hd := Set.disjoint_left.mp (C.vertices_disjoint i k hik)
      exact ⟨fun h => (hd h hVₖ.1).elim,fun h => (hd h hVₖ.2).elim⟩
  have hall (j : Fin (B.length+1)) : B.vertex 0 ∈ V ↔ B.vertex j ∈ V := by
    induction j using Fin.induction with
    | zero => exact Iff.rfl
    | succ j ih => exact ih.trans (hstep j)
  obtain ⟨j,rfl⟩ := hu
  rintro w ⟨k,rfl⟩
  exact (hall k).mp ((hall j).mpr hi)

/-- A protected vertex away from all circles is its own complete branch; it
cannot be merged with anything by taking the physical zero-cost quotient. -/
theorem branchAt_singleton_of_off_circles (u : G.Vertex) (hu : u ∈ S.vertexSet)
    (hoff : ∀ i : Fin r, u ∉ (C.circle i).cycle.vertexSet) :
    (P.branch (P.branchAt u hu)).vertexSet = {u} := by
  let x := P.branchAt u hu
  let B := P.branch x
  have hum : u ∈ B.vertexSet := P.branchAt_mem _ _
  have hz : B.length = 0 := by
    by_contra hz
    let k : Fin B.length := ⟨0,by omega⟩
    have he : B.edge k ∈ circleEdges C := (P.branch_zero x (⟨k,rfl⟩ : B.edge k ∈ B.edgeSet)).2
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    have hEnds := cycle_axes_mem (C.circle i).cycle _ hi
    exact hoff i (P.branch_in_circle_of_contact x i
      (path_axes_mem B _ ⟨k,rfl⟩).1 hEnds.1 hum)
  ext w
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨k,hk⟩ := hum
    have he : j = k := by
      apply Fin.ext
      have hj : j.val < B.length + 1 := j.isLt
      have hk : k.val < B.length + 1 := k.isLt
      omega
    exact Set.mem_singleton_iff.mpr (he ▸ hk)
  · rintro rfl
    exact hum

/-- The original exterior terminal and exterior vertex hypotheses determine
their actual quotient branch without any geometric realization choices. -/
theorem branchAt_exterior_singleton (u : G.Vertex) (hu : u ∈ S.vertexSet)
    (hout : D.drawing.vertexPoint u ∉ D.disk.closedDisk) :
    (P.branch (P.branchAt u hu)).vertexSet = {u} := by
  apply P.branchAt_singleton_of_off_circles u hu
  intro i hi
  have hb := ((C.circle i).mem_boundary_iff_vertex u).mpr hi
  rw [(C.circle i).disk.boundary_eq_closed_sdiff_open] at hb
  exact hout (C.disks_in_disk i hb.1)

/-- The original strict nesting guarantees that the protected innermost
vertex is not contracted with a circle contact. -/
theorem branchAt_innermost_singleton (u : G.Vertex) (hu : u ∈ S.vertexSet) (hr : 0 < r)
    (hin : ∀ i : Fin r, i.val = 0 →
      D.drawing.vertexPoint u ∈ (C.circle i).disk.openDisk) :
    (P.branch (P.branchAt u hu)).vertexSet = {u} := by
  apply P.branchAt_singleton_of_off_circles u hu
  intro i hi
  have hb := ((C.circle i).mem_boundary_iff_vertex u).mpr hi
  rw [(C.circle i).disk.boundary_eq_closed_sdiff_open] at hb
  apply hb.2
  by_cases hzero : i.val = 0
  · exact hin i hzero
  · let z : Fin r := ⟨0,hr⟩
    apply C.nesting z i (by change 0 < i.val; omega)
    obtain ⟨w,_,hw⟩ := hin z rfl
    exact ⟨w,hw⟩

#print axioms branchAt_exterior_singleton
#print axioms branchAt_innermost_singleton

/-- The already verified separation of contacts now applies to the actual
computed quotient roots. In particular every specified image circle has at
least two eligible distinct quotient vertices before any cyclic order is
constructed. -/
theorem two_circle_branches_of_reduction_inputs {T : Set G.Vertex} {v : G.Vertex}
    (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet) (i : Fin r) :
    ∃ a b : P.quotientGraph.Vertex, a ≠ b ∧
      (P.branch a).vertexSet ⊆ (C.circle i).cycle.vertexSet ∧
      (P.branch b).vertexSet ⊆ (C.circle i).cycle.vertexSet := by
  obtain ⟨x,hx,y,hy,_,hsep⟩ :=
    local_zero_reduction_two_contacts D T r C S v hT hTout hr hvinside hS hvS i
  let a := P.branchAt x hx.1
  let b := P.branchAt y hy.1
  have hxa : x ∈ (P.branch a).vertexSet := P.branchAt_mem x hx.1
  have hyb : y ∈ (P.branch b).vertexSet := P.branchAt_mem y hy.1
  have ha := P.branch_in_circle_of_contact a i hxa hx.2
  have hb := P.branch_in_circle_of_contact b i hyb hy.2
  refine ⟨a,b,?_,ha,hb⟩
  intro hab
  have hya : y ∈ (P.branch a).vertexSet := hab.symm ▸ hyb
  obtain ⟨Q,hQ₀,hQ₁,hV,hE⟩ := branch_subpath_exists (P.branch a) x y hxa hya
  apply hsep Q hQ₀ hQ₁ (hV.trans ha)
  exact hE.trans (fun e he => (P.branch_zero a he).1)

#print axioms branch_in_circle_of_contact
#print axioms branchAt_singleton_of_off_circles
#print axioms two_circle_branches_of_reduction_inputs

/-- If a physical route contains any S edge, both ends of that edge are S
vertices and cannot be interior to the route. It is therefore the entire
length-one route. In particular this applies to every original exterior edge. -/
theorem route_singleton_of_S_edge (f : P.quotientGraph.Edge) (e : G.Edge)
    (heS : e ∈ S.edgeSet) (he : e ∈ (P.route f).edgeSet) :
    (P.route f).length = 1 ∧ (P.route f).edgeSet = {e} := by
  let Q := P.route f
  obtain ⟨k,hk⟩ := he
  have hEnds := cycle_axes_mem S e heS
  have hpair : Q.vertex k.castSucc ∈ S.vertexSet ∧ Q.vertex k.succ ∈ S.vertexSet := by
    have hk' : Q.edge k = e := hk
    have hinc := Q.incidence k
    rw [hk'] at hinc
    rcases hinc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨h₁ ▸ hEnds.1,h₂ ▸ hEnds.2⟩
    · exact ⟨h₂ ▸ hEnds.2,h₁ ▸ hEnds.1⟩
  have hzero : k.val = 0 := by
    by_contra hz
    exact P.route_inner_off_S f k.castSucc
      ⟨by change 0 < k.val; omega, k.isLt⟩ hpair.1
  have hlast : k.val + 1 = Q.length := by
    by_contra hz
    have hklt : k.val < Q.length := k.isLt
    exact P.route_inner_off_S f k.succ
      ⟨by change 0 < k.val+1; omega, by change k.val+1 < Q.length; omega⟩ hpair.2
  have hlen : Q.length = 1 := by omega
  refine ⟨hlen,?_⟩
  change Q.edgeSet = {e}
  ext w
  constructor
  · rintro ⟨j,rfl⟩
    have hj : j = k := by
      apply Fin.ext
      have hjlt : j.val < Q.length := j.isLt
      omega
    exact Set.mem_singleton_iff.mpr (hj ▸ hk)
  · rintro rfl
    exact ⟨k,hk⟩

/-- Every off-circle S edge survives as a unique positive quotient edge.
This is a physical origin map, independent of the image cycles and drawing. -/
theorem exists_unique_route_for_off_circle_S_edge (e : G.Edge)
    (heS : e ∈ S.edgeSet) (heC : e ∉ circleEdges C) :
    ∃! f : P.quotientGraph.Edge, (P.route f).length = 1 ∧ (P.route f).edgeSet = {e} := by
  obtain ⟨k,hk,_⟩ := P.edge_owner e (Or.inl heS)
  cases k with
  | inl x => exact (heC (P.branch_zero x hk).2).elim
  | inr f =>
    refine ⟨f,P.route_singleton_of_S_edge f e heS hk,?_⟩
    intro g hg
    have hg' : e ∈ (P.route g).edgeSet := hg.2.symm ▸ Set.mem_singleton e
    have he : Sum.inr g = Sum.inr f := P.owner_eq (Or.inl heS) hg' hk
    exact Sum.inr.inj he

/-- In particular an original not-locally-drawn S edge cannot be lost by
the route model, because every actual input-circle edge is locally drawn. -/
theorem exists_unique_route_for_exterior_S_edge (e : ExteriorSEdge (D := D) S) :
    ∃! f : P.quotientGraph.Edge, (P.route f).length = 1 ∧ (P.route f).edgeSet = {e.val} := by
  apply P.exists_unique_route_for_off_circle_S_edge e.val e.property.1
  intro hc
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
  exact e.property.2 ((C.circle i).edges_local hi)

#print axioms route_singleton_of_S_edge
#print axioms exists_unique_route_for_off_circle_S_edge
#print axioms exists_unique_route_for_exterior_S_edge

/-- To present a quotient cycle one only supplies a physical cyclic order of
distinct branch and route identifiers, with the original route endpoint
memberships. The actual graph cycle is then checked by Lean. -/
structure CycleOrder where
  length : ℕ
  length_ge_two : 2 ≤ length
  vertex : Fin length → Fin P.branchCount
  edge : Fin length → Fin P.routeCount
  vertex_injective : Function.Injective vertex
  edge_injective : Function.Injective edge
  touches : ∀ i : Fin length, let j := cycleNext length (by omega) i
    (((P.route (edge i)).start ∈ (P.branch (vertex i)).vertexSet ∧
      (P.route (edge i)).finish ∈ (P.branch (vertex j)).vertexSet) ∨
     ((P.route (edge i)).start ∈ (P.branch (vertex j)).vertexSet ∧
      (P.route (edge i)).finish ∈ (P.branch (vertex i)).vertexSet))

noncomputable def CycleOrder.toGraphCycle (O : P.CycleOrder) : GraphCycle P.quotientGraph where
  length := O.length
  length_ge_two := O.length_ge_two
  vertex := O.vertex
  edge := O.edge
  vertex_injective := O.vertex_injective
  edge_injective := O.edge_injective
  incidence := fun i => (P.quotient_incident_iff _ _ _).mpr (O.touches i)

variable {T : Set G.Vertex} {v : G.Vertex}

/-- Exact final composition with the remaining geometric children. Every
later check refers to the computed graph, not a freestanding abstract model
or an unrelated cycle. -/
noncomputable def composeLocalZeroCostReduction (O : P.CycleOrder)
    (D' : LocalDiskEmbedding P.quotientGraph) (T' : Set P.quotientGraph.Vertex)
    (C' : NestedJordanCycles D' r)
    (I : ActualCircleImages C S (O.toGraphCycle) D' C' P.quotientModel)
    (K : ProtectedChecks C S O.toGraphCycle T T' v D' C' P.quotientModel) :
    LocalZeroCostReduction D T r C S v where
  graph := P.quotientGraph
  disk := D'
  terminals := T'
  cycle := O.toGraphCycle
  circles := C'
  model := P.quotientModel
  images := I
  preserve := K

#print axioms quotient_incident_iff
#print axioms quotientModel
#print axioms CycleOrder.toGraphCycle
#print axioms composeLocalZeroCostReduction

end PhysicalPiecePartition
end Q23.Repair.Normalization
