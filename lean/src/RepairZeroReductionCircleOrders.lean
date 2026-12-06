import RepairZeroReductionCycleOrders

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S) (i : Fin r)

/-- Exact data for an input circle's order of branches and retained routes.
These fields do not assume a Jordan drawing of the computed quotient. -/
structure CircleOrderCertificate where
  order : P.CycleOrder
  branches_exact : ∀ x : P.quotientGraph.Vertex,
    x ∈ order.toGraphCycle.vertexSet ↔
      (P.branch x).vertexSet ⊆ (C.circle i).cycle.vertexSet
  routes_exact : ∀ f : P.quotientGraph.Edge,
    f ∈ order.toGraphCycle.edgeSet ↔
      (P.route f).edgeSet ⊆ (C.circle i).cycle.edgeSet

namespace CircleOrderCertificate
variable {P i} (A : CircleOrderCertificate P i)

theorem image_vertices_forward (x : P.quotientGraph.Vertex)
    (hx : x ∈ A.order.toGraphCycle.vertexSet) :
    (P.branch x).vertexSet ⊆ (C.circle i).cycle.vertexSet := (A.branches_exact x).mp hx

theorem image_routes_forward (f : P.quotientGraph.Edge)
    (hf : f ∈ A.order.toGraphCycle.edgeSet) :
    (P.route f).edgeSet ⊆ (C.circle i).cycle.edgeSet := (A.routes_exact f).mp hf

#print axioms image_vertices_forward
#print axioms image_routes_forward
end CircleOrderCertificate
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

private theorem path_ends_mem (Q : GraphPath G) (e : G.Edge) (he : e ∈ Q.edgeSet) :
    G.src e ∈ Q.vertexSet ∧ G.dst e ∈ Q.vertexSet := by
  obtain ⟨j,rfl⟩ := he
  rcases Q.incidence j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨j.castSucc,h₁.symm⟩,⟨j.succ,h₂.symm⟩⟩
  · exact ⟨⟨j.succ,h₁.symm⟩,⟨j.castSucc,h₂.symm⟩⟩

private theorem cycle_ends_mem (Q : GraphCycle G) (e : G.Edge) (he : e ∈ Q.edgeSet) :
    G.src e ∈ Q.vertexSet ∧ G.dst e ∈ Q.vertexSet := by
  obtain ⟨j,rfl⟩ := he
  rcases Q.incidence j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨j,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨j,h₂.symm⟩⟩

private theorem incident_mem_ends {e : G.Edge} {u v : G.Vertex} {A : Set G.Vertex}
    (h : G.Incident e u v) (hs : G.src e ∈ A) (hd : G.dst e ∈ A) :
    u ∈ A ∧ v ∈ A := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨h₁ ▸ hs,h₂ ▸ hd⟩
  · exact ⟨h₂ ▸ hd,h₁ ▸ hs⟩

private theorem path_vertex_uses_edge (Q : GraphPath G) (hQ : 0 < Q.length) {u : G.Vertex}
    (hu : u ∈ Q.vertexSet) :
    ∃ e ∈ Q.edgeSet, G.IncidentAt e u := by
  obtain ⟨j,rfl⟩ := hu
  cases j using Fin.cases with
  | zero =>
    let k : Fin Q.length := ⟨0,hQ⟩
    have he : k.castSucc = 0 := Fin.ext rfl
    have h := Q.incidence k
    rw [he] at h
    exact ⟨Q.edge k,⟨k,rfl⟩,h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
  | succ k =>
    have h := Q.incidence k
    exact ⟨Q.edge k,⟨k,rfl⟩,h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩

private theorem path_vertex_is_interior_of_offS (f : P.quotientGraph.Edge)
    (j : Fin ((P.route f).length+1)) (h : (P.route f).vertex j ∉ S.vertexSet) :
    pathInside (P.route f) j := by
  have h₀ : j.val ≠ 0 := by
    intro he
    have he' : j = 0 := Fin.ext he
    exact h (he'.symm ▸ P.route_start_on_S f)
  have h₁ : j.val ≠ (P.route f).length := by
    intro he
    have he' : j = Fin.last (P.route f).length := Fin.ext he
    exact h (he'.symm ▸ P.route_finish_on_S f)
  have hlt := j.isLt
  exact ⟨by omega,by omega⟩

/-- An actual suppressed route meeting a specified circle edge is wholly
on that same circle: its internal vertices are off S, and two distinct
input circles are vertex-disjoint. -/
theorem circle_route_of_one_edge (f : P.quotientGraph.Edge) (i : Fin r)
    {e : G.Edge} (he : e ∈ (P.route f).edgeSet) (hi : e ∈ (C.circle i).cycle.edgeSet) :
    (P.route f).edgeSet ⊆ (C.circle i).cycle.edgeSet := by
  let Q := P.route f
  let J := (C.circle i).cycle
  have hedge (k : Fin Q.length) (u : G.Vertex) (hu : u ∉ S.vertexSet)
      (hI : G.IncidentAt (Q.edge k) u) (hJ : u ∈ J.vertexSet) :
      Q.edge k ∈ J.edgeSet := by
    rcases P.route_allowed f (⟨k,rfl⟩ : Q.edge k ∈ Q.edgeSet) with hS | hC
    · have hv := cycle_ends_mem S _ hS
      exact (hu (hI.elim (fun h => h ▸ hv.1) (fun h => h ▸ hv.2))).elim
    · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hC
      have hv := cycle_ends_mem (C.circle l).cycle _ hl
      have hul : u ∈ (C.circle l).cycle.vertexSet :=
        hI.elim (fun h => h ▸ hv.1) (fun h => h ▸ hv.2)
      have hil : i = l := by
        by_contra hne
        exact Set.disjoint_left.mp (C.vertices_disjoint i l hne) hJ hul
      subst l
      exact hl
  have hstep (k : ℕ) (hk : k+1<Q.length) :
      Q.edge ⟨k,by omega⟩ ∈ J.edgeSet ↔ Q.edge ⟨k+1,hk⟩ ∈ J.edgeSet := by
    let a : Fin Q.length := ⟨k,by omega⟩
    let b : Fin Q.length := ⟨k+1,hk⟩
    have hab : a.succ = b.castSucc := Fin.ext rfl
    let u := Q.vertex a.succ
    have hu : u ∉ S.vertexSet := P.route_inner_off_S f a.succ
      ⟨by change 0 < k+1; omega,by change k+1 < Q.length; exact hk⟩
    have ha : G.IncidentAt (Q.edge a) u := (Q.incidence a).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    have hb : G.IncidentAt (Q.edge b) u := by
      change G.IncidentAt (Q.edge b) (Q.vertex a.succ)
      rw [hab]
      exact (Q.incidence b).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    constructor
    · intro h
      have hv := cycle_ends_mem J _ h
      exact hedge b u hu hb (ha.elim (fun h => h ▸ hv.1) (fun h => h ▸ hv.2))
    · intro h
      have hv := cycle_ends_mem J _ h
      exact hedge a u hu ha (hb.elim (fun h => h ▸ hv.1) (fun h => h ▸ hv.2))
  have hconst (k : ℕ) (hk : k < Q.length) :
      Q.edge ⟨0,P.route_nonempty f⟩ ∈ J.edgeSet ↔ Q.edge ⟨k,hk⟩ ∈ J.edgeSet := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hstep k hk)
  obtain ⟨k,rfl⟩ := he
  rintro e ⟨j,rfl⟩
  exact (hconst j.val j.isLt).mp ((hconst k.val k.isLt).mpr hi)

theorem circle_route_vertices_of_edge_subset (f : P.quotientGraph.Edge) (i : Fin r)
    (h : (P.route f).edgeSet ⊆ (C.circle i).cycle.edgeSet) :
    (P.route f).vertexSet ⊆ (C.circle i).cycle.vertexSet := by
  intro u hu
  obtain ⟨e,he,hI⟩ := path_vertex_uses_edge (P.route f) (P.route_nonempty f) hu
  have hends := cycle_ends_mem (C.circle i).cycle e (h he)
  exact hI.elim (fun h => h ▸ hends.1) (fun h => h ▸ hends.2)

/-- Every original noncontact circle edge is carried by its actual unique
whole-circle route. -/
theorem circle_edge_route (i : Fin r) (e : G.Edge)
    (he : e ∈ (C.circle i).cycle.edgeSet) (hS : e ∉ S.edgeSet) :
    ∃! f : P.quotientGraph.Edge, e ∈ (P.route f).edgeSet ∧
      (P.route f).edgeSet ⊆ (C.circle i).cycle.edgeSet := by
  have hR : e ∈ retainedEdges C S := Or.inr (Set.mem_iUnion.mpr ⟨i,he⟩)
  obtain ⟨k,hk,hu⟩ := P.edge_owner e hR
  cases k with
  | inl x => exact (hS (P.branch_zero x hk).1).elim
  | inr f =>
    refine ⟨f,⟨hk,circle_route_of_one_edge P f i hk he⟩,?_⟩
    intro g hg
    exact Sum.inr.inj (hu (Sum.inr g) hg.1)

#print axioms circle_route_of_one_edge
#print axioms circle_route_vertices_of_edge_subset
#print axioms circle_edge_route
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

private theorem contact_arc_vertices_subset (A R : GraphPath G) (hA : 0 < A.length)
    (hE : A.edgeSet ⊆ R.edgeSet) : A.vertexSet ⊆ R.vertexSet := by
  intro u hu
  obtain ⟨e,he,hI⟩ := path_vertex_uses_edge A hA hu
  have h := path_ends_mem R e (hE he)
  exact hI.elim (fun he => he ▸ h.1) (fun he => he ▸ h.2)

private theorem route_for_arc_edge (A : GraphPath G) (i : Fin r)
    (hE : A.edgeSet ⊆ (C.circle i).cycle.edgeSet) (hn : Disjoint A.edgeSet S.edgeSet)
    (j : Fin A.length) :
    ∃ f : P.quotientGraph.Edge, A.edge j ∈ (P.route f).edgeSet := by
  have hA : A.edge j ∈ A.edgeSet := ⟨j,rfl⟩
  have hS : A.edge j ∉ S.edgeSet := fun he => Set.disjoint_left.mp hn hA he
  obtain ⟨f,hf,_⟩ := circle_edge_route P i (A.edge j) (hE hA) hS
  exact ⟨f,hf.1⟩

/-- Every actual circle subpath between two S-contacts, without intervening S
vertices or shared S-edges, is exactly one of the physical quotient routes.
The proof uses the already verified route partition, not a new choice of
circle arcs. -/
theorem contact_arc_is_exact_route (A : GraphPath G) (i : Fin r) (hA : 0 < A.length)
    (hE : A.edgeSet ⊆ (C.circle i).cycle.edgeSet) (hn : Disjoint A.edgeSet S.edgeSet)
    (hStart : A.start ∈ S.vertexSet) (hFinish : A.finish ∈ S.vertexSet)
    (hOff : ∀ j, pathInside A j → A.vertex j ∉ S.vertexSet) :
    ∃! f : P.quotientGraph.Edge, (P.route f).edgeSet = A.edgeSet := by
  classical
  choose f hf using route_for_arc_edge P A i hE hn
  have fsame (k : ℕ) (hk : k+1 < A.length) :
      f ⟨k,by omega⟩ = f ⟨k+1,hk⟩ := by
    let a : Fin A.length := ⟨k,by omega⟩
    let b : Fin A.length := ⟨k+1,hk⟩
    have hab : a.succ = b.castSucc := Fin.ext rfl
    have ha := path_ends_mem (P.route (f a)) _ (hf a)
    have hb := path_ends_mem (P.route (f b)) _ (hf b)
    have ha' := (incident_mem_ends (A.incidence a) ha.1 ha.2).2
    have hb' := (incident_mem_ends (A.incidence b) hb.1 hb.2).1
    rw [← hab] at hb'
    have hnot : A.vertex a.succ ∉ S.vertexSet := hOff a.succ
      ⟨by change 0 < k+1; omega,by change k+1<A.length; exact hk⟩
    obtain ⟨j,hj⟩ := ha'
    have hOff' : (P.route (f a)).vertex j ∉ S.vertexSet := hj.symm ▸ hnot
    have hj' := path_vertex_is_interior_of_offS P (f a) j hOff'
    by_contra hne
    exact P.route_inner_avoids_routes (f a) (f b) hne j hj' (hj.symm ▸ hb')
  let k₀ : Fin A.length := ⟨0,hA⟩
  let g := f k₀
  let R := P.route g
  have hall (k : ℕ) (hk : k < A.length) : f ⟨k,hk⟩ = g := by
    induction k with
    | zero => rfl
    | succ k ih => exact (fsame k hk).symm.trans (ih (by omega))
  have hSub : A.edgeSet ⊆ R.edgeSet := by
    rintro e ⟨j,rfl⟩
    have he := hall j.val j.isLt
    have hmem := hf j
    rw [he] at hmem
    exact hmem
  obtain ⟨a,b,ha,hb,_,heq⟩ :=
    graphPath_subpath_index_interval A R (contact_arc_vertices_subset A R hA hSub) hSub
  have at_end (j : Fin (R.length+1)) (hj : R.vertex j ∈ S.vertexSet) :
      j.val = 0 ∨ j.val = R.length := by
    by_contra! h
    have hjL := j.isLt
    exact P.route_inner_off_S g j ⟨by omega,by change j.val < R.length; omega⟩ hj
  have h₀ := at_end a (ha.symm ▸ hStart)
  have h₁ := at_end b (hb.symm ▸ hFinish)
  have hab : a.val ≠ b.val := by
    intro h
    have h' := congrArg R.vertex (Fin.ext h : a = b)
    have he := A.vertex_injective (ha.symm.trans (h'.trans hb))
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero,Fin.val_last] at hv
    omega
  have hCover : R.edgeSet ⊆ A.edgeSet := by
    rw [heq]
    rintro e ⟨j,rfl⟩
    have hj := j.isLt
    exact ⟨j,rfl,by omega,by omega⟩
  have hExact : R.edgeSet = A.edgeSet := Subset.antisymm hCover hSub
  refine ⟨g,hExact,?_⟩
  intro g' hg'
  have hA₀ : A.edge k₀ ∈ A.edgeSet := ⟨k₀,rfl⟩
  have h₂ : A.edge k₀ ∈ (P.route g').edgeSet := hg'.symm ▸ hA₀
  have h₁ : A.edge k₀ ∈ (P.route g).edgeSet := hExact.symm ▸ hA₀
  by_contra hne
  exact Set.disjoint_left.mp (P.quotientModel.route_edge_disjoint g' g hne) h₂ h₁

#print axioms contact_arc_is_exact_route
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

private theorem circle_image_edges_cover
    (i : Fin r) (A : CircleOrderCertificate P i) (e : G.Edge)
    (he : e ∈ (C.circle i).cycle.edgeSet) :
    (∃ x ∈ A.order.toGraphCycle.vertexSet, e ∈ (P.branch x).edgeSet) ∨
    (∃ f ∈ A.order.toGraphCycle.edgeSet, e ∈ (P.route f).edgeSet) := by
  have hC : e ∈ circleEdges C := Set.mem_iUnion.mpr ⟨i,he⟩
  obtain ⟨k,hk,_⟩ := P.edge_owner e (Or.inr hC)
  cases k with
  | inl x =>
    have hX := P.branch_in_circle_of_contact x i
      (path_ends_mem (P.branch x) e hk).1 (cycle_ends_mem (C.circle i).cycle e he).1
    exact Or.inl ⟨x,(A.branches_exact x).mpr hX,hk⟩
  | inr f =>
    exact Or.inr ⟨f,(A.routes_exact f).mpr (circle_route_of_one_edge P f i hk he),hk⟩

private theorem circle_image_vertices_cover
    (i : Fin r) (A : CircleOrderCertificate P i) (u : G.Vertex)
    (hu : u ∈ (C.circle i).cycle.vertexSet) :
    (∃ x ∈ A.order.toGraphCycle.vertexSet, u ∈ (P.branch x).vertexSet) ∨
    (∃ f ∈ A.order.toGraphCycle.edgeSet, u ∈ (P.route f).vertexSet) := by
  obtain ⟨j,rfl⟩ := hu
  let J := (C.circle i).cycle
  have he : J.edge j ∈ J.edgeSet := ⟨j,rfl⟩
  rcases circle_image_edges_cover i A _ he with ⟨x,hx,hxe⟩ | ⟨f,hf,hfe⟩
  · have hv := path_ends_mem (P.branch x) (J.edge j) hxe
    exact Or.inl ⟨x,hx,(incident_mem_ends (J.incidence j) hv.1 hv.2).1⟩
  · have hv := path_ends_mem (P.route f) (J.edge j) hfe
    exact Or.inr ⟨f,hf,(incident_mem_ends (J.incidence j) hv.1 hv.2).1⟩

/-- Once the original circle orders are sorted, the exact full image
equations follow. Coverage and no-extra-edges cannot be omitted or supplied
by an unrelated geometric drawing. -/
theorem verified_imageChecks_of_cycleOrders (A : SpanningSeams P)
    (K : ∀ i : Fin r, CircleOrderCertificate P i) :
    ImageChecks C S A.toCycleOrder.toGraphCycle (fun i => (K i).order.toGraphCycle) P.quotientModel := by
  constructor
  · intro x
    rw [A.toCycleOrder_spans]
    constructor
    · intro _
      have hx : (P.branch x).start ∈ (P.branch x).vertexSet := ⟨0,rfl⟩
      exact ⟨(P.branch x).start,P.branch_in_S x hx,hx⟩
    · intro _
      exact Set.mem_univ x
  · exact A.toCycleOrder_exact_image
  · intro i x
    exact (K i).image_vertices_forward x
  · intro i f
    exact (K i).image_routes_forward f
  · intro i u hu
    exact circle_image_vertices_cover i (K i) u hu
  · intro i e he
    exact circle_image_edges_cover i (K i) e he
  · intro f
    let j : Fin (P.route f).length := ⟨0,P.route_nonempty f⟩
    let e := (P.route f).edge j
    have he : e ∈ (P.route f).edgeSet := ⟨j,rfl⟩
    rcases P.route_allowed f he with heS | heC
    · have hz := P.route_contains_no_contact_edge f e he
      have heC : e ∉ circleEdges C := fun h => hz ⟨heS,h⟩
      exact Or.inl ((A.toCycleOrder_exact_image f).mpr
        ⟨e,heS,heC,P.route_singleton_of_S_edge f e heS he⟩)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp heC
      exact Or.inr ⟨i,((K i).routes_exact f).mpr (circle_route_of_one_edge P f i he hi)⟩

#print axioms verified_imageChecks_of_cycleOrders
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S) (i : Fin r)

/-- List of actual oriented gaps between the circle's maximal contact
branches, in cyclic order. Gap coordinates are in the original graph. The
remaining ordering theorem is to obtain this list by walking around the
specified input circle, not by postulating a new drawn quotient. -/
structure CircleGapOrder where
  length : ℕ
  long : 2 ≤ length
  vertex : Fin length ≃ {x : P.quotientGraph.Vertex //
    (P.branch x).vertexSet ⊆ (C.circle i).cycle.vertexSet}
  arc : Fin length → GraphPath G
  positive : ∀ k, 0 < (arc k).length
  edge_subset : ∀ k, (arc k).edgeSet ⊆ (C.circle i).cycle.edgeSet
  avoids_S : ∀ k, Disjoint (arc k).edgeSet S.edgeSet
  interior_off_S : ∀ k j, pathInside (arc k) j → (arc k).vertex j ∉ S.vertexSet
  neighbors : ∀ k : Fin length, let l := cycleNext length (by omega) k
    (arc k).start ∈ (P.branch (vertex k).val).vertexSet ∧
    (arc k).finish ∈ (P.branch (vertex l).val).vertexSet
  edges_disjoint : ∀ k l, k ≠ l → Disjoint (arc k).edgeSet (arc l).edgeSet
  edges_cover : ∀ e ∈ (C.circle i).cycle.edgeSet, e ∉ S.edgeSet →
    ∃ k, e ∈ (arc k).edgeSet

namespace CircleGapOrder
variable {P i} (A : CircleGapOrder P i)

private theorem route_matches (k : Fin A.length) :
    ∃! f : P.quotientGraph.Edge, (P.route f).edgeSet = (A.arc k).edgeSet :=
  contact_arc_is_exact_route P (A.arc k) i (A.positive k) (A.edge_subset k) (A.avoids_S k)
    (P.branch_in_S _ (A.neighbors k).1) (P.branch_in_S _ (A.neighbors k).2) (A.interior_off_S k)

noncomputable def routeOf (k : Fin A.length) : P.quotientGraph.Edge :=
  Classical.choose (A.route_matches k)

theorem routeOf_spec (k : Fin A.length) : (P.route (A.routeOf k)).edgeSet = (A.arc k).edgeSet :=
  (Classical.choose_spec (A.route_matches k)).1

theorem routeOf_injective : Function.Injective A.routeOf := by
  intro k l h
  by_contra hn
  have hi := A.routeOf_spec k
  have hj := A.routeOf_spec l
  rw [h] at hi
  have he : (A.arc k).edgeSet = (A.arc l).edgeSet := hi.symm.trans hj
  let j : Fin (A.arc k).length := ⟨0,A.positive k⟩
  have hmem : (A.arc k).edge j ∈ (A.arc k).edgeSet := ⟨j,rfl⟩
  exact Set.disjoint_left.mp (A.edges_disjoint k l hn) hmem (he ▸ hmem)

private theorem routeOf_oriented_ends (k : Fin A.length) :
    ((P.route (A.routeOf k)).start = (A.arc k).start ∧
      (P.route (A.routeOf k)).finish = (A.arc k).finish) ∨
    ((P.route (A.routeOf k)).start = (A.arc k).finish ∧
      (P.route (A.routeOf k)).finish = (A.arc k).start) := by
  let f := A.routeOf k
  let Q := P.route f
  let R := A.arc k
  have hE : R.edgeSet ⊆ Q.edgeSet := (A.routeOf_spec k).symm.subset
  obtain ⟨a,b,ha,hb,_,_⟩ :=
    graphPath_subpath_index_interval R Q (contact_arc_vertices_subset R Q (A.positive k) hE) hE
  have endIndex (j : Fin (Q.length+1)) (h : Q.vertex j ∈ S.vertexSet) :
      j = 0 ∨ j = Fin.last Q.length := by
    by_cases hz : j.val = 0
    · exact Or.inl (Fin.ext hz)
    · by_cases he : j.val = Q.length
      · exact Or.inr (Fin.ext he)
      · have hh : j.val < Q.length+1 := j.isLt
        exact (P.route_inner_off_S f j ⟨by omega,by change j.val < Q.length; omega⟩ h).elim
  have hsa : Q.vertex a ∈ S.vertexSet := ha.symm ▸ P.branch_in_S _ (A.neighbors k).1
  have hsb : Q.vertex b ∈ S.vertexSet := hb.symm ▸ P.branch_in_S _ (A.neighbors k).2
  have habne : a ≠ b := by
    intro he
    subst b
    have h := R.vertex_injective (ha.symm.trans hb)
    have hv := congrArg Fin.val h
    have hpos : 0 < R.length := A.positive k
    simp only [Fin.val_zero,Fin.val_last] at hv
    omega
  rcases endIndex a hsa with h₁ | h₁ <;> rcases endIndex b hsb with h₂ | h₂
  · exact (habne (h₁.trans h₂.symm)).elim
  · rw [h₁] at ha
    rw [h₂] at hb
    exact Or.inl ⟨ha,hb⟩
  · rw [h₁] at ha
    rw [h₂] at hb
    exact Or.inr ⟨hb,ha⟩
  · exact (habne (h₁.trans h₂.symm)).elim

noncomputable def toCycleOrder : P.CycleOrder where
  length := A.length
  length_ge_two := A.long
  vertex k := (A.vertex k).val
  vertex_injective := by
    intro k l h
    exact A.vertex.injective (Subtype.ext h)
  edge := A.routeOf
  edge_injective := A.routeOf_injective
  touches := by
    intro k
    obtain ⟨ha,hb⟩ := A.neighbors k
    rcases A.routeOf_oriented_ends k with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁.symm ▸ ha,h₂.symm ▸ hb⟩
    · exact Or.inr ⟨h₁.symm ▸ hb,h₂.symm ▸ ha⟩

/-- The remaining image claims are exact, not merely forward inclusion:
a circle-order lists all and only the original circle's branches and routes. -/
noncomputable def toCircleOrderCertificate : CircleOrderCertificate P i where
  order := A.toCycleOrder
  branches_exact := by
    intro x
    constructor
    · rintro ⟨k,rfl⟩
      exact (A.vertex k).property
    · intro hx
      exact ⟨A.vertex.symm ⟨x,hx⟩,congrArg Subtype.val (A.vertex.apply_symm_apply ⟨x,hx⟩)⟩
  routes_exact := by
    intro f
    constructor
    · rintro ⟨k,rfl⟩
      change (P.route (A.routeOf k)).edgeSet ⊆ (C.circle i).cycle.edgeSet
      rw [A.routeOf_spec]
      exact A.edge_subset k
    · intro hf
      let j : Fin (P.route f).length := ⟨0,P.route_nonempty f⟩
      let e := (P.route f).edge j
      have he : e ∈ (P.route f).edgeSet := ⟨j,rfl⟩
      have heJ := hf he
      have heS : e ∉ S.edgeSet := fun hs =>
        P.route_contains_no_contact_edge f e he ⟨hs,Set.mem_iUnion.mpr ⟨i,heJ⟩⟩
      obtain ⟨k,hk⟩ := A.edges_cover e heJ heS
      have hk' : e ∈ (P.route (A.routeOf k)).edgeSet := A.routeOf_spec k ▸ hk
      refine ⟨k,?_⟩
      change A.routeOf k = f
      by_contra hne
      exact Set.disjoint_left.mp (P.quotientModel.route_edge_disjoint _ _ hne) hk' he

#print axioms toCycleOrder
#print axioms toCircleOrderCertificate
end CircleGapOrder
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

 /-- There is a noncontact incoming edge at a genuine S-contact, provided
the specified circle meets two different branches. Thus one can cut there
without splitting either contact branch and start the linear catalogue on
a physical branch vertex. -/
theorem circle_cut_before_contact (i : Fin r)
    (h : ∃ x y : P.quotientGraph.Vertex, x ≠ y ∧
       (P.branch x).vertexSet ⊆ (C.circle i).cycle.vertexSet ∧
       (P.branch y).vertexSet ⊆ (C.circle i).cycle.vertexSet) :
    ∃ b : Fin (C.circle i).cycle.length, (C.circle i).cycle.edge b ∉ S.edgeSet ∧
      (C.circle i).cycle.vertex (cycleNext (C.circle i).cycle.length
        (by have := (C.circle i).cycle.length_ge_two; omega) b) ∈ S.vertexSet := by
  classical
  let J := (C.circle i).cycle
  obtain ⟨x,y,hxy,hxJ,hyJ⟩ := h
  obtain ⟨a,ha⟩ := hxJ (show (P.branch x).start ∈ (P.branch x).vertexSet from ⟨0,rfl⟩)
  obtain ⟨b,hb⟩ := hyJ (show (P.branch y).start ∈ (P.branch y).vertexSet from ⟨0,rfl⟩)
  have haX : J.vertex a ∈ (P.branch x).vertexSet := ha.symm ▸ (⟨0,rfl⟩ :
    (P.branch x).start ∈ (P.branch x).vertexSet)
  have hbY : J.vertex b ∈ (P.branch y).vertexSet := hb.symm ▸ (⟨0,rfl⟩ :
    (P.branch y).start ∈ (P.branch y).vertexSet)
  have hab : a ≠ b := by
    intro h
    exact Set.disjoint_left.mp (P.branch_disjoint x y hxy) haX (h.symm ▸ hbY)
  by_contra! hno
  have hin (j : Fin J.length)
      (hs : J.vertex (cycleNext J.length (by have := J.length_ge_two; omega) j) ∈ S.vertexSet) :
      J.edge j ∈ S.edgeSet := by
    by_contra h
    exact hno j h hs
  obtain ⟨I⟩ := cycleArcIndex_exists J.length a b hab
  let d := cycleForwardDistance J.length a b
  have hZ (k : Fin (d+1)) : J.vertex (I.index k) ∈ (P.branch y).vertexSet := by
    induction k using Fin.reverseInduction with
    | last =>
      rw [I.last]
      exact hbY
    | cast k ih =>
      have hY : J.vertex (cycleNext J.length (by have := J.length_ge_two; omega)
          (I.index k.castSucc)) ∈ (P.branch y).vertexSet := by
        rw [← I.step]
        exact ih
      have hE := hin (I.index k.castSucc) (P.branch_in_S y hY)
      have hC : J.edge (I.index k.castSucc) ∈ circleEdges C :=
        Set.mem_iUnion.mpr ⟨i,⟨I.index k.castSucc,rfl⟩⟩
      have hinc := J.incidence (I.index k.castSucc)
      have hT :
          G.src (J.edge (I.index k.castSucc)) ∈ (P.branch y).vertexSet ∨
          G.dst (J.edge (I.index k.castSucc)) ∈ (P.branch y).vertexSet := by
        rcases hinc with ⟨_,h⟩ | ⟨h,_⟩
        · exact Or.inr (h.symm ▸ hY)
        · exact Or.inl (h.symm ▸ hY)
      have hm := P.quotientModel.contact_maximal y _ hE hC hT
      have hEnds := path_ends_mem (P.branch y) _ hm
      exact (incident_mem_ends hinc hEnds.1 hEnds.2).1
  have hYa := hZ 0
  rw [I.first] at hYa
  exact Set.disjoint_left.mp (P.branch_disjoint x y hxy) haX hYa

#print axioms circle_cut_before_contact
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

private structure CircleCut (S : GraphCycle G) (e : G.Edge) where
  path : GraphPath G
  vertices : path.vertexSet = S.vertexSet
  edges : path.edgeSet = S.edgeSet \ {e}
  seam : G.Incident e path.finish path.start

private theorem circleCut_exists (S : GraphCycle G) (b : Fin S.length) :
    ∃ Z : CircleCut S (S.edge b), Z.path.start = S.vertex
      (cycleNext S.length (by have := S.length_ge_two; omega) b) := by
  let a := cycleNext S.length (by have := S.length_ge_two; omega) b
  have hn := S.length_ge_two
  have ha : a.val = (b.val+1)%S.length := rfl
  have hdist (i : Fin S.length) : cycleForwardDistance S.length a i =
      if i.val < b.val+1 then i.val+S.length-(b.val+1) else i.val-(b.val+1) := by
    unfold cycleForwardDistance
    have hi := i.isLt
    have hb := b.isLt
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha]
      split_ifs with hi'
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show i.val+S.length-(b.val+1) = S.length + (i.val-(b.val+1)) by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    · have he : b.val+1=S.length := by omega
      rw [he,Nat.mod_self] at ha
      rw [he,ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi,if_pos hi]
      omega
  have hd : cycleForwardDistance S.length a b = S.length-1 := by
    rw [hdist,if_pos (by omega)]
    omega
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    have hb := b.isLt
    by_cases hb' : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt hb'] at ha
      omega
    · have he : b.val+1=S.length := by omega
      rw [he,Nat.mod_self] at ha
      omega
  obtain ⟨Q,_,_,hstart,hfinish,hV,hE⟩ := graphCycle_forward_arc S a b hab
  refine ⟨⟨Q,?_,?_,?_⟩,hstart⟩
  · rw [hV]
    ext u
    constructor
    · rintro ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨i,rfl,?_⟩
      rw [hd]
      unfold cycleForwardDistance
      have := Nat.mod_lt (i.val+S.length-a.val) (show 0 < S.length by omega)
      omega
  · rw [hE]
    ext e
    constructor
    · rintro ⟨i,rfl,h⟩
      refine ⟨⟨i,rfl⟩,?_⟩
      intro hi
      have he := S.edge_injective (Set.mem_singleton_iff.mp hi)
      subst i
      omega
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,rfl,?_⟩
      have hi' : i.val ≠ b.val := fun he => hi (Set.mem_singleton_iff.mpr (congrArg S.edge (Fin.ext he)))
      have := i.isLt
      rw [hd,hdist]
      split_ifs <;> omega
  · rw [hstart,hfinish]
    exact S.incidence b


private abbrev CircleBranchIndex (i : Fin r) :=
  {x : P.quotientGraph.Vertex // (P.branch x).vertexSet ⊆ (C.circle i).cycle.vertexSet}

private structure CircleIntervals (i : Fin r) (Q : GraphPath G) where
  lo : CircleBranchIndex P i → Fin (Q.length+1)
  hi : CircleBranchIndex P i → Fin (Q.length+1)
  nonempty : ∀ x, (lo x).val ≤ (hi x).val
  vertices : ∀ x, (P.branch x.val).vertexSet =
    {v | ∃ k : Fin (Q.length+1), Q.vertex k = v ∧ (lo x).val ≤ k.val ∧ k.val ≤ (hi x).val}
  edges : ∀ x, (P.branch x.val).edgeSet =
    {e | ∃ k : Fin Q.length, Q.edge k = e ∧ (lo x).val ≤ k.val ∧ k.val < (hi x).val}
  covers_contact : ∀ k : Fin (Q.length+1), Q.vertex k ∈ S.vertexSet →
    ∃ x, (lo x).val ≤ k.val ∧ k.val ≤ (hi x).val

private theorem circleIntervals_exists (i : Fin r) (e : G.Edge)
    (Z : CircleCut (C.circle i).cycle e) (he : e ∉ S.edgeSet) :
    Nonempty (CircleIntervals P i Z.path) := by
  have hbV (x : CircleBranchIndex P i) : (P.branch x.val).vertexSet ⊆ Z.path.vertexSet :=
    Z.vertices.symm ▸ x.property
  have hbE (x : CircleBranchIndex P i) : (P.branch x.val).edgeSet ⊆ Z.path.edgeSet := by
    rw [Z.edges]
    intro f hf
    have h := P.branch_zero x.val hf
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h.2
    have hji : j = i := by
      by_contra hne
      have h₁ := cycle_ends_mem (C.circle j).cycle f hj
      have h₂ := path_ends_mem (P.branch x.val) f hf
      exact Set.disjoint_left.mp (C.vertices_disjoint j i hne) h₁.1 (x.property h₂.1)
    exact ⟨hji ▸ hj,fun hf' => he ((Set.mem_singleton_iff.mp hf') ▸ h.1)⟩
  choose a b _ _ hV hE using fun x : CircleBranchIndex P i =>
    graphPath_subpath_index_interval (P.branch x.val) Z.path (hbV x) (hbE x)
  let lo (x : CircleBranchIndex P i) : Fin (Z.path.length+1) :=
    ⟨min (a x).val (b x).val,by have := (a x).isLt; omega⟩
  let hi (x : CircleBranchIndex P i) : Fin (Z.path.length+1) :=
    ⟨max (a x).val (b x).val,by have := (a x).isLt; have := (b x).isLt; omega⟩
  refine ⟨⟨lo,hi,?_,?_,?_,?_⟩⟩
  · intro x; exact (min_le_left _ _).trans (le_max_left _ _)
  · intro x
    rw [hV]
    ext v
    constructor <;> rintro ⟨k,h,k₀,k₁⟩ <;> exact ⟨k,h.symm,k₀,k₁⟩
  · intro x
    rw [hE]
    ext v
    constructor <;> rintro ⟨k,h,k₀,k₁⟩ <;> exact ⟨k,h.symm,k₀,k₁⟩
  · intro k hk
    obtain ⟨x,hx⟩ := P.covers_S _ hk
    have hkJ : Z.path.vertex k ∈ (C.circle i).cycle.vertexSet := Z.vertices ▸ ⟨k,rfl⟩
    let y : CircleBranchIndex P i := ⟨x,P.branch_in_circle_of_contact x i hx hkJ⟩
    have hy : Z.path.vertex k ∈ (P.branch y.val).vertexSet := hx
    rw [hV y] at hy
    obtain ⟨l,hl,hl₀,hl₁⟩ := hy
    have heq := Z.path.vertex_injective hl
    subst l
    exact ⟨y,hl₀,hl₁⟩

namespace CircleIntervals
variable {P} {i : Fin r} {Q : GraphPath G} (B : CircleIntervals P i Q)

private theorem vertex_in (x : CircleBranchIndex P i) (k : Fin (Q.length+1))
    (hlo : (B.lo x).val ≤ k.val) (hhi : k.val ≤ (B.hi x).val) :
    Q.vertex k ∈ (P.branch x.val).vertexSet := by
  rw [B.vertices]
  exact ⟨k,rfl,hlo,hhi⟩

private theorem lo_injective : Function.Injective B.lo := by
  intro x y h
  by_contra hn
  have hx := B.vertex_in x (B.lo x) le_rfl (B.nonempty x)
  have hy := B.vertex_in y (B.lo y) le_rfl (B.nonempty y)
  exact Set.disjoint_left.mp (P.branch_disjoint x.val y.val (fun hv => hn (Subtype.ext hv))) hx
    (h.symm ▸ hy)

private theorem hi_lt_of_lo_lt (x y : CircleBranchIndex P i)
    (h : (B.lo x).val < (B.lo y).val) : (B.hi x).val < (B.lo y).val := by
  by_contra! hh
  have hne : x.val ≠ y.val := fun he => (lt_irrefl _ ((Subtype.ext he : x=y) ▸ h))
  exact Set.disjoint_left.mp (P.branch_disjoint x.val y.val hne)
    (B.vertex_in x (B.lo y) h.le hh) (B.vertex_in y (B.lo y) le_rfl (B.nonempty y))

@[implicit_reducible] private noncomputable def branchFintype : Fintype (CircleBranchIndex P i) := by
  letI : Finite P.quotientGraph.Vertex := inferInstanceAs (Finite (Fin P.branchCount))
  exact Fintype.ofFinite _
noncomputable instance : Fintype (CircleBranchIndex P i) := branchFintype

private noncomputable def starts : Finset (Fin (Q.length+1)) :=
  Finset.univ.map ⟨B.lo,B.lo_injective⟩

private theorem starts_card : B.starts.card = Fintype.card (CircleBranchIndex P i) := by
  classical
  simp [starts]

private noncomputable def startIso : Fin (Fintype.card (CircleBranchIndex P i)) ≃o B.starts :=
  Finset.orderIsoOfFin B.starts B.starts_card

private noncomputable def branchIso : CircleBranchIndex P i ≃ B.starts :=
  Equiv.ofBijective (fun x => ⟨B.lo x,Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => B.lo_injective (congrArg Subtype.val h),by
      rintro ⟨k,hk⟩
      obtain ⟨x,_,he⟩ := Finset.mem_map.mp hk
      exact ⟨x,Subtype.ext he⟩⟩

private noncomputable def order : Fin (Fintype.card (CircleBranchIndex P i)) ≃ CircleBranchIndex P i :=
  B.startIso.toEquiv.trans B.branchIso.symm

private theorem strictly_increasing {a b : Fin (Fintype.card (CircleBranchIndex P i))} (h : a < b) :
    (B.lo (B.order a)).val < (B.lo (B.order b)).val := by
  have hEq (j : Fin (Fintype.card (CircleBranchIndex P i))) :
      B.lo (B.order j) = (B.startIso j).val :=
    congrArg Subtype.val (B.branchIso.apply_symm_apply (B.startIso j))
  rw [hEq,hEq]
  exact B.startIso.strictMono h

private theorem strictly_separated {a b : Fin (Fintype.card (CircleBranchIndex P i))} (h : a < b) :
    (B.hi (B.order a)).val < (B.lo (B.order b)).val :=
  B.hi_lt_of_lo_lt _ _ (B.strictly_increasing h)

private theorem first_starts_zero (h : 0 < Fintype.card (CircleBranchIndex P i))
    (hS : Q.start ∈ S.vertexSet) :
    (B.lo (B.order ⟨0,h⟩)).val = 0 := by
  obtain ⟨x,hx,_⟩ := B.covers_contact 0 hS
  let j := B.order.symm x
  have he : B.order j = x := B.order.apply_symm_apply x
  by_cases hj : j.val = 0
  · have hh : (⟨0,h⟩ : Fin (Fintype.card (CircleBranchIndex P i))) = j := Fin.ext hj.symm
    rw [hh,he]
    exact Nat.eq_zero_of_le_zero hx
  · have hh : (⟨0,h⟩ : Fin (Fintype.card (CircleBranchIndex P i))) < j := by
      change 0 < j.val
      omega
    have hs := B.strictly_increasing hh
    rw [he] at hs
    change (B.lo x).val ≤ 0 at hx
    omega

#print axioms circleIntervals_exists
#print axioms strictly_separated
#print axioms first_starts_zero
end CircleIntervals
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S} {i : Fin r} {cut : G.Edge}
variable (Z : CircleCut (C.circle i).cycle cut)

private def vext (k : ℕ) : G.Vertex :=
  if h : k ≤ Z.path.length then Z.path.vertex ⟨k,by omega⟩ else Z.path.start
private def eext (k : ℕ) : G.Edge :=
  if h : k < Z.path.length then Z.path.edge ⟨k,h⟩ else cut

private theorem ext_inc (k : ℕ) (h : k ≤ Z.path.length) :
    G.Incident (eext Z k) (vext Z k) (vext Z (k+1)) := by
  by_cases hk : k < Z.path.length
  · unfold eext vext
    rw [dif_pos hk,dif_pos h,dif_pos (by omega : k+1 ≤ Z.path.length)]
    exact Z.path.incidence ⟨k,hk⟩
  · have hEq : k = Z.path.length := by omega
    subst k
    unfold eext vext
    rw [dif_neg (Nat.lt_irrefl _),dif_pos le_rfl,dif_neg (by omega : ¬ Z.path.length+1 ≤ Z.path.length)]
    exact Z.seam

private theorem ext_edge_inj (k l : ℕ) (hk : k ≤ Z.path.length) (hl : l ≤ Z.path.length)
    (he : eext Z k = eext Z l) : k = l := by
  have path_inj : Function.Injective Z.path.edge := by
    intro a b h
    have ha := Z.path.incidence a
    have hb := Z.path.incidence b
    rw [← h] at hb
    rcases ha with ⟨ha,h'a⟩ | ⟨ha,h'a⟩ <;> rcases hb with ⟨hb,h'b⟩ | ⟨hb,h'b⟩ <;>
      apply Fin.ext <;>
      have h₁ := congrArg (fun j : Fin (Z.path.length+1) => j.val)
        (Z.path.vertex_injective (ha.symm.trans hb)) <;>
      have h₂ := congrArg (fun j : Fin (Z.path.length+1) => j.val)
        (Z.path.vertex_injective (h'a.symm.trans h'b)) <;>
      simp only [Fin.val_succ,Fin.val_castSucc] at h₁ h₂ <;> omega
  unfold eext at he
  by_cases h₁ : k < Z.path.length <;> by_cases h₂ : l < Z.path.length
  · rw [dif_pos h₁,dif_pos h₂] at he
    exact congrArg (fun j : Fin Z.path.length => j.val) (path_inj he)
  · rw [dif_pos h₁,dif_neg h₂] at he
    have hh : cut ∈ Z.path.edgeSet := ⟨_,he⟩
    rw [Z.edges] at hh
    exact (hh.2 rfl).elim
  · rw [dif_neg h₁,dif_pos h₂] at he
    have hh : cut ∈ Z.path.edgeSet := ⟨_,he.symm⟩
    rw [Z.edges] at hh
    exact (hh.2 rfl).elim
  · omega

private theorem ext_vertex_inj (k l : ℕ)
    (hk : k ≤ Z.path.length+1) (hl : l ≤ Z.path.length+1)
    (hc : Z.path.length < k ∨ Z.path.length < l → 0 < k ∧ 0 < l)
    (he : vext Z k = vext Z l) : k = l := by
  unfold vext at he
  by_cases h₁ : k ≤ Z.path.length <;> by_cases h₂ : l ≤ Z.path.length
  · rw [dif_pos h₁,dif_pos h₂] at he
    exact congrArg (fun j : Fin (Z.path.length+1) => j.val) (Z.path.vertex_injective he)
  · rw [dif_pos h₁,dif_neg h₂] at he
    have hh := congrArg (fun j : Fin (Z.path.length+1) => j.val) (Z.path.vertex_injective he)
    exact (Nat.ne_of_gt (hc (Or.inr (by omega))).1 hh).elim
  · rw [dif_neg h₁,dif_pos h₂] at he
    have hh := congrArg (fun j : Fin (Z.path.length+1) => j.val) (Z.path.vertex_injective he)
    exact (Nat.ne_of_gt (hc (Or.inl (by omega))).2 hh.symm).elim
  · omega

private def gapSlice (a b : ℕ) (hab : a < b) (hb : b ≤ Z.path.length+1)
    (hw : Z.path.length < b → 0 < a) : GraphPath G where
  length := b-a
  vertex k := vext Z (a+k.val)
  edge k := eext Z (a+k.val)
  vertex_injective := by
    intro k l he
    have hk := k.isLt
    have hl := l.isLt
    have hh := ext_vertex_inj Z (a+k.val) (a+l.val) (by omega) (by omega) (by
      intro hi
      have ha := hw (by omega)
      omega) he
    exact Fin.ext (by omega)
  incidence := by
    intro k
    have hk := k.isLt
    change G.Incident (eext Z (a+k.val)) (vext Z (a+k.val)) (vext Z (a+(k.val+1)))
    rw [← Nat.add_assoc]
    exact ext_inc Z _ (by omega)

private theorem gapSlice_edges (a b : ℕ) (hab : a < b) (hb : b ≤ Z.path.length+1)
    (hw : Z.path.length < b → 0 < a) :
    (gapSlice Z a b hab hb hw).edgeSet = {e | ∃ k, a ≤ k ∧ k < b ∧ eext Z k = e} := by
  ext e
  constructor
  · rintro ⟨k,rfl⟩
    have hk := k.isLt
    change k.val < b-a at hk
    exact ⟨a+k.val,by omega,by omega,rfl⟩
  · rintro ⟨k,hk₀,hk₁,rfl⟩
    refine ⟨⟨k-a,by change k-a<b-a; omega⟩,?_⟩
    change eext Z (a+(k-a)) = eext Z k
    rw [Nat.add_sub_of_le hk₀]

private theorem gapSlice_start (a b : ℕ) (hab : a < b) (hb : b ≤ Z.path.length+1)
    (hw : Z.path.length < b → 0 < a) : (gapSlice Z a b hab hb hw).start = vext Z a := by
  change vext Z (a+0) = vext Z a
  rw [Nat.add_zero]

private theorem gapSlice_finish (a b : ℕ) (hab : a < b) (hb : b ≤ Z.path.length+1)
    (hw : Z.path.length < b → 0 < a) : (gapSlice Z a b hab hb hw).finish = vext Z b := by
  change vext Z (a+(b-a)) = vext Z b
  rw [Nat.add_sub_of_le hab.le]

namespace CircleIntervals
variable {Z} (B : CircleIntervals P i Z.path)

local notation "N" => Fintype.card (CircleBranchIndex P i)
private noncomputable def lower (k : Fin N) : ℕ := (B.hi (B.order k)).val
private noncomputable def upper (k : Fin N) : ℕ :=
  if h : k.val+1 < N then (B.lo (B.order ⟨k.val+1,h⟩)).val else Z.path.length+1

private theorem upper_bound (k : Fin N) : B.upper k ≤ Z.path.length+1 := by
  unfold upper
  split
  · have := (B.lo (B.order ⟨k.val+1,by assumption⟩)).isLt
    omega
  · exact le_rfl

private theorem lower_lt_upper (k : Fin N) : B.lower k < B.upper k := by
  unfold lower upper
  split
  · exact B.strictly_separated (show k < (⟨k.val+1,by assumption⟩ : Fin N) from Nat.lt_succ_self _)
  · exact (B.hi (B.order k)).isLt

private theorem lower_pos_if_last (hN : 2 ≤ N) (k : Fin N)
    (hk : Z.path.length < B.upper k) : 0 < B.lower k := by
  unfold upper at hk
  split at hk
  · have := (B.lo (B.order ⟨k.val+1,by assumption⟩)).isLt
    omega
  · rename_i h
    have hkN := k.isLt
    let j : Fin N := ⟨0,by omega⟩
    have hjk : j < k := by change 0 < k.val; omega
    exact Nat.zero_lt_of_lt (lt_of_lt_of_le (B.strictly_separated hjk) (B.nonempty (B.order k)))

private noncomputable def circleGap (hN : 2 ≤ N) (k : Fin N) : GraphPath G :=
  gapSlice Z (B.lower k) (B.upper k) (B.lower_lt_upper k) (B.upper_bound k) (B.lower_pos_if_last hN k)

private theorem arc_neighbors (hN : 2 ≤ N) (hStart : Z.path.start ∈ S.vertexSet) (k : Fin N) :
    (B.circleGap hN k).start ∈ (P.branch (B.order k).val).vertexSet ∧
    (B.circleGap hN k).finish ∈ (P.branch (B.order (cycleNext N (by omega) k)).val).vertexSet := by
  unfold circleGap
  rw [gapSlice_start,gapSlice_finish]
  constructor
  · unfold lower vext
    rw [dif_pos (by have := (B.hi (B.order k)).isLt; omega)]
    exact B.vertex_in _ _ (B.nonempty _) le_rfl
  · unfold upper
    split
    · rename_i h
      have he : cycleNext N (by omega) k = ⟨k.val+1,h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
      rw [he]
      unfold vext
      rw [dif_pos (by have := (B.lo (B.order ⟨k.val+1,h⟩)).isLt; omega)]
      exact B.vertex_in _ _ le_rfl (B.nonempty _)
    · rename_i h
      let j : Fin N := ⟨0,by omega⟩
      have hk := k.isLt
      have he : cycleNext N (by omega) k = j := by
        apply Fin.ext
        change (k.val+1)%N = 0
        rw [show k.val+1=N by omega,Nat.mod_self]
      rw [he]
      unfold vext
      rw [dif_neg (by omega : ¬ Z.path.length+1 ≤ Z.path.length)]
      have h0 := B.first_starts_zero (by omega) hStart
      exact B.vertex_in _ 0 h0.le (Nat.zero_le _)

private theorem gap_avoids_inside (k : Fin N) (t : ℕ) (hlo : B.lower k < t) (hhi : t < B.upper k) :
    vext Z t ∉ S.vertexSet := by
  have ht : t ≤ Z.path.length := by have := B.upper_bound k; omega
  unfold vext
  rw [dif_pos ht]
  intro hs
  obtain ⟨x,hx₀,hx₁⟩ := B.covers_contact ⟨t,by omega⟩ hs
  let j := B.order.symm x
  have hJ : B.order j = x := B.order.apply_symm_apply x
  change (B.lo x).val ≤ t at hx₀
  change t ≤ (B.hi x).val at hx₁
  unfold lower at hlo
  rcases lt_trichotomy j k with h | h | h
  · have hsep := B.strictly_separated h
    have hspan := B.nonempty (B.order k)
    rw [hJ] at hsep
    omega
  · have hEq : B.order k = x := (congrArg B.order h).symm.trans hJ
    rw [hEq] at hlo
    omega
  · have hj := j.isLt
    have hk : k.val+1<N := by change k.val<j.val at h; omega
    let l : Fin N := ⟨k.val+1,hk⟩
    have hupper : B.upper k = (B.lo (B.order l)).val := dif_pos hk
    rw [hupper] at hhi
    have hl : l ≤ j := by change k.val+1 ≤ j.val; exact h
    rcases lt_or_eq_of_le hl with hh | hh
    · have hsep := B.strictly_increasing hh
      rw [hJ] at hsep
      omega
    · have hEq : B.order l = x := (congrArg B.order hh).trans hJ
      rw [hEq] at hhi
      omega

private theorem gap_edge_subset (he : cut ∈ (C.circle i).cycle.edgeSet)
    (hN : 2 ≤ N) (k : Fin N) :
    (B.circleGap hN k).edgeSet ⊆ (C.circle i).cycle.edgeSet := by
  unfold circleGap
  rw [gapSlice_edges]
  rintro e ⟨j,_,_,rfl⟩
  unfold eext
  split
  · have hp : Z.path.edge ⟨j,by assumption⟩ ∈ Z.path.edgeSet := ⟨_,rfl⟩
    rw [Z.edges] at hp
    exact hp.1
  · exact he

private theorem gap_disjoint_from_S (he : cut ∈ (C.circle i).cycle.edgeSet)
    (hN : 2 ≤ N) (hStart : Z.path.start ∈ S.vertexSet) (k : Fin N) :
    Disjoint (B.circleGap hN k).edgeSet S.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e hgap hS
  have hJ := B.gap_edge_subset he hN k hgap
  have hh := hgap
  unfold circleGap at hh
  rw [gapSlice_edges] at hh
  obtain ⟨t,ht₀,ht₁,rfl⟩ := hh
  have ht : t ≤ Z.path.length := by have := B.upper_bound k; omega
  have hi := ext_inc Z t ht
  have heS := cycle_ends_mem S _ hS
  have hv := incident_mem_ends hi heS.1 heS.2
  have hL : t = B.lower k := by
    by_contra hh
    exact B.gap_avoids_inside k t (by omega) ht₁ hv.1
  have hU : t+1 = B.upper k := by
    by_contra hh
    exact B.gap_avoids_inside k (t+1) (by omega) (by omega) hv.2
  let j := cycleNext N (by omega) k
  have hnbr := B.arc_neighbors hN hStart k
  unfold circleGap at hnbr
  rw [gapSlice_start,gapSlice_finish] at hnbr
  have hL' : vext Z t ∈ (P.branch (B.order k).val).vertexSet := hL.symm ▸ hnbr.1
  have hR' : vext Z (t+1) ∈ (P.branch (B.order j).val).vertexSet := hU.symm ▸ hnbr.2
  have hC : eext Z t ∈ circleEdges C := Set.mem_iUnion.mpr ⟨i,hJ⟩
  have htch : G.src (eext Z t) ∈ (P.branch (B.order k).val).vertexSet ∨
      G.dst (eext Z t) ∈ (P.branch (B.order k).val).vertexSet := by
    rcases hi with ⟨h₁,_⟩ | ⟨_,h₂⟩
    · exact Or.inl (h₁.symm ▸ hL')
    · exact Or.inr (h₂.symm ▸ hL')
  have hEdge := P.quotientModel.contact_maximal (B.order k).val _ hS hC htch
  have hV := path_ends_mem (P.branch (B.order k).val) _ hEdge
  have hR'' := (incident_mem_ends hi hV.1 hV.2).2
  have hne : (B.order k).val ≠ (B.order j).val := by
    intro heq
    have heq' := B.order.injective (Subtype.ext heq)
    have hv := congrArg Fin.val heq'
    change k.val = (k.val+1)%N at hv
    have hk := k.isLt
    by_cases h : k.val+1<N
    · rw [Nat.mod_eq_of_lt h] at hv
      omega
    · rw [show k.val+1=N by omega,Nat.mod_self] at hv
      omega
  exact Set.disjoint_left.mp (P.branch_disjoint _ _ hne) hR'' hR'

#print axioms gap_disjoint_from_S
private theorem gaps_edge_disjoint (hN : 2 ≤ N) (k l : Fin N) (hne : k ≠ l) :
    Disjoint (B.circleGap hN k).edgeSet (B.circleGap hN l).edgeSet := by
  have sep (k l : Fin N) (hkl : k < l) : B.upper k ≤ B.lower l := by
    have hl := l.isLt
    have hk : k.val+1 < N := by change k.val<l.val at hkl; omega
    let v : Fin N := ⟨k.val+1,hk⟩
    have hv : v ≤ l := by change k.val+1 ≤ l.val; exact hkl
    unfold upper lower
    rw [dif_pos hk]
    rcases lt_or_eq_of_le hv with h | h
    · exact ((B.nonempty (B.order v)).trans (B.strictly_separated h).le).trans (B.nonempty (B.order l))
    · subst l
      exact B.nonempty _
  apply Set.disjoint_left.mpr
  intro e he₀ he₁
  unfold circleGap at he₀ he₁
  rw [gapSlice_edges] at he₀ he₁
  obtain ⟨u,hu₀,hu₁,hue⟩ := he₀
  obtain ⟨v,hv₀,hv₁,hve⟩ := he₁
  have hu := B.upper_bound k
  have hv := B.upper_bound l
  have huv := ext_edge_inj Z u v (by omega) (by omega) (hue.trans hve.symm)
  subst v
  rcases lt_or_gt_of_ne hne with h | h
  · have := sep k l h
    omega
  · have := sep l k h
    omega

private theorem gap_cover_edge (hN : 2 ≤ N) (hStart : Z.path.start ∈ S.vertexSet)
    (e : G.Edge) (hJ : e ∈ (C.circle i).cycle.edgeSet) (hS : e ∉ S.edgeSet) :
    ∃ k : Fin N, e ∈ (B.circleGap hN k).edgeSet := by
  classical
  have he : ∃ t ≤ Z.path.length, eext Z t = e := by
    by_cases h : e = cut
    · exact ⟨_,le_rfl,by simp [eext,h]⟩
    · have hp : e ∈ Z.path.edgeSet := Z.edges.symm ▸ (⟨hJ,h⟩ :
        e ∈ (C.circle i).cycle.edgeSet \ {cut})
      obtain ⟨j,hj⟩ := hp
      exact ⟨j.val,j.isLt.le,by unfold eext; rw [dif_pos j.isLt]; exact hj⟩
  obtain ⟨t,ht,hte⟩ := he
  let admits (n : ℕ) : Prop := ∃ h : n < N, (B.lo (B.order ⟨n,h⟩)).val ≤ t
  have h0 : admits 0 := ⟨by omega,by rw [B.first_starts_zero (by omega) hStart]; omega⟩
  let n := Nat.findGreatest admits (N-1)
  have hn : n ≤ N-1 := Nat.findGreatest_le _
  let k : Fin N := ⟨n,by omega⟩
  have ha : (B.lo (B.order k)).val ≤ t := (Nat.findGreatest_spec (Nat.zero_le _) h0).choose_spec
  have hLo : B.lower k ≤ t := by
    by_contra! h
    have hhi := (B.hi (B.order k)).isLt
    change t < (B.hi (B.order k)).val at h
    have ht' : t < Z.path.length := by omega
    have hE : Z.path.edge ⟨t,ht'⟩ ∈ (P.branch (B.order k).val).edgeSet := by
      rw [B.edges]
      exact ⟨⟨t,ht'⟩,rfl,ha,h⟩
    unfold eext at hte
    rw [dif_pos ht'] at hte
    exact hS (hte ▸ (P.branch_zero _ hE).1)
  have hHi : t < B.upper k := by
    unfold upper
    split
    · rename_i hk
      by_contra! h
      have hk' : k.val+1 ≤ N-1 := by omega
      have hAd : admits (k.val+1) := ⟨hk,h⟩
      have hn' : k.val+1 ≤ n := Nat.le_findGreatest hk' hAd
      change n+1 ≤ n at hn'
      omega
    · omega
  refine ⟨k,?_⟩
  unfold circleGap
  rw [gapSlice_edges]
  exact ⟨t,hLo,hHi,hte⟩

private noncomputable def toGapOrder (hN : 2 ≤ N) (hStart : Z.path.start ∈ S.vertexSet)
    (hc : cut ∈ (C.circle i).cycle.edgeSet) : CircleGapOrder P i where
  length := N
  long := hN
  vertex := B.order
  arc := B.circleGap hN
  positive := fun k => Nat.sub_pos_of_lt (B.lower_lt_upper k)
  edge_subset := B.gap_edge_subset hc hN
  avoids_S := B.gap_disjoint_from_S hc hN hStart
  interior_off_S := by
    intro k j hj
    exact B.gap_avoids_inside k _ (by have h₀ := hj.1; omega) (by
      have h₁ := hj.2
      change j.val < B.upper k-B.lower k at h₁
      omega)
  neighbors := B.arc_neighbors hN hStart
  edges_disjoint := B.gaps_edge_disjoint hN
  edges_cover := B.gap_cover_edge hN hStart

#print axioms toGapOrder
end CircleIntervals
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

/-- Actual quotient order of an original specified circle, constructed from
its computed physical branches and routes. The edge entering a marked
contact cuts the circle, then the untouched path intervals sort the branches;
each gap is an actual original graph path, including the final wrapped gap. -/
theorem circle_order_of_two_branches (i : Fin r)
    (h : ∃ x y : P.quotientGraph.Vertex, x ≠ y ∧
      (P.branch x).vertexSet ⊆ (C.circle i).cycle.vertexSet ∧
      (P.branch y).vertexSet ⊆ (C.circle i).cycle.vertexSet) :
    Nonempty (CircleOrderCertificate P i) := by
  classical
  obtain ⟨b,hb,hstart⟩ := circle_cut_before_contact P i h
  obtain ⟨Z,hZ⟩ := circleCut_exists (C.circle i).cycle b
  obtain ⟨B⟩ := circleIntervals_exists P i ((C.circle i).cycle.edge b) Z hb
  obtain ⟨x,y,hxy,hx,hy⟩ := h
  have hN : 2 ≤ Fintype.card (CircleBranchIndex P i) :=
    Fintype.one_lt_card_iff.mpr ⟨⟨x,hx⟩,⟨y,hy⟩,fun h => hxy (congrArg Subtype.val h)⟩
  exact ⟨(B.toGapOrder hN (hZ.symm ▸ hstart) ⟨b,rfl⟩).toCircleOrderCertificate⟩

/-- Every specified original circle has its exact graph-cycle image under
the unchanged assumptions of the zero-cost reduction. -/
theorem circle_orders_of_reduction_inputs (T : Set G.Vertex) (v : G.Vertex)
    (hT : T.Nonempty) (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet) (i : Fin r) :
    Nonempty (CircleOrderCertificate P i) :=
  circle_order_of_two_branches P i
    (P.two_circle_branches_of_reduction_inputs hT hTout hr hvinside hS hvS i)

#print axioms circle_order_of_two_branches
#print axioms circle_orders_of_reduction_inputs
end Q23.Repair.Normalization
