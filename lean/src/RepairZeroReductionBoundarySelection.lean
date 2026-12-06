import RepairZeroReductionDrawnTransport

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

/-- Actual geometric contact with the original ambient boundary, not an
assumption that all of the branch is contained in that boundary. -/
def branchTouchesAmbientBoundary (x : P.quotientGraph.Vertex) : Prop :=
  ∃ p, p ∈ D.disk.boundary ∧ p ∈ D.drawing.pathImage (P.branch x)

private theorem path_edge_ends (Q : GraphPath G) (e : G.Edge) (he : e ∈ Q.edgeSet) :
    G.src e ∈ Q.vertexSet ∧ G.dst e ∈ Q.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases Q.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨i.castSucc,h₁.symm⟩,⟨i.succ,h₂.symm⟩⟩
  · exact ⟨⟨i.succ,h₁.symm⟩,⟨i.castSucc,h₂.symm⟩⟩

private theorem branch_traces_disjoint (x y : P.quotientGraph.Vertex) (h : x ≠ y) :
    Disjoint (D.drawing.pathImage (P.branch x)) (D.drawing.pathImage (P.branch y)) := by
  have he : Disjoint (P.branch x).edgeSet (P.branch y).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e hx hy
    exact Set.disjoint_left.mp (P.branch_disjoint x y h)
      (path_edge_ends _ _ hx).1 (path_edge_ends _ _ hy).1
  have hI : D.drawing.pathImage (P.branch x) ∩ D.drawing.pathImage (P.branch y) =
      D.drawing.vertexPoint '' ((P.branch x).vertexSet ∩ (P.branch y).vertexSet) :=
    drawing_graphImage_inter_of_edge_disjoint D.drawing _ _ _ _ he (path_edge_ends _) (path_edge_ends _)
  rw [Set.disjoint_iff_inter_eq_empty,hI,Set.disjoint_iff_inter_eq_empty.mp
    (P.branch_disjoint x y h),Set.image_empty]

private noncomputable def boundaryChoice
    (x : {x : P.quotientGraph.Vertex // branchTouchesAmbientBoundary P x}) : Plane :=
  x.property.choose

/-- A finite set of actual original boundary points, one for each branch
touching the ambient boundary and no others. -/
noncomputable def boundaryMarks : Set Plane := Set.range (boundaryChoice P)

theorem boundaryMarks_finite : (boundaryMarks P).Finite := by
  letI : Finite P.quotientGraph.Vertex := inferInstanceAs (Finite (Fin P.branchCount))
  exact Set.finite_range _

theorem boundaryMarks_subset : boundaryMarks P ⊆ D.disk.boundary := by
  rintro p ⟨x,rfl⟩
  exact x.property.choose_spec.1

theorem boundaryMarks_exactly_one (x : P.quotientGraph.Vertex)
    (hx : branchTouchesAmbientBoundary P x) :
    ∃! p, p ∈ boundaryMarks P ∧ p ∈ D.drawing.pathImage (P.branch x) := by
  let y : {x : P.quotientGraph.Vertex // branchTouchesAmbientBoundary P x} := ⟨x,hx⟩
  refine ⟨boundaryChoice P y,⟨⟨y,rfl⟩,hx.choose_spec.2⟩,?_⟩
  rintro p ⟨⟨z,rfl⟩,hp⟩
  have he : z.val = x := by
    by_contra hn
    exact Set.disjoint_left.mp (branch_traces_disjoint P z.val x hn) z.property.choose_spec.2 hp
  exact congrArg (boundaryChoice P) (Subtype.ext he)

/-- All external original vertices of the selected original S, including
every original terminal and every outside endpoint that can survive in
an undrawn quotient route. This set depends on the graph drawing, not on
the choice of any collar radius or any collapse. -/
def outsideVertexMarks : Set Plane :=
  D.drawing.vertexPoint '' {u ∈ S.vertexSet | D.drawing.vertexPoint u ∉ D.disk.closedDisk}

theorem outsideVertexMarks_finite : (outsideVertexMarks (D := D) (S := S)).Finite := by
  letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
  exact (Set.toFinite _).image _

/-- Finite preservation set, keeping the original inner vertex separate
from the collection of forbidden external marks. -/
def protectedPointMarks (v : G.Vertex) : Set Plane :=
  outsideVertexMarks (D := D) (S := S) ∪ {D.drawing.vertexPoint v}

theorem protectedPointMarks_finite (v : G.Vertex) :
    (protectedPointMarks (D := D) (S := S) v).Finite :=
  outsideVertexMarks_finite.union (Set.finite_singleton _)

private theorem vertex_uses_edge (Q : GraphPath G) (hQ : 0 < Q.length)
    {u : G.Vertex} (hu : u ∈ Q.vertexSet) : ∃ e ∈ Q.edgeSet, G.IncidentAt e u := by
  obtain ⟨j,rfl⟩ := hu
  cases j using Fin.cases with
  | zero =>
    let k : Fin Q.length := ⟨0,hQ⟩
    have he : k.castSucc = 0 := Fin.ext rfl
    have h := Q.incidence k
    rw [he] at h
    exact ⟨Q.edge k,⟨k,rfl⟩,h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
  | succ k =>
    exact ⟨Q.edge k,⟨k,rfl⟩,(Q.incidence k).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩

theorem branch_trace_subset_old_disk_of_positive (x : P.quotientGraph.Vertex)
    (h : 0 < (P.branch x).length) :
    D.drawing.pathImage (P.branch x) ⊆ D.disk.closedDisk := by
  have hlocal (e : G.Edge) (he : e ∈ (P.branch x).edgeSet) : e ∈ D.drawing.localEdges := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (P.branch_zero x he).2
    exact (C.circle i).edges_local hi
  rintro p (⟨u,hu,rfl⟩ | hE)
  · obtain ⟨e,he,hI⟩ := vertex_uses_edge (P.branch x) h hu
    have hl := hlocal e he
    apply D.edges_in_disk e hl
    apply Set.mem_iUnion.mpr
    refine ⟨hl,?_⟩
    rcases hI with hI | hI
    · exact ⟨intervalZero,(D.drawing.arc_start e hl).trans (congrArg D.drawing.vertexPoint hI)⟩
    · exact ⟨intervalOne,(D.drawing.arc_end e hl).trans (congrArg D.drawing.vertexPoint hI)⟩
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hE
    obtain ⟨hE,hp⟩ := Set.mem_iUnion.mp he
    exact D.edges_in_disk e (hlocal e hE) hp

private theorem branch_trace_zero (x : P.quotientGraph.Vertex)
    (h : (P.branch x).length = 0) :
    D.drawing.pathImage (P.branch x) = {D.drawing.vertexPoint (P.branch x).start} := by
  ext p
  constructor
  · rintro (⟨u,⟨k,rfl⟩,rfl⟩ | he)
    · have h₁ := k.isLt
      have h₀ : k = 0 := Fin.ext (by omega)
      exact Set.mem_singleton_iff.mpr (congrArg (D.drawing.vertexPoint ∘ (P.branch x).vertex) h₀)
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp he
      obtain ⟨⟨k,_⟩,_⟩ := Set.mem_iUnion.mp he
      have hk := k.isLt
      omega
  · rintro rfl
    exact Or.inl ⟨_,⟨0,rfl⟩,rfl⟩

/-- If a branch has singleton vertex set, simplicity of its actual path
forces singleton geometric trace as well. -/
theorem branch_trace_of_vertex_singleton (x : P.quotientGraph.Vertex) (u : G.Vertex)
    (hu : (P.branch x).vertexSet = {u}) :
    D.drawing.pathImage (P.branch x) = {D.drawing.vertexPoint u} := by
  have hz : (P.branch x).length = 0 := by
    by_contra hn
    let j : Fin ((P.branch x).length+1) := ⟨1,by omega⟩
    have h₀ : (P.branch x).vertex 0 = u := Set.mem_singleton_iff.mp
      (hu ▸ (show (P.branch x).vertex 0 ∈ (P.branch x).vertexSet from ⟨0,rfl⟩))
    have h₁ : (P.branch x).vertex j = u := Set.mem_singleton_iff.mp
      (hu ▸ (show (P.branch x).vertex j ∈ (P.branch x).vertexSet from ⟨j,rfl⟩))
    have hi := congrArg Fin.val ((P.branch x).vertex_injective (h₀.trans h₁.symm))
    change (0 : ℕ) = 1 at hi
    omega
  have hs : (P.branch x).start = u := Set.mem_singleton_iff.mp
    (hu ▸ (show (P.branch x).start ∈ (P.branch x).vertexSet from ⟨0,rfl⟩))
  rw [branch_trace_zero P x hz,hs]

#print axioms boundaryMarks_exactly_one
#print axioms protectedPointMarks_finite
#print axioms branch_trace_of_vertex_singleton
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

namespace BranchFiberCollapse
variable (F : BranchFiberCollapse P)

/-- Every set containing the original ambient closed disk is saturated.
Any nontrivial fiber is contained in a positive branch trace, which is
wholly drawn in that disk. Thus saturation of the enlarged closed disk
requires no extra hypothesis if it contains the original one. -/
theorem saturated_of_contains_old {U : Set Plane} (hU : D.disk.closedDisk ⊆ U) :
    F.map ⁻¹' (F.map '' U) = U := by
  ext p
  constructor
  · rintro ⟨q,hq,he⟩
    rcases (F.fiber _ _).mp he with h | ⟨x,hxq,hxp⟩
    · exact h ▸ hq
    · by_cases h₀ : (P.branch x).length = 0
      · rw [branch_trace_zero P x h₀] at hxq hxp
        have hEq := (Set.mem_singleton_iff.mp hxq).trans (Set.mem_singleton_iff.mp hxp).symm
        exact hEq ▸ hq
      · exact hU (branch_trace_subset_old_disk_of_positive P x (by omega) hxp)
  · intro h
    exact ⟨p,h,rfl⟩

/-- An expanded boundary meeting the original closed disk exactly at the
chosen marks contains at most one point of each collapse fiber. -/
theorem injOn_expanded_boundary (B : JordanDisk)
    (hMeet : B.boundary ∩ D.disk.closedDisk = boundaryMarks P) :
    Set.InjOn F.map B.boundary := by
  intro p hp q hq he
  rcases (F.fiber _ _).mp he with h | ⟨x,hxp,hxq⟩
  · exact h
  · by_cases h₀ : (P.branch x).length = 0
    · rw [branch_trace_zero P x h₀] at hxp hxq
      exact (Set.mem_singleton_iff.mp hxp).trans (Set.mem_singleton_iff.mp hxq).symm
    · have hsub := branch_trace_subset_old_disk_of_positive P x (by omega)
      have hpM : p ∈ boundaryMarks P := hMeet ▸ (⟨hp,hsub hxp⟩ :
        p ∈ B.boundary ∩ D.disk.closedDisk)
      have hqM : q ∈ boundaryMarks P := hMeet ▸ (⟨hq,hsub hxq⟩ :
        q ∈ B.boundary ∩ D.disk.closedDisk)
      have hx : branchTouchesAmbientBoundary P x := ⟨p,boundaryMarks_subset P hpM,hxp⟩
      obtain ⟨w,_,hu⟩ := boundaryMarks_exactly_one P x hx
      exact (hu p ⟨hpM,hxp⟩).trans (hu q ⟨hqM,hxq⟩).symm

/-- The actual route endpoints of an undrawn quotient edge are original
S vertices outside the original ambient interior. The route is an
original length-one S-edge, though its quotient vertices may be branches. -/
theorem undrawn_route_ends_not_open (f : P.quotientGraph.Edge)
    (hf : f ∉ collapsedLocalEdges P) :
    D.drawing.vertexPoint (P.route f).start ∉ D.disk.openDisk ∧
      D.drawing.vertexPoint (P.route f).finish ∉ D.disk.openDisk := by
  classical
  have hex : ∃ e ∈ (P.route f).edgeSet, e ∉ D.drawing.localEdges := by
    by_contra! h
    exact hf h
  obtain ⟨e,he,hn⟩ := hex
  have heS : e ∈ S.edgeSet := by
    rcases P.route_allowed f he with h | h
    · exact h
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact (hn ((C.circle i).edges_local hi)).elim
  obtain ⟨hlen,heq⟩ := P.route_singleton_of_S_edge f e heS he
  let j : Fin (P.route f).length := ⟨0,by omega⟩
  have hj : (P.route f).edge j = e :=
    Set.mem_singleton_iff.mp (heq ▸ (⟨j,rfl⟩ : (P.route f).edge j ∈ (P.route f).edgeSet))
  have h₀ : j.castSucc = 0 := Fin.ext rfl
  have h₁ : j.succ = Fin.last (P.route f).length := Fin.ext hlen.symm
  have hi := (P.route f).incidence j
  rw [hj,h₀,h₁] at hi
  have hin : G.IncidentAt e (P.route f).start ∧ G.IncidentAt e (P.route f).finish := by
    rcases hi with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨Or.inl a,Or.inr b⟩
    · exact ⟨Or.inr b,Or.inl a⟩
  exact ⟨fun h => hn (D.interior_complete _ h _ hin.1),fun h => hn (D.interior_complete _ h _ hin.2)⟩

/-- Placement of an original contact or external endpoint after the
collapse. Its branch lands on the chosen boundary tip, or it is genuinely
external to the whole image of the enlarged disk. -/
theorem endpoint_placement_of_not_old_interior (B : JordanDisk)
    (hMeet : B.boundary ∩ D.disk.closedDisk = boundaryMarks P)
    (hSat : F.map ⁻¹' (F.map '' B.closedDisk) = B.closedDisk)
    (hAvoid : Disjoint (outsideVertexMarks (D := D) (S := S)) B.closedDisk)
    (x : P.quotientGraph.Vertex) (u : G.Vertex) (hu : u ∈ (P.branch x).vertexSet)
    (hOld : D.drawing.vertexPoint u ∉ D.disk.openDisk) :
    F.vertexPosition x ∈ F.map '' B.boundary ∨
      F.vertexPosition x ∉ F.map '' B.closedDisk := by
  have hV : F.vertexPosition x = F.map (D.drawing.vertexPoint u) :=
    (F.map_of_branch_mem x ((D.drawing.vertex_mem_pathImage_iff _ _).mpr hu)).symm
  by_cases hC : D.drawing.vertexPoint u ∈ D.disk.closedDisk
  · have hB : D.drawing.vertexPoint u ∈ D.disk.boundary := by
      rw [D.disk.boundary_eq_closed_sdiff_open]
      exact ⟨hC,hOld⟩
    have hx : branchTouchesAmbientBoundary P x :=
      ⟨_,hB,(D.drawing.vertex_mem_pathImage_iff _ _).mpr hu⟩
    obtain ⟨p,⟨hpM,hpB⟩,_⟩ := boundaryMarks_exactly_one P x hx
    have hp : p ∈ B.boundary ∩ D.disk.closedDisk := hMeet.symm ▸ hpM
    exact Or.inl ⟨p,hp.1,F.map_of_branch_mem x hpB⟩
  · have huK : D.drawing.vertexPoint u ∈ outsideVertexMarks (D := D) (S := S) :=
      ⟨u,⟨P.branch_in_S x hu,hC⟩,rfl⟩
    refine Or.inr ?_
    rw [hV]
    intro hf
    have huB : D.drawing.vertexPoint u ∈ F.map ⁻¹' (F.map '' B.closedDisk) := hf
    rw [hSat] at huB
    exact Set.disjoint_left.mp hAvoid huK huB

theorem undrawn_edge_endpoints_placement (B : JordanDisk)
    (hContains : D.disk.closedDisk ⊆ B.closedDisk)
    (hMeet : B.boundary ∩ D.disk.closedDisk = boundaryMarks P)
    (hAvoid : Disjoint (outsideVertexMarks (D := D) (S := S)) B.closedDisk)
    (f : P.quotientGraph.Edge) (hf : f ∉ collapsedLocalEdges P) :
    let W (x : P.quotientGraph.Vertex) :=
      F.vertexPosition x ∈ F.map '' B.boundary ∨ F.vertexPosition x ∉ F.map '' B.closedDisk
    W (P.quotientGraph.src f) ∧ W (P.quotientGraph.dst f) := by
  have h := undrawn_route_ends_not_open (P := P) f hf
  have sat := F.saturated_of_contains_old hContains
  rcases P.quotientModel.route_incidence f with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨F.endpoint_placement_of_not_old_interior B hMeet sat hAvoid _ _ ha h.1,
      F.endpoint_placement_of_not_old_interior B hMeet sat hAvoid _ _ hb h.2⟩
  · exact ⟨F.endpoint_placement_of_not_old_interior B hMeet sat hAvoid _ _ hb h.2,
      F.endpoint_placement_of_not_old_interior B hMeet sat hAvoid _ _ ha h.1⟩

/-- Protected singleton branches yield singleton fibers even before a map
fixing their desired locations is chosen. -/
theorem singleton_fiber_of_protected_branch (x : P.quotientGraph.Vertex) (u : G.Vertex)
    (hu : (P.branch x).vertexSet = {u}) :
    F.map ⁻¹' {F.map (D.drawing.vertexPoint u)} = {D.drawing.vertexPoint u} := by
  have huTrace := branch_trace_of_vertex_singleton P x u hu
  ext p
  constructor
  · intro he
    have hEq : F.map p = F.map (D.drawing.vertexPoint u) := Set.mem_singleton_iff.mp he
    rcases (F.fiber _ _).mp hEq with h | ⟨y,hy₁,hy₂⟩
    · exact Set.mem_singleton_iff.mpr h
    · have hx : D.drawing.vertexPoint u ∈ D.drawing.pathImage (P.branch x) :=
        huTrace.symm ▸ Set.mem_singleton _
      have hxy : x = y := by
        by_contra hn
        exact Set.disjoint_left.mp (branch_traces_disjoint P x y hn) hx hy₂
      subst y
      rwa [huTrace] at hy₁
  · rintro rfl
    exact rfl

theorem original_outside_singleton_fiber (u : G.Vertex) (hu : u ∈ S.vertexSet)
    (hOut : D.drawing.vertexPoint u ∉ D.disk.closedDisk) :
    F.map ⁻¹' {F.map (D.drawing.vertexPoint u)} = {D.drawing.vertexPoint u} :=
  F.singleton_fiber_of_protected_branch (P.branchAt u hu) u (P.branchAt_exterior_singleton u hu hOut)

/-- The protected inner vertex is genuinely in the enlarged interior, and
its collapsed value cannot equal any expanded boundary value. -/
theorem protected_center_in_image_interior (B : JordanDisk) (v : G.Vertex)
    (hvS : v ∈ S.vertexSet) (hr : 0 < r)
    (hvin : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hContains : D.disk.closedDisk ⊆ B.closedDisk)
    (hMeet : B.boundary ∩ D.disk.closedDisk = boundaryMarks P) :
    D.drawing.vertexPoint v ∈ B.openDisk ∧
      F.map (D.drawing.vertexPoint v) ∈ (F.map '' B.closedDisk) \ (F.map '' B.boundary) := by
  let z : Fin r := ⟨0,hr⟩
  have hvO : D.drawing.vertexPoint v ∈ D.disk.openDisk :=
    JordanDisk.openDisk_subset_of_closedDisk_subset (C.disks_in_disk z) (hvin z rfl)
  have hvC : D.drawing.vertexPoint v ∈ D.disk.closedDisk := by
    obtain ⟨p,_,hp⟩ := hvO
    exact ⟨p,hp⟩
  have hvN : D.drawing.vertexPoint v ∉ B.boundary := by
    intro h
    have hm : D.drawing.vertexPoint v ∈ boundaryMarks P := hMeet ▸ (⟨h,hvC⟩ :
      D.drawing.vertexPoint v ∈ B.boundary ∩ D.disk.closedDisk)
    have hb := boundaryMarks_subset P hm
    rw [D.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hvO
  refine ⟨?_,⟨⟨_,hContains hvC,rfl⟩,?_⟩⟩
  · by_contra h
    apply hvN
    rw [B.boundary_eq_closed_sdiff_open]
    exact ⟨hContains hvC,h⟩
  · rintro ⟨p,hp,he⟩
    have he' : p ∈ F.map ⁻¹' {F.map (D.drawing.vertexPoint v)} :=
      Set.mem_singleton_iff.mpr he
    rw [F.singleton_fiber_of_protected_branch _ _ (P.branchAt_innermost_singleton v hvS hr hvin)] at he'
    exact hvN ((Set.mem_singleton_iff.mp he') ▸ hp)

#print axioms saturated_of_contains_old
#print axioms injOn_expanded_boundary
#print axioms undrawn_edge_endpoints_placement
#print axioms protected_center_in_image_interior
end BranchFiberCollapse
end Q23.Repair.Normalization
