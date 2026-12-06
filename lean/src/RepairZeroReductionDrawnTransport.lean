import RepairZeroReductionCircleOrders
import RepairDrawnCycleJordan
import RepairDrawingPathInclusion
import RepairDrawnPathArc

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

/-- The collapse identifies exactly full physical zero-branch traces.
Thus there are no spurious identifications between routes or branches. -/
structure BranchFiberCollapse where
  map : Plane → Plane
  continuous : Continuous map
  fiber : ∀ p q : Plane, map p = map q ↔
    p = q ∨ ∃ x : P.quotientGraph.Vertex,
      p ∈ D.drawing.pathImage (P.branch x) ∧ q ∈ D.drawing.pathImage (P.branch x)

variable {P}

private theorem path_endpoints_mem (Q : GraphPath G) (e : G.Edge) (he : e ∈ Q.edgeSet) :
    G.src e ∈ Q.vertexSet ∧ G.dst e ∈ Q.vertexSet := by
  obtain ⟨j,rfl⟩ := he
  rcases Q.incidence j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨j.castSucc,h₁.symm⟩,⟨j.succ,h₂.symm⟩⟩
  · exact ⟨⟨j.succ,h₁.symm⟩,⟨j.castSucc,h₂.symm⟩⟩

private theorem pathImage_inter {p q : GraphPath G}
    (h : Disjoint p.edgeSet q.edgeSet) :
    D.drawing.pathImage p ∩ D.drawing.pathImage q =
      D.drawing.vertexPoint '' (p.vertexSet ∩ q.vertexSet) :=
  drawing_graphImage_inter_of_edge_disjoint D.drawing _ _ _ _ h
    (path_endpoints_mem p) (path_endpoints_mem q)

private theorem branch_images_disjoint (P : PhysicalPiecePartition C S)
    (x y : P.quotientGraph.Vertex) (hn : x ≠ y) :
    Disjoint (D.drawing.pathImage (P.branch x)) (D.drawing.pathImage (P.branch y)) := by
  have he : Disjoint (P.branch x).edgeSet (P.branch y).edgeSet :=
    Set.disjoint_left.mpr fun e hx hy => Set.disjoint_left.mp (P.branch_disjoint x y hn)
      (path_endpoints_mem _ e hx).1 (path_endpoints_mem _ e hy).1
  rw [Set.disjoint_iff_inter_eq_empty,pathImage_inter he,Set.disjoint_iff_inter_eq_empty.mp
    (P.branch_disjoint x y hn),Set.image_empty]

private theorem path_vertex_endpoint_or_inner (Q : GraphPath G) {v : G.Vertex}
    (hv : v ∈ Q.vertexSet) :
    v = Q.start ∨ v = Q.finish ∨ ∃ j, pathInside Q j ∧ Q.vertex j = v := by
  obtain ⟨j,hj⟩ := hv
  by_cases h₀ : j.val = 0
  · exact Or.inl (hj.symm.trans (congrArg Q.vertex (Fin.ext h₀)))
  · by_cases h₁ : j.val = Q.length
    · exact Or.inr (Or.inl (hj.symm.trans (congrArg Q.vertex (Fin.ext h₁))))
    · have hJ := j.isLt
      exact Or.inr (Or.inr ⟨j,⟨by omega,by omega⟩,hj⟩)

private theorem route_in_branch_is_endpoint (P : PhysicalPiecePartition C S)
    (f : P.quotientGraph.Edge) (x : P.quotientGraph.Vertex) {z : Plane}
    (hR : z ∈ D.drawing.pathImage (P.route f)) (hB : z ∈ D.drawing.pathImage (P.branch x)) :
    z = D.drawing.vertexPoint (P.route f).start ∨ z = D.drawing.vertexPoint (P.route f).finish := by
  have hInt : z ∈ D.drawing.pathImage (P.branch x) ∩ D.drawing.pathImage (P.route f) := ⟨hB,hR⟩
  have hd : Disjoint (P.branch x).edgeSet (P.route f).edgeSet :=
    P.quotientModel.branch_route_edge_disjoint x f
  rw [pathImage_inter hd] at hInt
  obtain ⟨u,hu,rfl⟩ := hInt
  rcases path_vertex_endpoint_or_inner (P.route f) hu.2 with h | h | ⟨j,hj,he⟩
  · exact Or.inl (congrArg _ h)
  · exact Or.inr (congrArg _ h)
  · exact (P.route_inner_off_S f j hj (he.symm ▸ P.branch_in_S x hu.1)).elim

private theorem distinct_routes_meet_only_at_endpoints (P : PhysicalPiecePartition C S)
    (f g : P.quotientGraph.Edge) (hf : f ≠ g) {z : Plane}
    (hF : z ∈ D.drawing.pathImage (P.route f)) (hG : z ∈ D.drawing.pathImage (P.route g)) :
    (z = D.drawing.vertexPoint (P.route f).start ∨ z = D.drawing.vertexPoint (P.route f).finish) ∧
    (z = D.drawing.vertexPoint (P.route g).start ∨ z = D.drawing.vertexPoint (P.route g).finish) := by
  have hInt : z ∈ D.drawing.pathImage (P.route f) ∩ D.drawing.pathImage (P.route g) := ⟨hF,hG⟩
  have hd : Disjoint (P.route f).edgeSet (P.route g).edgeSet :=
    P.quotientModel.route_edge_disjoint f g hf
  rw [pathImage_inter hd] at hInt
  obtain ⟨u,hu,rfl⟩ := hInt
  constructor
  · rcases path_vertex_endpoint_or_inner (P.route f) hu.1 with h | h | ⟨j,hj,he⟩
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (congrArg _ h)
    · exact (P.route_inner_avoids_routes f g hf j hj (he.symm ▸ hu.2)).elim
  · rcases path_vertex_endpoint_or_inner (P.route g) hu.2 with h | h | ⟨j,hj,he⟩
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (congrArg _ h)
    · exact (P.route_inner_avoids_routes g f hf.symm j hj (he.symm ▸ hu.1)).elim

/-- A quotient edge is locally drawn exactly when its whole original route
was already drawn. Exterior edges are not promoted to locally drawn arcs. -/
def collapsedLocalEdges (P : PhysicalPiecePartition C S) : Set P.quotientGraph.Edge :=
  {f | (P.route f).edgeSet ⊆ D.drawing.localEdges}

private structure OrientedOnRoute (P : PhysicalPiecePartition C S) (f : P.quotientGraph.Edge) where
  funOn : UnitInterval → Plane
  continuous : Continuous funOn
  injective : Function.Injective funOn
  range_eq : Set.range funOn = D.drawing.pathImage (P.route f)
  atSource : funOn 0 ∈ D.drawing.pathImage (P.branch (P.quotientGraph.src f))
  atTarget : funOn 1 ∈ D.drawing.pathImage (P.branch (P.quotientGraph.dst f))
  endpoints_eq :
    ((funOn 0 = D.drawing.vertexPoint (P.route f).start ∧
      funOn 1 = D.drawing.vertexPoint (P.route f).finish) ∨
     (funOn 0 = D.drawing.vertexPoint (P.route f).finish ∧
      funOn 1 = D.drawing.vertexPoint (P.route f).start))

private theorem orientedOnRoute_exists (P : PhysicalPiecePartition C S)
    (f : P.quotientGraph.Edge) (hf : f ∈ collapsedLocalEdges P) :
    Nonempty (OrientedOnRoute P f) := by
  obtain ⟨g,hg,hI⟩ := D.drawing.drawn_path_arc (P.route f) (P.route_nonempty f) hf
  have h := P.quotientModel.route_incidence f
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · refine ⟨⟨g,g.continuous,hg,hI,?_,?_,Or.inl ⟨g.source,g.target⟩⟩⟩
    · rw [g.source]
      exact (D.drawing.vertex_mem_pathImage_iff _ _).mpr ha
    · rw [g.target]
      exact (D.drawing.vertex_mem_pathImage_iff _ _).mpr hb
  · refine ⟨⟨g.symm,g.symm.continuous,?_,g.symm_range.trans hI,?_,?_,
      Or.inr ⟨g.symm.source,g.symm.target⟩⟩⟩
    · exact hg.comp unitInterval.symm_involutive.injective
    · rw [g.symm.source]
      exact (D.drawing.vertex_mem_pathImage_iff _ _).mpr hb
    · rw [g.symm.target]
      exact (D.drawing.vertex_mem_pathImage_iff _ _).mpr ha

private noncomputable def localRouteParam (P : PhysicalPiecePartition C S)
    (f : P.quotientGraph.Edge) (hf : f ∈ collapsedLocalEdges P) : OrientedOnRoute P f :=
  Classical.choice (orientedOnRoute_exists P f hf)

private theorem param_endpoint {f : P.quotientGraph.Edge} (O : OrientedOnRoute P f)
    (t : UnitInterval)
    (h : O.funOn t = D.drawing.vertexPoint (P.route f).start ∨
      O.funOn t = D.drawing.vertexPoint (P.route f).finish) :
    t = (0 : UnitInterval) ∨ t = 1 := by
  rcases O.endpoints_eq with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> rcases h with h | h
  · exact Or.inl (O.injective (h.trans h₀.symm))
  · exact Or.inr (O.injective (h.trans h₁.symm))
  · exact Or.inr (O.injective (h.trans h₁.symm))
  · exact Or.inl (O.injective (h.trans h₀.symm))

namespace BranchFiberCollapse
variable (F : BranchFiberCollapse P)

/-- Position of a contracted vertex, read at any representative point of
the same branch. -/
def vertexPosition (x : P.quotientGraph.Vertex) : Plane :=
  F.map (D.drawing.vertexPoint (P.branch x).start)

private theorem representative_mem (x : P.quotientGraph.Vertex) :
    D.drawing.vertexPoint (P.branch x).start ∈ D.drawing.pathImage (P.branch x) :=
  Or.inl ⟨_,⟨0,rfl⟩,rfl⟩

theorem map_of_branch_mem (x : P.quotientGraph.Vertex) {p : Plane}
    (hp : p ∈ D.drawing.pathImage (P.branch x)) : F.map p = F.vertexPosition x :=
  (F.fiber _ _).mpr (Or.inr ⟨x,hp,representative_mem x⟩)

theorem vertexPosition_injective : Function.Injective F.vertexPosition := by
  intro x y h
  by_contra hn
  have hx := representative_mem (P := P) x
  have hy := representative_mem (P := P) y
  rcases (F.fiber _ _).mp h with he | ⟨z,hxz,hyz⟩
  · exact Set.disjoint_left.mp (branch_images_disjoint P x y hn) hx (he.symm ▸ hy)
  · have hxz' : x = z := by
      by_contra hne
      exact Set.disjoint_left.mp (branch_images_disjoint P x z hne) hx hxz
    have hyz' : y = z := by
      by_contra hne
      exact Set.disjoint_left.mp (branch_images_disjoint P y z hne) hy hyz
    exact hn (hxz'.trans hyz'.symm)

private theorem map_eq_vertexPosition_iff (x : P.quotientGraph.Vertex) (p : Plane) :
    F.map p = F.vertexPosition x ↔ p ∈ D.drawing.pathImage (P.branch x) := by
  constructor
  · intro h
    rcases (F.fiber _ _).mp h with he | ⟨y,hp,hy⟩
    · exact he.symm ▸ representative_mem x
    · have he : x = y := by
        by_contra hn
        exact Set.disjoint_left.mp (branch_images_disjoint P x y hn) (representative_mem x) hy
      exact he.symm ▸ hp
  · exact F.map_of_branch_mem x

/-- Transport the entire actual local drawing through a fiber-exact collapse.
The endpoint and intersection conditions are derived from original paths
and route disjointness, including the case of a quotient loop. -/
noncomputable def localDrawing : LocalDrawing P.quotientGraph where
  vertexPoint := F.vertexPosition
  vertex_injective := F.vertexPosition_injective
  localEdges := collapsedLocalEdges P
  edgeArc f hf := F.map ∘ (localRouteParam P f hf).funOn
  arc_continuous f hf := F.continuous.comp (localRouteParam P f hf).continuous
  arc_start f hf := F.map_of_branch_mem _ (localRouteParam P f hf).atSource
  arc_end f hf := F.map_of_branch_mem _ (localRouteParam P f hf).atTarget
  arc_simple := by
    intro f hf s t he
    let O := localRouteParam P f hf
    have hs : O.funOn s ∈ D.drawing.pathImage (P.route f) := O.range_eq ▸ ⟨s,rfl⟩
    have ht : O.funOn t ∈ D.drawing.pathImage (P.route f) := O.range_eq ▸ ⟨t,rfl⟩
    rcases (F.fiber _ _).mp he with h | ⟨x,hxs,hxt⟩
    · exact Or.inl (O.injective h)
    · have hS := param_endpoint O s (route_in_branch_is_endpoint P f x hs hxs)
      have hT := param_endpoint O t (route_in_branch_is_endpoint P f x ht hxt)
      rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩, F.vertexPosition_injective
          ((F.map_of_branch_mem _ O.atSource).symm.trans (he.trans (F.map_of_branch_mem _ O.atTarget)))⟩
      · exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩, F.vertexPosition_injective
          ((F.map_of_branch_mem _ O.atSource).symm.trans (he.symm.trans (F.map_of_branch_mem _ O.atTarget)))⟩
      · exact Or.inl rfl
  arc_avoids_vertices := by
    intro f hf t h₀ h₁ x he
    let O := localRouteParam P f hf
    have ht : O.funOn t ∈ D.drawing.pathImage (P.route f) := O.range_eq ▸ ⟨t,rfl⟩
    have hB := (F.map_eq_vertexPosition_iff x (O.funOn t)).mp he
    exact (param_endpoint O t (route_in_branch_is_endpoint P f x ht hB)).elim h₀ h₁
  arcs_intersect_at_ends := by
    intro f g hf hg hn s t he
    let U := localRouteParam P f hf
    let V := localRouteParam P g hg
    have hs : U.funOn s ∈ D.drawing.pathImage (P.route f) := U.range_eq ▸ ⟨s,rfl⟩
    have ht : V.funOn t ∈ D.drawing.pathImage (P.route g) := V.range_eq ▸ ⟨t,rfl⟩
    rcases (F.fiber _ _).mp he with h | ⟨x,hxs,hxt⟩
    · have hEnds := distinct_routes_meet_only_at_endpoints P f g hn hs (h.symm ▸ ht)
      exact ⟨param_endpoint U s hEnds.1,param_endpoint V t (h ▸ hEnds.2)⟩
    · exact ⟨param_endpoint U s (route_in_branch_is_endpoint P f x hs hxs),
        param_endpoint V t (route_in_branch_is_endpoint P g x ht hxt)⟩

/-- Physical image of every retained drawn route, including its full arcs. -/
theorem edgeImage_eq (f : P.quotientGraph.Edge) (hf : f ∈ collapsedLocalEdges P) :
    F.localDrawing.edgeImage f = F.map '' D.drawing.pathImage (P.route f) := by
  have hr := (localRouteParam P f hf).range_eq
  rw [← hr]
  ext p
  constructor
  · intro hp
    obtain ⟨hf',t,ht⟩ := Set.mem_iUnion.mp hp
    exact ⟨_,⟨t,rfl⟩,ht⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨hf,⟨t,rfl⟩⟩

#print axioms localDrawing
#print axioms edgeImage_eq
end BranchFiberCollapse
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

private theorem vertex_has_path_edge (Q : GraphPath G) (hQ : 0 < Q.length)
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
    have h := Q.incidence k
    exact ⟨Q.edge k,⟨k,rfl⟩,h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩

private theorem drawn_edge_endpoint_mem {e : G.Edge} (he : e ∈ D.drawing.localEdges)
    {u : G.Vertex} (hu : G.IncidentAt e u) : D.drawing.vertexPoint u ∈ D.drawing.edgeImage e := by
  apply Set.mem_iUnion.mpr
  refine ⟨he,?_⟩
  rcases hu with h | h
  · exact ⟨intervalZero,(D.drawing.arc_start e he).trans (congrArg D.drawing.vertexPoint h)⟩
  · exact ⟨intervalOne,(D.drawing.arc_end e he).trans (congrArg D.drawing.vertexPoint h)⟩

theorem drawn_positive_path_in_disk (Q : GraphPath G)
    (hQ : 0 < Q.length) (hl : Q.edgeSet ⊆ D.drawing.localEdges) :
    D.drawing.pathImage Q ⊆ D.disk.closedDisk := by
  rintro p (⟨u,hu,rfl⟩ | hE)
  · obtain ⟨e,he,hend⟩ := vertex_has_path_edge Q hQ hu
    exact D.edges_in_disk e (hl he) (drawn_edge_endpoint_mem (hl he) hend)
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hE
    obtain ⟨hE,hp⟩ := Set.mem_iUnion.mp he
    exact D.edges_in_disk e (hl hE) hp

private theorem singleton_route_both_incident {f : P.quotientGraph.Edge} {e : G.Edge}
    (hl : (P.route f).length = 1) (he : (P.route f).edgeSet = {e}) :
    G.IncidentAt e (P.route f).start ∧ G.IncidentAt e (P.route f).finish := by
  let Q := P.route f
  let k : Fin Q.length := ⟨0,by change 0 < (P.route f).length; omega⟩
  have hk : Q.edge k = e := Set.mem_singleton_iff.mp (he ▸ (show Q.edge k ∈ Q.edgeSet from ⟨k,rfl⟩))
  have h₀ : k.castSucc = 0 := Fin.ext rfl
  have h₁ : k.succ = Fin.last Q.length := Fin.ext hl.symm
  have h := Q.incidence k
  rw [hk,h₀,h₁] at h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨Or.inl h₁,Or.inr h₂⟩
  · exact ⟨Or.inr h₂,Or.inl h₁⟩

namespace BranchFiberCollapse
variable (F : BranchFiberCollapse P)

/-- An original branch vertex representing a quotient vertex maps to
that vertex's actual position. -/
theorem vertexPoint_at_branch_vertex (x : P.quotientGraph.Vertex) {u : G.Vertex}
    (hu : u ∈ (P.branch x).vertexSet) :
    F.localDrawing.vertexPoint x = F.map (D.drawing.vertexPoint u) :=
  (F.map_of_branch_mem x ((D.drawing.vertex_mem_pathImage_iff _ _).mpr hu)).symm

private theorem route_local_of_original_inside (f : P.quotientGraph.Edge)
    (hin : D.drawing.vertexPoint (P.route f).start ∈ D.disk.openDisk ∨
      D.drawing.vertexPoint (P.route f).finish ∈ D.disk.openDisk) :
    f ∈ collapsedLocalEdges P := by
  intro e he
  rcases P.route_allowed f he with hs | hc
  · obtain ⟨h₁,h₂⟩ := P.route_singleton_of_S_edge f e hs he
    have hh := singleton_route_both_incident (P := P) h₁ h₂
    rcases hin with hin | hin
    · exact D.interior_complete _ hin e hh.1
    · exact D.interior_complete _ hin e hh.2
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
    exact (C.circle i).edges_local hi

/-- Exact disk transport retaining the original ambient disk. Only forward
closed containment and backward interior membership are needed; a branch
touching the boundary is not required to preserve pointwise interior
membership in the forward direction. -/
noncomputable def localDiskEmbedding
    (hClosed : MapsTo F.map D.disk.closedDisk D.disk.closedDisk)
    (hOpen : ∀ p, F.map p ∈ D.disk.openDisk → p ∈ D.disk.openDisk) :
    LocalDiskEmbedding P.quotientGraph where
  disk := D.disk
  drawing := F.localDrawing
  edges_in_disk := by
    intro f hf
    rw [F.edgeImage_eq f hf]
    rintro p ⟨q,hq,rfl⟩
    exact hClosed (drawn_positive_path_in_disk (P.route f) (P.route_nonempty f) hf hq)
  interior_complete := by
    intro x hx f hf
    apply route_local_of_original_inside
    rcases hf with he | he
    · have hmem := (P.quotient_src_iff f x).mp he
      exact Or.inl (hOpen _ ((F.vertexPoint_at_branch_vertex x hmem) ▸ hx))
    · have hmem := (P.quotient_dst_iff f x).mp he
      exact Or.inr (hOpen _ ((F.vertexPoint_at_branch_vertex x hmem) ▸ hx))

#print axioms vertexPoint_at_branch_vertex
#print axioms localDiskEmbedding
end BranchFiberCollapse
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

private theorem embedded_input_route_trace (i : Fin r) (f : P.quotientGraph.Edge)
    (h : (P.route f).edgeSet ⊆ (C.circle i).cycle.edgeSet) :
    D.drawing.pathImage (P.route f) ⊆ (C.circle i).disk.boundary := by
  rw [← (C.circle i).image_eq_boundary]
  rintro p (⟨u,hu,rfl⟩ | he)
  · exact Or.inl ⟨u,circle_route_vertices_of_edge_subset P f i h hu,rfl⟩
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp he
    obtain ⟨hr,hp⟩ := Set.mem_iUnion.mp he
    exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨h hr,hp⟩⟩)

namespace BranchFiberCollapse
variable (F : BranchFiberCollapse P)

/-- The image cycle drawing is exactly the continuous image of the entire
original boundary. In particular no circle-only suppression segment is lost
from the geometric boundary. -/
theorem circle_image_eq (A : SpanningSeams P) (K : ∀ i : Fin r, CircleOrderCertificate P i) (i : Fin r) :
    F.localDrawing.cycleImage (K i).order.toGraphCycle = F.map '' (C.circle i).disk.boundary := by
  have I := verified_imageChecks_of_cycleOrders A K
  ext p
  constructor
  · rintro (⟨x,hx,rfl⟩ | he)
    · have hx' := I.circle_vertices_forward i x hx
      have hb : (P.branch x).start ∈ (C.circle i).cycle.vertexSet := hx' ⟨0,rfl⟩
      exact ⟨_,((C.circle i).mem_boundary_iff_vertex _).mpr hb,rfl⟩
    · obtain ⟨f,hf⟩ := Set.mem_iUnion.mp he
      obtain ⟨hfI,hp⟩ := Set.mem_iUnion.mp hf
      have hR := I.circle_routes_forward i f hfI
      have hlocal : f ∈ collapsedLocalEdges P := fun e he => (C.circle i).edges_local (hR he)
      rw [F.edgeImage_eq f hlocal] at hp
      obtain ⟨q,hq,rfl⟩ := hp
      exact ⟨q,embedded_input_route_trace i f hR hq,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    rw [← (C.circle i).image_eq_boundary] at hq
    rcases hq with ⟨u,hu,rfl⟩ | he
    · rcases I.circle_vertices_cover i u hu with ⟨x,hx,hxu⟩ | ⟨f,hf,hfu⟩
      · exact Or.inl ⟨x,hx,F.vertexPoint_at_branch_vertex x hxu⟩
      · have hR := I.circle_routes_forward i f hf
        have hlocal : f ∈ collapsedLocalEdges P := fun e he => (C.circle i).edges_local (hR he)
        have hNew : F.map (D.drawing.vertexPoint u) ∈ F.localDrawing.edgeImage f := by
          rw [F.edgeImage_eq f hlocal]
          exact ⟨_,Or.inl ⟨u,hfu,rfl⟩,rfl⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hf,hNew⟩⟩)
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp he
      obtain ⟨heJ,hq⟩ := Set.mem_iUnion.mp he
      rcases I.circle_edges_cover i e heJ with ⟨x,hx,hxe⟩ | ⟨f,hf,hfe⟩
      · have hqB : q ∈ D.drawing.pathImage (P.branch x) :=
          Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hxe,hq⟩⟩)
        exact Or.inl ⟨x,hx,(F.map_of_branch_mem x hqB).symm⟩
      · have hR := I.circle_routes_forward i f hf
        have hlocal : f ∈ collapsedLocalEdges P := fun e he => (C.circle i).edges_local (hR he)
        have hqR : q ∈ D.drawing.pathImage (P.route f) :=
          Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hfe,hq⟩⟩)
        have hNew : F.map q ∈ F.localDrawing.edgeImage f := by
          rw [F.edgeImage_eq f hlocal]
          exact ⟨q,hqR,rfl⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hf,hNew⟩⟩)

variable (hClosed : MapsTo F.map D.disk.closedDisk D.disk.closedDisk)
variable (hOpen : ∀ p, F.map p ∈ D.disk.openDisk → p ∈ D.disk.openDisk)

/-- Given actual parameterized disks for the three collapsed images of
each input disk, their original nested ordering transports automatically.
The main disk is literally unchanged. -/
noncomputable def nestedCircleImages (A : SpanningSeams P)
    (K : ∀ i : Fin r, CircleOrderCertificate P i) (E : Fin r → JordanDisk)
    (hEclosed : ∀ i, (E i).closedDisk = F.map '' (C.circle i).disk.closedDisk)
    (hEopen : ∀ i, (E i).openDisk = F.map '' (C.circle i).disk.openDisk)
    (hEboundary : ∀ i, (E i).boundary = F.map '' (C.circle i).disk.boundary) :
    NestedJordanCycles (F.localDiskEmbedding hClosed hOpen) r where
  circle i :=
    ⟨(K i).order.toGraphCycle,E i,
      fun f hf e he => (C.circle i).edges_local (((K i).routes_exact f).mp hf he),
      (F.circle_image_eq A K i).trans (hEboundary i).symm⟩
  disks_in_disk := by
    intro i p hp
    change p ∈ (E i).closedDisk at hp
    rw [hEclosed] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact hClosed (C.disks_in_disk i hq)
  nesting := by
    intro i j hij
    change (E i).closedDisk ⊆ (E j).openDisk
    rw [hEclosed,hEopen]
    exact Set.image_mono (C.nesting i j hij)
  vertices_disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := (K i).image_vertices_forward x hxi
    have hj := (K j).image_vertices_forward x hxj
    have hx : (P.branch x).start ∈ (P.branch x).vertexSet := ⟨0,rfl⟩
    exact Set.disjoint_left.mp (C.vertices_disjoint i j hij) (hi hx) (hj hx)

#print axioms circle_image_eq
#print axioms nestedCircleImages
end BranchFiberCollapse
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}
namespace BranchFiberCollapse
variable (F : BranchFiberCollapse P)

noncomputable def quotientTerminals (T : Set G.Vertex) (hT : TerminalCycle G T S) :
    Set P.quotientGraph.Vertex :=
  {x | ∃ t, ∃ ht : t ∈ T, P.branchAt t (hT ht) = x}

private noncomputable def exteriorRoute (e : ExteriorSEdge (D := D) S) :
    P.quotientGraph.Edge :=
  Classical.choose (P.exists_unique_route_for_exterior_S_edge e)

private theorem exteriorRoute_spec (e : ExteriorSEdge (D := D) S) :
    (P.route (exteriorRoute (P := P) e)).length = 1 ∧
      (P.route (exteriorRoute (P := P) e)).edgeSet = {e.val} :=
  (Classical.choose_spec (P.exists_unique_route_for_exterior_S_edge e)).1

private theorem exteriorRoute_inj : Function.Injective (exteriorRoute (P := P)) := by
  intro e f h
  apply Subtype.ext
  have he := (exteriorRoute_spec (P := P) e).2
  rw [h] at he
  have hEq : ({e.val} : Set G.Edge) = {f.val} := he.symm.trans (exteriorRoute_spec (P := P) f).2
  exact Set.mem_singleton_iff.mp (hEq ▸ (Set.mem_singleton e.val))

/-- Exact protected correspondence under the transported circle/disk
realization. Only the finitely many required original vertex positions need
be fixed by the collapse; there is no assumption that it fixes the whole
outer complementary region. -/
noncomputable def protectedChecks
    (hClosed : MapsTo F.map D.disk.closedDisk D.disk.closedDisk)
    (hOpen : ∀ p, F.map p ∈ D.disk.openDisk → p ∈ D.disk.openDisk)
    (A : SpanningSeams P) (K : ∀ i : Fin r, CircleOrderCertificate P i) (E : Fin r → JordanDisk)
    (hEc : ∀ i, (E i).closedDisk = F.map '' (C.circle i).disk.closedDisk)
    (hEo : ∀ i, (E i).openDisk = F.map '' (C.circle i).disk.openDisk)
    (hEb : ∀ i, (E i).boundary = F.map '' (C.circle i).disk.boundary)
    (T : Set G.Vertex) (v : G.Vertex) (hT : TerminalCycle G T S)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvin : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hvS : v ∈ S.vertexSet)
    (fix_outside : ∀ u ∈ S.vertexSet, D.drawing.vertexPoint u ∉ D.disk.closedDisk →
      F.map (D.drawing.vertexPoint u) = D.drawing.vertexPoint u)
    (fix_v : F.map (D.drawing.vertexPoint v) = D.drawing.vertexPoint v) :
    ProtectedChecks C S A.toCycleOrder.toGraphCycle T (quotientTerminals T hT) v
      (F.localDiskEmbedding hClosed hOpen) (F.nestedCircleImages hClosed hOpen A K E hEc hEo hEb)
      P.quotientModel where
  disk_unchanged := rfl
  vImage := P.branchAt v hvS
  v_singleton := P.branchAt_innermost_singleton v hvS hr hvin
  v_on_cycle := by rw [A.toCycleOrder_spans]; trivial
  v_position := (F.vertexPoint_at_branch_vertex _ (P.branchAt_mem v hvS)).trans fix_v
  v_innermost := by
    intro i hi
    change F.localDrawing.vertexPoint (P.branchAt v hvS) ∈ (E i).openDisk
    rw [F.vertexPoint_at_branch_vertex _ (P.branchAt_mem v hvS),hEo]
    exact ⟨_,hvin i hi,rfl⟩
  outside_vertex := by
    intro u hu hOut
    refine ⟨P.branchAt u hu,?_,P.branchAt_exterior_singleton u hu hOut,?_⟩
    · rw [A.toCycleOrder_spans]
      trivial
    · exact (F.vertexPoint_at_branch_vertex _ (P.branchAt_mem u hu)).trans (fix_outside u hu hOut)
  terminal_forward := by
    intro u hu
    refine ⟨P.branchAt u (hT hu),⟨u,hu,rfl⟩,P.branchAt_exterior_singleton u (hT hu) (hTout u hu),?_⟩
    exact (F.vertexPoint_at_branch_vertex _ (P.branchAt_mem u (hT hu))).trans
      (fix_outside u (hT hu) (hTout u hu))
  terminal_backward := by
    rintro x ⟨t,ht,rfl⟩
    exact ⟨t,ht,P.branchAt_exterior_singleton t (hT ht) (hTout t ht)⟩
  outsideEdge := exteriorRoute
  outsideEdge_injective := exteriorRoute_inj
  outsideEdge_forward := by
    intro e
    have heC : e.val ∉ circleEdges C := by
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact e.property.2 ((C.circle i).edges_local hi)
    have hp := exteriorRoute_spec (P := P) e
    refine ⟨(A.toCycleOrder_exact_image _).mpr ⟨e.val,e.property.1,heC,hp⟩,?_,hp⟩
    intro hh
    exact e.property.2 (hh (hp.2.symm ▸ Set.mem_singleton e.val))
  outsideEdge_backward := by
    intro f hf hn
    obtain ⟨e,heS,_,hℓ,hE⟩ := (A.toCycleOrder_exact_image f).mp hf
    have he : e ∉ D.drawing.localEdges := by
      intro h
      apply hn
      change (P.route f).edgeSet ⊆ D.drawing.localEdges
      rw [hE]
      rintro _ rfl
      exact h
    let e' : ExteriorSEdge (D := D) S := ⟨e,heS,he⟩
    obtain ⟨g,_,hg⟩ := P.exists_unique_route_for_exterior_S_edge e'
    exact ⟨e',(hg _ (exteriorRoute_spec (P := P) e')).trans (hg f ⟨hℓ,hE⟩).symm⟩

#print axioms protectedChecks
end BranchFiberCollapse
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

namespace BranchFiberCollapse
variable (F : BranchFiberCollapse P)

/-- Exact necessary and sufficient ambient placement conditions for the
computed local drawing. In particular global invariance of the ambient
boundary is not necessary; only vertices incident to undrawn routes must
avoid the ambient interior. -/
structure AmbientPlacement : Prop where
  drawn_inside : ∀ f ∈ collapsedLocalEdges P,
    F.map '' D.drawing.pathImage (P.route f) ⊆ D.disk.closedDisk
  undrawn_endpoints : ∀ f ∉ collapsedLocalEdges P,
    F.vertexPosition (P.quotientGraph.src f) ∉ D.disk.openDisk ∧
    F.vertexPosition (P.quotientGraph.dst f) ∉ D.disk.openDisk

noncomputable def localDiskEmbedding_of_placement (h : F.AmbientPlacement) :
    LocalDiskEmbedding P.quotientGraph where
  disk := D.disk
  drawing := F.localDrawing
  edges_in_disk := by
    intro f hf
    rw [F.edgeImage_eq f hf]
    exact h.drawn_inside f hf
  interior_complete := by
    intro x hx f hf
    by_contra hn
    rcases hf with he | he
    · exact (h.undrawn_endpoints f hn).1 (he.symm ▸ hx)
    · exact (h.undrawn_endpoints f hn).2 (he.symm ▸ hx)

theorem placement_necessary (D' : LocalDiskEmbedding P.quotientGraph)
    (hD : D'.disk = D.disk) (hd : D'.drawing = F.localDrawing) :
    F.AmbientPlacement := by
  refine ⟨?_,?_⟩
  · intro f hf
    have h := D'.edges_in_disk f (hd.symm ▸ hf)
    rw [hD,hd,F.edgeImage_eq f hf] at h
    exact h
  · intro f hf
    constructor <;> intro h
    · have hmem : D'.drawing.vertexPoint (P.quotientGraph.src f) ∈ D'.disk.openDisk := by
        rw [hD,hd]
        exact h
      have hloc := D'.interior_complete (P.quotientGraph.src f) hmem f (Or.inl rfl)
      rw [hd] at hloc
      exact hf hloc
    · have hmem : D'.drawing.vertexPoint (P.quotientGraph.dst f) ∈ D'.disk.openDisk := by
        rw [hD,hd]
        exact h
      have hloc := D'.interior_complete (P.quotientGraph.dst f) hmem f (Or.inr rfl)
      rw [hd] at hloc
      exact hf hloc

private theorem cycle_ends_mem (J : GraphCycle G) (e : G.Edge) (he : e ∈ J.edgeSet) :
    G.src e ∈ J.vertexSet ∧ G.dst e ∈ J.vertexSet := by
  obtain ⟨j,rfl⟩ := he
  rcases J.incidence j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨j,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨j,h₂.symm⟩⟩

private theorem branch_trace_on_some_circle (x : P.quotientGraph.Vertex)
    (hp : 0 < (P.branch x).length) :
    ∃ i : Fin r, D.drawing.pathImage (P.branch x) ⊆ (C.circle i).disk.boundary := by
  let B := P.branch x
  let e := B.edge ⟨0,hp⟩
  have hE := (P.branch_zero x (show e ∈ B.edgeSet from ⟨⟨0,hp⟩,rfl⟩)).2
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hE
  have hv := P.branch_in_circle_of_contact x i
    (path_endpoints_mem B e ⟨_,rfl⟩).1 (cycle_ends_mem (C.circle i).cycle e hi).1
  have hE' : B.edgeSet ⊆ (C.circle i).cycle.edgeSet := by
    intro f hf
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (P.branch_zero x hf).2
    by_cases he : i = j
    · subst j
      exact hj
    · have hui := hv (path_endpoints_mem B f hf).1
      have huj := (cycle_ends_mem (C.circle j).cycle f hj).1
      exact (Set.disjoint_left.mp (C.vertices_disjoint i j he) hui huj).elim
  refine ⟨i,?_⟩
  rw [← (C.circle i).image_eq_boundary]
  rintro p (⟨u,hu,rfl⟩ | hh)
  · exact Or.inl ⟨u,hv hu,rfl⟩
  · obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hh
    obtain ⟨hfE,hp⟩ := Set.mem_iUnion.mp hf
    exact Or.inr (Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hE' hfE,hp⟩⟩)

private theorem branch_trace_eq_of_zero (x : P.quotientGraph.Vertex)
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
    exact representative_mem x

private theorem boundary_of_eq_circle_boundary (i : Fin r) {p q : Plane}
    (hq : q ∈ (C.circle i).disk.boundary) (he : F.map p = F.map q) :
    p ∈ (C.circle i).disk.boundary := by
  rcases (F.fiber _ _).mp he with h | ⟨x,hx,hy⟩
  · exact h.symm ▸ hq
  · by_cases h₀ : (P.branch x).length = 0
    · rw [branch_trace_eq_of_zero x h₀] at hx hy
      exact ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm).symm ▸ hq
    · obtain ⟨j,hj⟩ := branch_trace_on_some_circle x (by omega)
      have hjq := hj hy
      have hiEq : i = j := by
        by_contra hne
        have hi' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        rw [(C.circle i).disk.boundary_eq_closed_sdiff_open] at hq
        rw [(C.circle j).disk.boundary_eq_closed_sdiff_open] at hjq
        rcases lt_or_gt_of_ne hi' with h | h
        · exact hjq.2 (C.nesting i j h hq.1)
        · exact hq.2 (C.nesting j i h hjq.1)
      exact hiEq.symm ▸ hj hx

theorem input_circle_boundary_saturated (i : Fin r) :
    F.map ⁻¹' (F.map '' (C.circle i).disk.boundary) = (C.circle i).disk.boundary := by
  ext p
  constructor
  · rintro ⟨q,hq,h⟩
    exact F.boundary_of_eq_circle_boundary i hq h.symm
  · intro h
    exact ⟨p,h,rfl⟩

/-- The transported boundary is not just closed or connected: it is
actually realized by a Jordan disk, using the bundled drawn graph cycle. -/
theorem exists_circle_image_disk (A : SpanningSeams P)
    (K : ∀ i : Fin r, CircleOrderCertificate P i) (i : Fin r) :
    ∃ E : JordanDisk, E.boundary = F.map '' (C.circle i).disk.boundary := by
  have hlocal : (K i).order.toGraphCycle.edgeSet ⊆ F.localDrawing.localEdges :=
    fun f hf e he => (C.circle i).edges_local (((K i).routes_exact f).mp hf he)
  obtain ⟨E,hE⟩ := F.localDrawing.exists_cycleJordanDisk (K i).order.toGraphCycle hlocal
  exact ⟨E,hE.trans (F.circle_image_eq A K i)⟩

#print axioms exists_circle_image_disk
#print axioms localDiskEmbedding_of_placement
#print axioms placement_necessary
#print axioms input_circle_boundary_saturated
end BranchFiberCollapse
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

namespace BranchFiberCollapse
variable (F : BranchFiberCollapse P)

/-- Exact final composition with the ambient placement assumptions. This
does not assert that such a placement always exists for the original
boundary-touching inputs. It checks that no other drawing, image or
protected-correspondence obligations are lost. -/
noncomputable def toLocalZeroCostReduction
    (hClosed : MapsTo F.map D.disk.closedDisk D.disk.closedDisk)
    (hOpen : ∀ p, F.map p ∈ D.disk.openDisk → p ∈ D.disk.openDisk)
    (A : SpanningSeams P) (K : ∀ i : Fin r, CircleOrderCertificate P i) (E : Fin r → JordanDisk)
    (hEc : ∀ i, (E i).closedDisk = F.map '' (C.circle i).disk.closedDisk)
    (hEo : ∀ i, (E i).openDisk = F.map '' (C.circle i).disk.openDisk)
    (hEb : ∀ i, (E i).boundary = F.map '' (C.circle i).disk.boundary)
    (T : Set G.Vertex) (v : G.Vertex) (hT : TerminalCycle G T S)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvin : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hvS : v ∈ S.vertexSet)
    (fix_outside : ∀ u ∈ S.vertexSet, D.drawing.vertexPoint u ∉ D.disk.closedDisk →
      F.map (D.drawing.vertexPoint u) = D.drawing.vertexPoint u)
    (fix_v : F.map (D.drawing.vertexPoint v) = D.drawing.vertexPoint v) :
    LocalZeroCostReduction D T r C S v :=
  P.composeLocalZeroCostReduction A.toCycleOrder
    (F.localDiskEmbedding hClosed hOpen) (quotientTerminals T hT)
    (F.nestedCircleImages hClosed hOpen A K E hEc hEo hEb)
    (verified_imageChecks_of_cycleOrders A K)
    (F.protectedChecks hClosed hOpen A K E hEc hEo hEb T v hT hTout hr hvin hvS fix_outside fix_v)

#print axioms toLocalZeroCostReduction
end BranchFiberCollapse
end Q23.Repair.Normalization
