import RepairPlane

namespace Q23.Repair

/-- Simple in the edge-identity multigraph model: no loops or parallel edges. -/
def SimpleFiniteGraph (G : FiniteMultigraph) : Prop :=
  (∀ e, G.src e ≠ G.dst e) ∧
    ∀ e f, G.Incident e (G.src f) (G.dst f) → e = f

def nestedCircleEdges {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    (C : NestedJordanCycles D r) : Set G.Edge := ⋃ i, (C.circle i).cycle.edgeSet

/-- The real zero/one cost of the specified cycle, not an arbitrary objective. -/
noncomputable def cycleOffCircleCost {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {r : ℕ} (C : NestedJordanCycles D r)
    (S : GraphCycle G) : ℕ := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  exact (Finset.univ.filter (fun e => e ∈ S.edgeSet ∧ e ∉ nestedCircleEdges C)).card

def CheapestTerminalCycle {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    (C : NestedJordanCycles D r) (T : Set G.Vertex) (S : GraphCycle G) : Prop :=
  TerminalCycle G T S ∧ ∀ Q : GraphCycle G, TerminalCycle G T Q →
    cycleOffCircleCost C S ≤ cycleOffCircleCost C Q

namespace Normalization

noncomputable section
open Set

variable {G H : FiniteMultigraph} {r : ℕ}
variable {D : LocalDiskEmbedding G} (C : NestedJordanCycles D r)

def circleEdges : Set G.Edge := ⋃ i, (C.circle i).cycle.edgeSet

def retainedEdges (S : GraphCycle G) : Set G.Edge :=
  S.edgeSet ∪ circleEdges C

def pathInside {K : FiniteMultigraph} (p : GraphPath K) (j : Fin (p.length + 1)) : Prop :=
  0 < j.val ∧ j.val < p.length

/-- The final, composed certificate has actual original paths.  Nontrivial
branches are the maximal S–circle contact paths; circle-only interiors have
been suppressed into edge routes.  Parallel edges are still allowed here. -/
structure ZeroBranchRouteChecks (S : GraphCycle G) where
  branchPath : H.Vertex → GraphPath G
  branch_in_S : ∀ x, (branchPath x).vertexSet ⊆ S.vertexSet
  branch_zero : ∀ x, (branchPath x).edgeSet ⊆ S.edgeSet ∩ circleEdges C
  branch_disjoint : ∀ x y, x ≠ y →
    Disjoint (branchPath x).vertexSet (branchPath y).vertexSet
  covers_S : ∀ u ∈ S.vertexSet, ∃ x, u ∈ (branchPath x).vertexSet
  contact_maximal : ∀ x e, e ∈ S.edgeSet → e ∈ circleEdges C →
    (G.src e ∈ (branchPath x).vertexSet ∨ G.dst e ∈ (branchPath x).vertexSet) →
      e ∈ (branchPath x).edgeSet
  route : H.Edge → GraphPath G
  route_nonempty : ∀ f, 0 < (route f).length
  route_allowed : ∀ f, (route f).edgeSet ⊆ retainedEdges C S
  route_incidence : ∀ f,
    ((route f).start ∈ (branchPath (H.src f)).vertexSet ∧
      (route f).finish ∈ (branchPath (H.dst f)).vertexSet) ∨
    ((route f).start ∈ (branchPath (H.dst f)).vertexSet ∧
      (route f).finish ∈ (branchPath (H.src f)).vertexSet)
  route_inner_avoids_branches : ∀ f j, pathInside (route f) j →
    ∀ x, (route f).vertex j ∉ (branchPath x).vertexSet
  route_inner_avoids_routes : ∀ f g, f ≠ g → ∀ j,
    pathInside (route f) j → (route f).vertex j ∉ (route g).vertexSet
  route_edge_disjoint : ∀ f g, f ≠ g → Disjoint (route f).edgeSet (route g).edgeSet
  branch_route_edge_disjoint : ∀ x f,
    Disjoint (branchPath x).edgeSet (route f).edgeSet
  retained_edge_accounting : ∀ e ∈ retainedEdges C S,
    (∃ x, e ∈ (branchPath x).edgeSet) ∨ (∃ f, e ∈ (route f).edgeSet)

/-- These are image equations for the *given* S and indexed circles, not a
claim that an unrelated cycle family exists.  The geometric Jordan sets need
not be literally unchanged; see the notes. -/
structure ImageChecks (S : GraphCycle G) (S' : GraphCycle H)
    (C' : Fin r → GraphCycle H) (M : ZeroBranchRouteChecks (H := H) C S) : Prop where
  S_vertices : ∀ x, x ∈ S'.vertexSet ↔
    ∃ u ∈ S.vertexSet, u ∈ (M.branchPath x).vertexSet
  S_edges : ∀ f, f ∈ S'.edgeSet ↔
    ∃ e ∈ S.edgeSet, e ∉ circleEdges C ∧
      (M.route f).length = 1 ∧ (M.route f).edgeSet = {e}
  circle_vertices_forward : ∀ i x, x ∈ (C' i).vertexSet →
    (M.branchPath x).vertexSet ⊆ (C.circle i).cycle.vertexSet
  circle_routes_forward : ∀ i f, f ∈ (C' i).edgeSet →
    (M.route f).edgeSet ⊆ (C.circle i).cycle.edgeSet
  circle_vertices_cover : ∀ i u, u ∈ (C.circle i).cycle.vertexSet →
    (∃ x ∈ (C' i).vertexSet, u ∈ (M.branchPath x).vertexSet) ∨
    (∃ f ∈ (C' i).edgeSet, u ∈ (M.route f).vertexSet)
  circle_edges_cover : ∀ i e, e ∈ (C.circle i).cycle.edgeSet →
    (∃ x ∈ (C' i).vertexSet, e ∈ (M.branchPath x).edgeSet) ∨
    (∃ f ∈ (C' i).edgeSet, e ∈ (M.route f).edgeSet)
  no_extra_edges : ∀ f, f ∈ S'.edgeSet ∨ ∃ i, f ∈ (C' i).edgeSet

/-- Exterior edges mean edges of S not locally drawn in the input.  They stay
abstract; no global exterior drawing is required. -/
abbrev ExteriorSEdge (S : GraphCycle G) :=
  {e : G.Edge // e ∈ S.edgeSet ∧ e ∉ D.drawing.localEdges}

structure ProtectedChecks (S : GraphCycle G) (S' : GraphCycle H)
    (T : Set G.Vertex) (T' : Set H.Vertex) (v : G.Vertex)
    (D' : LocalDiskEmbedding H) (C' : NestedJordanCycles D' r)
    (M : ZeroBranchRouteChecks (H := H) C S) where
  disk_unchanged : D'.disk = D.disk
  vImage : H.Vertex
  v_singleton : (M.branchPath vImage).vertexSet = {v}
  v_on_cycle : vImage ∈ S'.vertexSet
  v_position : D'.drawing.vertexPoint vImage = D.drawing.vertexPoint v
  v_innermost : ∀ i : Fin r, i.val = 0 →
    D'.drawing.vertexPoint vImage ∈ (C'.circle i).disk.openDisk
  outside_vertex : ∀ u ∈ S.vertexSet,
    D.drawing.vertexPoint u ∉ D.disk.closedDisk →
    ∃ x ∈ S'.vertexSet, (M.branchPath x).vertexSet = {u} ∧
      D'.drawing.vertexPoint x = D.drawing.vertexPoint u
  terminal_forward : ∀ t ∈ T, ∃ x ∈ T',
    (M.branchPath x).vertexSet = {t} ∧
      D'.drawing.vertexPoint x = D.drawing.vertexPoint t
  terminal_backward : ∀ x ∈ T', ∃ t ∈ T,
    (M.branchPath x).vertexSet = {t}
  outsideEdge : ExteriorSEdge (D := D) S → H.Edge
  outsideEdge_injective : Function.Injective outsideEdge
  outsideEdge_forward : ∀ e,
    outsideEdge e ∈ S'.edgeSet ∧ outsideEdge e ∉ D'.drawing.localEdges ∧
      (M.route (outsideEdge e)).length = 1 ∧
      (M.route (outsideEdge e)).edgeSet = {e.val}
  outsideEdge_backward : ∀ f, f ∈ S'.edgeSet → f ∉ D'.drawing.localEdges →
    ∃ e, outsideEdge e = f

/-- Output cycles supplied to `ImageChecks` are precisely these actual cycles. -/
def ActualCircleImages (S : GraphCycle G) (S' : GraphCycle H)
    (D' : LocalDiskEmbedding H) (C' : NestedJordanCycles D' r)
    (M : ZeroBranchRouteChecks (H := H) C S) : Prop :=
  ImageChecks C S S' (fun i => (C'.circle i).cycle) M

/-- Direct splice obligation, not a proof: every *simple* quotient cycle has
an actual simple original lift using selected routes and only branch edges as
extras.  Terminal preservation and cost counting are separate consequences
that must be established from singleton terminals and edge disjointness. -/
def SimpleLiftLeaf (S : GraphCycle G) (M : ZeroBranchRouteChecks (H := H) C S) : Prop :=
  ∀ Q : GraphCycle H, ∃ L : GraphCycle G,
    (∀ f ∈ Q.edgeSet, (M.route f).edgeSet ⊆ L.edgeSet) ∧
    (∀ e ∈ L.edgeSet,
      (∃ f ∈ Q.edgeSet, e ∈ (M.route f).edgeSet) ∨
      (∃ x ∈ Q.vertexSet, e ∈ (M.branchPath x).edgeSet)) ∧
    (∀ x ∈ Q.vertexSet, (M.branchPath x).vertexSet ∩ L.vertexSet ≠ ∅)

/-- Raw positive physical-edge correspondence: no cost inequality or uniqueness
is stored. The route of each positive quotient edge is the singleton original
edge, every original off-circle S-edge occurs, and other routes are zero. -/
structure PositiveOrigins (S : GraphCycle G) (S0 : GraphCycle H)
    (M : ZeroBranchRouteChecks (H := H) C S) where
  origin : {f : H.Edge // f ∈ S0.edgeSet} ↪ G.Edge
  source_exact : Set.range origin = {e | e ∈ S.edgeSet ∧ e ∉ circleEdges C}
  route_singleton : ∀ f : {f : H.Edge // f ∈ S0.edgeSet},
    (M.route f.val).length = 1 ∧ (M.route f.val).edgeSet = {origin f}
  route_zero : ∀ f : H.Edge, f ∉ S0.edgeSet → (M.route f).edgeSet ⊆ circleEdges C

end
end Normalization

/-- Strong, genuinely linked output of the local zero-cost geometric stages.
It contains original branch paths, physical routes, circle images, original-v
singleton and exterior terminal/edge correspondence. It deliberately contains
NO UniqueSpanningCycle, SimpleFiniteGraph or numeric lift-cost conclusion. -/
structure LocalZeroCostReduction {G : FiniteMultigraph} (D : LocalDiskEmbedding G)
    (T : Set G.Vertex) (r : ℕ) (C : NestedJordanCycles D r)
    (S : GraphCycle G) (v : G.Vertex) where
  graph : FiniteMultigraph
  disk : LocalDiskEmbedding graph
  terminals : Set graph.Vertex
  cycle : GraphCycle graph
  circles : NestedJordanCycles disk r
  model : Normalization.ZeroBranchRouteChecks (H := graph) C S
  images : Normalization.ActualCircleImages C S cycle disk circles model
  preserve : Normalization.ProtectedChecks C S cycle T terminals v disk circles model

end Q23.Repair
