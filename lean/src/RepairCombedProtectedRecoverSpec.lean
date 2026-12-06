import Defs
import RepairDryWellPreparationRuns
import RepairCombingCutAnnularNormalizationAugmented

open Set
namespace Q23.Repair

/-- The abstract auxiliary graph for manuscript annular 365–377.  A protected
midpoint is contracted toward its physical owner along its zero half; its
other half is the original physical edge label. The closure vertex is a
protected midpoint of a *virtual* edge, not a new lattice step. -/
structure ProtectedCycleEncoding (G : FiniteMultigraph) (v u : Vertex) where
  point : G.Vertex → Vertex
  physical : Set G.Vertex
  point_inj : Set.InjOn point physical
  owner : G.Vertex → G.Vertex
  owner_physical : ∀ x, owner x ∈ physical
  owner_point : ∀ x, point (owner x) = point x
  zero : Set G.Edge
  zero_point : ∀ f ∈ zero, point (G.src f) = point (G.dst f)
  half : ∀ x : G.Vertex, x ∉ physical → G.Edge
  paid : ∀ x : G.Vertex, x ∉ physical → G.Edge
  half_zero : ∀ x hx, half x hx ∈ zero
  paid_nonzero : ∀ x hx, paid x hx ∉ zero
  half_incidence : ∀ x hx, G.Incident (half x hx) x (owner x)
  paid_incident : ∀ x hx, G.IncidentAt (paid x hx) x
  degree_two : ∀ x hx f, G.IncidentAt f x → f = half x hx ∨ f = paid x hx
  ghost : G.Vertex
  ghost_not_physical : ghost ∉ physical
  closure_start : G.Vertex
  closure_start_physical : closure_start ∈ physical
  closure_start_point : point closure_start = v
  closure_finish_point : point ghost = u
  closure_incidence : G.Incident (paid ghost ghost_not_physical) ghost closure_start
  endpoints_ne : v ≠ u
  label : G.Edge → Option Edge
  label_some_iff : ∀ f, (∃ e, label f = some e) ↔ f ∉ zero ∧ f ≠ paid ghost ghost_not_physical
  label_endpoints : ∀ f e, label f = some e →
    e.1 = s(point (G.src f), point (G.dst f))

namespace ProtectedCycleEncoding

variable {G : FiniteMultigraph} {v u : Vertex} (D : ProtectedCycleEncoding G v u)

abbrev terminals : Set G.Vertex := D.physicalᶜ
abbrev closure : G.Edge := D.paid D.ghost D.ghost_not_physical
def carried (C : GraphCycle G) : Set Edge :=
  {e | ∃ f ∈ C.edgeSet, D.label f = some e}

/-- The finite contraction leaves a cycle with original paid-edge identities.
Its lattice vertex names are injective. Exactly the closure is not a lattice
edge; no list of path vertices or steps is assumed as input. -/
structure PaidCycle (C : GraphCycle G) where
  graph : FiniteMultigraph
  cycle : GraphCycle graph
  point : graph.Vertex → Vertex
  point_inj : Set.InjOn point cycle.vertexSet
  point_exact : point '' cycle.vertexSet = D.point '' C.vertexSet
  edgeLabel : graph.Edge ↪ G.Edge
  paid_exact : edgeLabel '' cycle.edgeSet = C.edgeSet \ D.zero
  point_src : ∀ f, point (graph.src f) = D.point (G.src (edgeLabel f))
  point_dst : ∀ f, point (graph.dst f) = D.point (G.dst (edgeLabel f))
  closureEdge : graph.Edge
  closure_used : closureEdge ∈ cycle.edgeSet
  closure_exact : edgeLabel closureEdge = D.closure

/-- Cutting the virtual paid edge, orienting by the original endpoints, and
interpreting the remaining labels yields exactly the original physical support. -/
structure Recovered (C : GraphCycle G) where
  walk : RepairWalk v
  finish : walk.2.vertices (Fin.last walk.1) = u
  edges : (↑(walkEdges walk.2) : Set Edge) = D.carried C
  vertices : Set.range walk.2.vertices = D.point '' C.vertexSet

/-- Gate: the public cycle-to-SAW result follows from contraction and cut
without any hypothesis restating protection, geometry, or final combing. -/
theorem recover_of_stages (contract : ∀ C : GraphCycle G, TerminalCycle G D.terminals C →
      Nonempty (D.PaidCycle C))
    (cut : ∀ (C : GraphCycle G), D.PaidCycle C → Nonempty (D.Recovered C)) :
    ∀ C : GraphCycle G, TerminalCycle G D.terminals C → Nonempty (D.Recovered C) := by
  intro C hC
  obtain ⟨P⟩ := contract C hC
  exact cut C P

end ProtectedCycleEncoding
end Q23.Repair

#print axioms Q23.Repair.ProtectedCycleEncoding.recover_of_stages
