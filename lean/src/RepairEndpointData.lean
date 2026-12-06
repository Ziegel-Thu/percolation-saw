-- Definition-only adaptation; old source hash in geometry/legacy-inspected.sha256.
import RepairData
import RepairPlane

/-!
Endpoint reconnection for actual square-lattice self-avoiding walks, as in
Lemma 4.3 of the paper.  This module only defines the geometry needed by this
lemma; finite-multigraph-to-lattice interoperability belongs to the separate
lattice bridge module.
-/

noncomputable section

open Set

namespace Q23.Repair

/-- The standard straight-line embedding of a lattice vertex. -/
def endpointVertexPoint (v : Vertex) : Plane := ((v.1 : ℝ), (v.2 : ℝ))

/-- The entire closed line segment occupied by an actual undirected lattice edge. -/
def endpointEdgeTrace (e : Edge) : Set Plane :=
  {p | ∃ x y : Vertex, e.val = s(x, y) ∧
    p ∈ segment ℝ (endpointVertexPoint x) (endpointVertexPoint y)}

/-- A consecutive portion of a walk's continuous polygonal trace.  Both vertices
and complete edge segments are included, so this also represents a singleton
contact and a zero-step walk. -/
def endpointWalkSection {v : Vertex} {n : ℕ} (γ : SAW v n) (a b : ℕ) : Set Plane :=
  {p | (∃ i : Fin (n + 1), a ≤ i.val ∧ i.val ≤ b ∧
      p = endpointVertexPoint (γ.vertices i)) ∨
    (∃ i : Fin n, a ≤ i.val ∧ i.val < b ∧
      p ∈ segment ℝ (endpointVertexPoint (γ.vertices i.castSucc))
        (endpointVertexPoint (γ.vertices i.succ)))}

def endpointWalkTrace {v : Vertex} {n : ℕ} (γ : SAW v n) : Set Plane :=
  endpointWalkSection γ 0 n

/-- An actual simple lattice cycle, not an arbitrary Jordan curve or a named
supply rail.  Its straight-line realization is exactly the boundary of its
Jordan disk.  The four-vertex lower bound is automatic for simple square-lattice
cycles and rules out degenerate backtracking descriptions. -/
structure EndpointLatticeCircle where
  disk : JordanDisk
  length : ℕ
  length_ge_four : 4 ≤ length
  vertex : Fin length → Vertex
  vertex_injective : Function.Injective vertex
  adjacent : ∀ i : Fin length,
    latticeAdj (vertex i) (vertex (cycleNext length (by omega) i))
  trace_eq_boundary :
    {p | ∃ i : Fin length,
      p ∈ segment ℝ (endpointVertexPoint (vertex i))
        (endpointVertexPoint (vertex (cycleNext length (by omega) i)))} = disk.boundary

/-- Every edge of the actual cycle is open. -/
def EndpointLatticeCircle.isOpen (C : EndpointLatticeCircle) (ω : Environment) : Prop :=
  ∀ i : Fin C.length,
    ω (edgeOfAdjacent (C.vertex i)
      (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) i))
      (C.adjacent i)) = true

/-- Opposite components of the complement of the cycle: one point is strictly
inside the Jordan disk and the other strictly outside its closed disk. -/
def endpointOppositeSides (D : JordanDisk) (p q : Plane) : Prop :=
  (p ∈ D.openDisk ∧ q ∉ D.closedDisk) ∨
  (q ∈ D.openDisk ∧ p ∉ D.closedDisk)

/-- A maximal connected contact subpath indexed by its first and last lattice
vertices.  It includes singleton contacts (`a = b`).  Its entire polygonal
section lies on the circle, and the preceding and following vertices lie on
opposite sides.  Those vertices exist because the walk endpoints avoid the
circle.  Every point of every contact is accounted for separately by
`endpointAtMostTwoCrossings`. -/
def endpointTrueCrossing {v : Vertex} {n : ℕ} (D : JordanDisk)
    (γ : SAW v n) (a b : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b < n ∧
  endpointWalkSection γ a b ⊆ D.boundary ∧
  ∃ i j : Fin (n + 1), i.val + 1 = a ∧ j.val = b + 1 ∧
    endpointOppositeSides D (endpointVertexPoint (γ.vertices i))
      (endpointVertexPoint (γ.vertices j))

/-- The *whole continuous* walk-circle intersection is exactly a union of at
most two pairwise disjoint genuine crossing sections.  The sections are
quantified from the walk itself: no named rail, list of chosen contact points,
or arbitrary contact predicate may stand in for the actual intersection. -/
def endpointAtMostTwoCrossings {v : Vertex} {n : ℕ} (D : JordanDisk)
    (γ : SAW v n) : Prop :=
  ∃ contacts : Finset (ℕ × ℕ), contacts.card ≤ 2 ∧
    (∀ ab ∈ contacts, endpointTrueCrossing D γ ab.1 ab.2) ∧
    (∀ ab ∈ contacts, ∀ cd ∈ contacts, ab ≠ cd →
      ab.2 < cd.1 ∨ cd.2 < ab.1) ∧
    endpointWalkTrace γ ∩ D.boundary =
      {p | ∃ ab ∈ contacts, p ∈ endpointWalkSection γ ab.1 ab.2}

/-- An actual finite open simple path from the root to some vertex of the
circle; unlike the desired conclusion, this is a genuine input connection. -/
def endpointOpenRootConnection (ω : Environment) (s : Vertex) (D : JordanDisk) : Prop :=
  ∃ m : ℕ, ∃ ρ : SAW s m, isOpenWalk ω ρ ∧
    endpointVertexPoint (ρ.vertices (Fin.last m)) ∈ D.boundary

/-- An edge is strictly external when its complete straight segment is disjoint
from the closed disk.  Edges touching the boundary are additionally protected
by `endpointChangesWithin`, unless their entire segment lies in the disk. -/
def endpointStrictlyOutside (D : JordanDisk) (e : Edge) : Prop :=
  endpointEdgeTrace e ⊆ D.closedDiskᶜ

/-- Edge-set symmetric difference is confined to whole edges contained in D.
In particular no edge crossing or touching D from the outside can change. -/
def endpointChangesWithin {s : Vertex} {n m : ℕ} (D : JordanDisk)
    (γ : SAW s n) (η : SAW s m) : Prop :=
  ∀ e : Edge, (e ∈ walkEdges γ ∧ e ∉ walkEdges η) ∨
      (e ∈ walkEdges η ∧ e ∉ walkEdges γ) → endpointEdgeTrace e ⊆ D.closedDisk

end Q23.Repair
