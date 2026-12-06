-- Definition-only adaptation of ../lean/src/Q23PlaneDefs.lean.
-- Source SHA256: recorded in streams/repair/outbox/geometry/legacy-inspected.sha256.
import Q23Imports

/-!
# Finite multigraphs with local planar geometry

The ambient graph is abstract and may have parallel edges and loops.  Only the
selected edges in `LocalDrawing` are drawn: nothing asks the exterior graph to
be planar.  A local loop is a Jordan arc with its two ends identified, not an
injective map of the closed interval.  All images below include vertices, so an
isolated contact is not lost when one clips to a region.
-/

noncomputable section

open Set

namespace Q23.Repair

/-- A finite, undirected multigraph, with distinct edge identities; loops are allowed. -/
structure FiniteMultigraph where
  vertexCount : ℕ
  edgeCount : ℕ
  src : Fin edgeCount → Fin vertexCount
  dst : Fin edgeCount → Fin vertexCount

def FiniteMultigraph.Vertex (G : FiniteMultigraph) := Fin G.vertexCount
def FiniteMultigraph.Edge (G : FiniteMultigraph) := Fin G.edgeCount

def FiniteMultigraph.Incident (G : FiniteMultigraph) (e : G.Edge)
    (u v : G.Vertex) : Prop :=
  (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

def FiniteMultigraph.IncidentAt (G : FiniteMultigraph) (e : G.Edge)
    (v : G.Vertex) : Prop := G.src e = v ∨ G.dst e = v

/-- An undirected simple path, including the zero-edge path. -/
structure GraphPath (G : FiniteMultigraph) where
  length : ℕ
  vertex : Fin (length + 1) → G.Vertex
  edge : Fin length → G.Edge
  vertex_injective : Function.Injective vertex
  incidence : ∀ i : Fin length,
    G.Incident (edge i) (vertex i.castSucc) (vertex i.succ)

def GraphPath.start {G : FiniteMultigraph} (p : GraphPath G) : G.Vertex := p.vertex 0
def GraphPath.finish {G : FiniteMultigraph} (p : GraphPath G) : G.Vertex :=
  p.vertex (Fin.last p.length)
def GraphPath.vertexSet {G : FiniteMultigraph} (p : GraphPath G) : Set G.Vertex :=
  Set.range p.vertex
def GraphPath.edgeSet {G : FiniteMultigraph} (p : GraphPath G) : Set G.Edge :=
  Set.range p.edge

/-- Successor modulo a nonzero cycle length. -/
def cycleNext (n : ℕ) (positive : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ positive⟩

/-- Simple cycle, including a two-edge cycle of distinct parallel edges, but not a loop. -/
structure GraphCycle (G : FiniteMultigraph) where
  length : ℕ
  length_ge_two : 2 ≤ length
  vertex : Fin length → G.Vertex
  edge : Fin length → G.Edge
  vertex_injective : Function.Injective vertex
  edge_injective : Function.Injective edge
  incidence : ∀ i : Fin length,
    G.Incident (edge i) (vertex i)
      (vertex (cycleNext length (by omega) i))

def GraphCycle.vertexSet {G : FiniteMultigraph} (c : GraphCycle G) : Set G.Vertex :=
  Set.range c.vertex
def GraphCycle.edgeSet {G : FiniteMultigraph} (c : GraphCycle G) : Set G.Edge :=
  Set.range c.edge

/-- Uniqueness is equality of edge sets, not of vertex sets. -/
def TerminalCycle (G : FiniteMultigraph) (T : Set G.Vertex) (c : GraphCycle G) : Prop :=
  T ⊆ c.vertexSet

def UniqueSpanningCycle (G : FiniteMultigraph) (T : Set G.Vertex)
    (c : GraphCycle G) : Prop :=
  TerminalCycle G T c ∧ c.vertexSet = Set.univ ∧
    ∀ other : GraphCycle G, TerminalCycle G T other → other.edgeSet = c.edgeSet

abbrev Plane := ℝ × ℝ

def unitClosedDisk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
def unitOpenDisk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 < 1}
def unitCircle : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- A genuine parameterized Jordan disk, not an abstract Jordan predicate.
Compactness of the source and Hausdorffness of the plane make this map a
topological embedding. -/
structure JordanDisk where
  map : unitClosedDisk → Plane
  continuous : Continuous map
  injective : Function.Injective map

def JordanDisk.closedDisk (D : JordanDisk) : Set Plane := Set.range D.map

def JordanDisk.openDisk (D : JordanDisk) : Set Plane :=
  D.map '' {p : unitClosedDisk | p.val ∈ unitOpenDisk}

def JordanDisk.boundary (D : JordanDisk) : Set Plane :=
  D.map '' {p : unitClosedDisk | p.val ∈ unitCircle}

abbrev UnitInterval := Set.Icc (0 : ℝ) 1

def intervalZero : UnitInterval := ⟨0, by norm_num⟩
def intervalOne : UnitInterval := ⟨1, by norm_num⟩

/-- A real partial drawing. Each selected edge is a continuous simple arc,
with coincident endpoints permitted precisely for a graph loop. Intersections
of distinct edges occur only at common endpoints and edge interiors contain no
vertices (including endpoints of other edges). -/
structure LocalDrawing (G : FiniteMultigraph) where
  vertexPoint : G.Vertex → Plane
  vertex_injective : Function.Injective vertexPoint
  localEdges : Set G.Edge
  edgeArc : (e : G.Edge) → e ∈ localEdges → UnitInterval → Plane
  arc_continuous : ∀ e h, Continuous (edgeArc e h)
  arc_start : ∀ e h, edgeArc e h intervalZero = vertexPoint (G.src e)
  arc_end : ∀ e h, edgeArc e h intervalOne = vertexPoint (G.dst e)
  arc_simple : ∀ e h t u, edgeArc e h t = edgeArc e h u →
    t = u ∨ (((t = intervalZero ∧ u = intervalOne) ∨
      (t = intervalOne ∧ u = intervalZero)) ∧ G.src e = G.dst e)
  arc_avoids_vertices : ∀ e h t, t ≠ intervalZero → t ≠ intervalOne →
    ∀ v, edgeArc e h t ≠ vertexPoint v
  arcs_intersect_at_ends : ∀ e f he hf, e ≠ f → ∀ t u,
    edgeArc e he t = edgeArc f hf u →
      (t = intervalZero ∨ t = intervalOne) ∧
      (u = intervalZero ∨ u = intervalOne)

/-- Empty for an undrawn edge; proof irrelevance makes the union unambiguous. -/
def LocalDrawing.edgeImage {G : FiniteMultigraph} (d : LocalDrawing G)
    (e : G.Edge) : Set Plane := ⋃ h : e ∈ d.localEdges, Set.range (d.edgeArc e h)

/-- Real geometric realization; the explicit vertex term retains isolated vertices. -/
def LocalDrawing.graphImage {G : FiniteMultigraph} (d : LocalDrawing G)
    (vertices : Set G.Vertex) (edges : Set G.Edge) : Set Plane :=
  d.vertexPoint '' vertices ∪ ⋃ e ∈ edges, d.edgeImage e

def LocalDrawing.pathImage {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) : Set Plane := d.graphImage p.vertexSet p.edgeSet

def LocalDrawing.pathInterior {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) : Set Plane :=
  d.pathImage p \ {d.vertexPoint p.start, d.vertexPoint p.finish}

def LocalDrawing.cycleImage {G : FiniteMultigraph} (d : LocalDrawing G)
    (c : GraphCycle G) : Set Plane := d.graphImage c.vertexSet c.edgeSet

/-- A closed-disk local drawing with full incidence at every strictly interior
vertex. No assumption is placed on drawing or planarity of exterior edges. -/
structure LocalDiskEmbedding (G : FiniteMultigraph) where
  disk : JordanDisk
  drawing : LocalDrawing G
  edges_in_disk : ∀ e ∈ drawing.localEdges, drawing.edgeImage e ⊆ disk.closedDisk
  interior_complete : ∀ v, drawing.vertexPoint v ∈ disk.openDisk →
    ∀ e, G.IncidentAt e v → e ∈ drawing.localEdges

def closedAnnulus (outer inner : JordanDisk) : Set Plane := outer.closedDisk \ inner.openDisk
def openAnnulus (outer inner : JordanDisk) : Set Plane := outer.openDisk \ inner.closedDisk

/-- A local annular drawing; the closed inner disk lies strictly inside the
outer one. Edges outside the annulus need not be drawn or planar. -/
structure LocalAnnulusEmbedding (G : FiniteMultigraph) where
  outer : JordanDisk
  inner : JordanDisk
  inner_inside : inner.closedDisk ⊆ outer.openDisk
  drawing : LocalDrawing G
  edges_in_annulus : ∀ e ∈ drawing.localEdges,
    drawing.edgeImage e ⊆ closedAnnulus outer inner
  interior_complete : ∀ v, drawing.vertexPoint v ∈ openAnnulus outer inner →
    ∀ e, G.IncidentAt e v → e ∈ drawing.localEdges

/-- The cycle is an actual graph cycle whose complete drawing is a Jordan boundary. -/
structure EmbeddedJordanCycle {G : FiniteMultigraph} (d : LocalDrawing G) where
  cycle : GraphCycle G
  disk : JordanDisk
  edges_local : cycle.edgeSet ⊆ d.localEdges
  image_eq_boundary : d.cycleImage cycle = disk.boundary

/-- Indices increase from the innermost circle to the outermost. -/
structure NestedJordanCycles {G : FiniteMultigraph}
    (D : LocalDiskEmbedding G) (n : ℕ) where
  circle : Fin n → EmbeddedJordanCycle D.drawing
  disks_in_disk : ∀ i, (circle i).disk.closedDisk ⊆ D.disk.closedDisk
  nesting : ∀ i j, i.val < j.val →
    (circle i).disk.closedDisk ⊆ (circle j).disk.openDisk
  vertices_disjoint : ∀ i j, i ≠ j →
    Disjoint (circle i).cycle.vertexSet (circle j).cycle.vertexSet

/-- Tightness is formulated using actual locally drawn paths and Jordan cycles.
The family is indexed from inside to outside. -/
def TightCycles {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) : Prop :=
  (∀ (i : Fin n), i.val = 0 → ∀ p : GraphPath G,
    p.edgeSet ⊆ D.drawing.localEdges → 0 < p.length → p.start ≠ p.finish →
    p.start ∈ (C.circle i).cycle.vertexSet →
    p.finish ∈ (C.circle i).cycle.vertexSet →
    D.drawing.pathInterior p ⊆ (C.circle i).disk.openDisk → False) ∧
  (∀ (i j : Fin n), j.val = i.val + 1 →
    ∀ c : EmbeddedJordanCycle D.drawing,
    D.drawing.cycleImage c.cycle ⊆
      (C.circle j).disk.closedDisk \ (C.circle i).disk.closedDisk →
    (C.circle i).disk.closedDisk ⊂ c.disk.closedDisk →
    c.disk.closedDisk ⊂ (C.circle j).disk.closedDisk → False)

/-- A finite family of genuinely vertex-disjoint graph paths. -/
structure PathLinkage (G : FiniteMultigraph) where
  count : ℕ
  path : Fin count → GraphPath G
  disjoint_vertices : ∀ i j, i ≠ j → Disjoint (path i).vertexSet (path j).vertexSet

/-- All geometric connected components of a given actual planar set. -/
def components (s : Set Plane) : Set (Set Plane) :=
  {c | ∃ x ∈ s, c = connectedComponentIn s x}

/-- Closures of components on a side of `obstacle` avoiding `inner`. The
components are formed in `ambient \ obstacle` itself, not supplied as an
uninterpreted family of regions. This works with shared boundary endpoints. -/
def awaySide (ambient obstacle inner : Set Plane) : Set Plane :=
  ⋃ (x : Plane) (_ : x ∈ ambient \ obstacle)
    (_ : Disjoint (connectedComponentIn (ambient \ obstacle) x) inner),
      closure (connectedComponentIn (ambient \ obstacle) x)

/-- Disk segments are connected components of the actual linkage image
intersected with the closed disk. -/
def diskSegments (linkageImage : Set Plane) (D : JordanDisk) : Set (Set Plane) :=
  components (linkageImage ∩ D.closedDisk)

/-- The i-chords of a segment are components after intersection with the
actual strict interior. -/
def diskChords (segment : Set Plane) (D : JordanDisk) : Set (Set Plane) :=
  components (segment ∩ D.openDisk)

def PathLinkage.image {G : FiniteMultigraph} (L : PathLinkage G)
    (d : LocalDrawing G) : Set Plane := ⋃ i, d.pathImage (L.path i)

/-- Proposition 2.4's three convexity conclusions, expressed via actual
connected components. Cheapness is deliberately not a field or assumption of
this predicate. The top-level theorem must establish these three clauses. -/
def ConvexLinkage {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) : Prop :=
  ∀ (inner outer : Fin n), inner.val = 0 → outer.val + 1 = n →
    ∀ W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk,
      -- No zero chord.
      W ∩ (C.circle inner).disk.openDisk = ∅ ∧
      -- At most one i-chord; when it exists it meets the preceding circle
      -- and deletion of the preceding closed disk gives exactly two components.
      (∀ i : Fin n, 0 < i.val →
        (diskChords W (C.circle i).disk).Subsingleton ∧
        ∀ X ∈ diskChords W (C.circle i).disk,
          ∀ j : Fin n, j.val + 1 = i.val →
            (W ∩ (C.circle j).disk.boundary).Nonempty ∧
            ∃ Y Z : Set Plane, Y ≠ Z ∧
              components (X \ (C.circle j).disk.closedDisk) = {Y, Z}) ∧
      -- If the eccentricity is not the outside index, there is another
      -- segment on the side away from the innermost disk, with level h+1.
      (∀ h : Fin n, h.val < outer.val →
        (W ∩ (C.circle h).disk.boundary).Nonempty →
        (∀ k : Fin n, k.val < h.val →
          W ∩ (C.circle k).disk.boundary = ∅) →
        ∃ W' ∈ diskSegments (L.image D.drawing) (C.circle outer).disk,
          W' ≠ W ∧
          W' ⊆ awaySide (C.circle outer).disk.closedDisk W
              (C.circle inner).disk.openDisk ∧
          ∃ next : Fin n, next.val = h.val + 1 ∧
            (W' ∩ (C.circle next).disk.boundary).Nonempty ∧
            ∀ k : Fin n, k.val < next.val →
              W' ∩ (C.circle k).disk.boundary = ∅)

/-- Contact vertices count isolated contacts as well as contacts along edges. -/
def pathCycleVertices {G : FiniteMultigraph} (p : GraphPath G)
    (c : GraphCycle G) : Set G.Vertex := p.vertexSet ∩ c.vertexSet

/-- Input data and only the preparation properties of Lemma 2.5.  Leg levels
are zero-based: `level.val = 0` means the first/innermost circle.  Ordinary
sides are computed from components of the disk minus the actual leg image;
no laminarity, depth or three-branch conclusion is assumed. -/
structure DryWell {G : FiniteMultigraph} (D : LocalDiskEmbedding G)
    (T : Set G.Vertex) (w : ℕ) where
  w_positive : 0 < w
  spanning : GraphCycle G
  unique_spanning : UniqueSpanningCycle G T spanning
  terminals_nonempty : T.Nonempty
  terminals_outside : ∀ v ∈ T, D.drawing.vertexPoint v ∉ D.disk.closedDisk
  cycles : NestedJordanCycles D w
  cycles_strictly_inside : ∀ i, (cycles.circle i).disk.closedDisk ⊆ D.disk.openDisk
  legCount : ℕ
  at_least_two_legs : 2 ≤ legCount
  leg : Fin legCount → GraphPath G
  level : Fin legCount → Fin w
  leg_nontrivial : ∀ i, 0 < (leg i).length
  leg_edges_in_spanning : ∀ i, (leg i).edgeSet ⊆ spanning.edgeSet
  leg_edges_local : ∀ i, (leg i).edgeSet ⊆ D.drawing.localEdges
  leg_start_on_boundary : ∀ i, D.drawing.vertexPoint (leg i).start ∈ D.disk.boundary
  leg_finish_on_boundary : ∀ i, D.drawing.vertexPoint (leg i).finish ∈ D.disk.boundary
  leg_interior_inside : ∀ i, D.drawing.pathInterior (leg i) ⊆ D.disk.openDisk
  legs_internally_disjoint : ∀ i j, i ≠ j →
    Disjoint (D.drawing.pathInterior (leg i)) (D.drawing.pathInterior (leg j))
  circle_vertices_covered : ∀ k v, v ∈ (cycles.circle k).cycle.vertexSet →
    ∃ i, v ∈ (leg i).vertexSet
  circle_edges_unused : ∀ k, Disjoint (cycles.circle k).cycle.edgeSet spanning.edgeSet
  no_inner_contact : ∀ i k, k.val < (level i).val →
    pathCycleVertices (leg i) (cycles.circle k).cycle = ∅
  top_contact : ∀ i, (pathCycleVertices (leg i) (cycles.circle (level i)).cycle).ncard = 1
  outer_contacts : ∀ i k, (level i).val < k.val →
    (pathCycleVertices (leg i) (cycles.circle k).cycle).ncard = 2
  successor : ∀ i, (level i).val + 1 < w →
    ∃ j, j ≠ i ∧
      D.drawing.pathImage (leg j) ⊆
        awaySide D.disk.closedDisk (D.drawing.pathImage (leg i))
          (cycles.circle ⟨0, w_positive⟩).disk.openDisk ∧
      ∃ k : Fin w, k.val = (level i).val + 1 ∧
        (pathCycleVertices (leg j) (cycles.circle k).cycle).Nonempty

/-- The ordinary closed side of a dry-well leg, explicitly defined from
connected components. -/
def DryWell.ordinarySide {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) : Set Plane :=
  awaySide D.disk.closedDisk (D.drawing.pathImage (W.leg i))
    (W.cycles.circle ⟨0, W.w_positive⟩).disk.openDisk

/-- The generalized boundary-contact form used in Lemma 3.2. A rail's
intersection with *every* circle, including a boundary circle, is a nonempty
connected geometric set and may be a nontrivial path. Circles are numbered
outside to inside and each rail is oriented from outside to inside. -/
structure WeakRailedAnnulus {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (a s : ℕ) where
  circles_at_least_two : 2 ≤ a
  circle : Fin a → EmbeddedJordanCycle A.drawing
  outer_boundary : ∀ i, i.val = 0 → (circle i).disk.closedDisk = A.outer.closedDisk
  inner_boundary : ∀ i, i.val + 1 = a → (circle i).disk.closedDisk = A.inner.closedDisk
  nested : ∀ i j, i.val < j.val →
    (circle j).disk.closedDisk ⊆ (circle i).disk.openDisk
  circle_vertices_disjoint : ∀ i j, i ≠ j →
    Disjoint (circle i).cycle.vertexSet (circle j).cycle.vertexSet
  circles_in_annulus : ∀ i, A.drawing.cycleImage (circle i).cycle ⊆
    closedAnnulus A.outer A.inner
  rail : Fin s → GraphPath G
  rail_nontrivial : ∀ j, 0 < (rail j).length
  rail_edges_local : ∀ j, (rail j).edgeSet ⊆ A.drawing.localEdges
  rail_in_annulus : ∀ j, A.drawing.pathImage (rail j) ⊆ closedAnnulus A.outer A.inner
  rails_disjoint : ∀ i j, i ≠ j → Disjoint (rail i).vertexSet (rail j).vertexSet
  start_on_outer : ∀ j, A.drawing.vertexPoint (rail j).start ∈ A.outer.boundary
  finish_on_inner : ∀ j, A.drawing.vertexPoint (rail j).finish ∈ A.inner.boundary
  circle_rail_connected : ∀ i j,
    IsConnected (A.drawing.cycleImage (circle i).cycle ∩ A.drawing.pathImage (rail j))
  circles_met_in_order : ∀ j, ∃ position : Fin a → Fin ((rail j).length + 1),
    (∀ i, (rail j).vertex (position i) ∈ (circle i).cycle.vertexSet) ∧
    ∀ i k, i.val < k.val → (position i).val < (position k).val

/-- Definition 3.1: the outer and inner boundary circles are met only at the
respective endpoints. `WeakRailedAnnulus` drops just this restriction for the
non-singleton boundary-contact case explicitly permitted by Lemma 3.2. -/
structure RailedAnnulus {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (a s : ℕ) extends WeakRailedAnnulus A a s where
  outer_contact_endpoint : ∀ i j, i.val = 0 →
    A.drawing.cycleImage (circle i).cycle ∩ A.drawing.pathImage (rail j) =
      {A.drawing.vertexPoint (rail j).start}
  inner_contact_endpoint : ∀ i j, i.val + 1 = a →
    A.drawing.cycleImage (circle i).cycle ∩ A.drawing.pathImage (rail j) =
      {A.drawing.vertexPoint (rail j).finish}

/-- Continuous closed domain, open domain and hole, including boundary data. -/
def LocalAnnulusEmbedding.closedRegion {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) : Set Plane := closedAnnulus A.outer A.inner

def LocalAnnulusEmbedding.openRegion {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) : Set Plane := openAnnulus A.outer A.inner

def LocalAnnulusEmbedding.hole {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) : Set Plane := A.inner.openDisk

/-- Actual union of all circle and rail images, including their vertices. -/
def WeakRailedAnnulus.support {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : WeakRailedAnnulus A a s) : Set Plane :=
  (⋃ i, A.drawing.cycleImage (R.circle i).cycle) ∪
    (⋃ j, A.drawing.pathImage (R.rail j))

def geometricBox (x : Plane) (r : ℝ) : Set Plane :=
  {p | |p.1 - x.1| ≤ r ∧ |p.2 - x.2| ≤ r}

/-- Strictly surrounds the entire geometric closed box, not just lattice points. -/
def LocalAnnulusEmbedding.surroundsBox {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (x : Plane) (r : ℝ) : Prop :=
  geometricBox x r ⊆ A.hole

def LocalAnnulusEmbedding.domainsDisjoint {G H : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (B : LocalAnnulusEmbedding H) : Prop :=
  Disjoint A.closedRegion B.closedRegion

/-- b-layer clipping, expressed using the two actual remaining circle disks.
The index condition leaves at least two circles. -/
def WeakRailedAnnulus.trimOuterIndex {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : WeakRailedAnnulus A a s) (b : ℕ) (h : 2 * b + 2 ≤ a) : Fin a :=
  ⟨b, by omega⟩

def WeakRailedAnnulus.trimInnerIndex {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : WeakRailedAnnulus A a s) (b : ℕ) (h : 2 * b + 2 ≤ a) : Fin a :=
  ⟨a - 1 - b, by omega⟩

def WeakRailedAnnulus.trimClosed {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : WeakRailedAnnulus A a s) (b : ℕ) (h : 2 * b + 2 ≤ a) : Set Plane :=
  closedAnnulus (R.circle (R.trimOuterIndex b h)).disk (R.circle (R.trimInnerIndex b h)).disk

def WeakRailedAnnulus.trimOpen {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : WeakRailedAnnulus A a s) (b : ℕ) (h : 2 * b + 2 ≤ a) : Set Plane :=
  openAnnulus (R.circle (R.trimOuterIndex b h)).disk (R.circle (R.trimInnerIndex b h)).disk

def WeakRailedAnnulus.trimRail {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : WeakRailedAnnulus A a s) (b : ℕ) (h : 2 * b + 2 ≤ a)
    (j : Fin s) : Set Plane := A.drawing.pathImage (R.rail j) ∩ R.trimClosed b h

/-- Combing compares actual point sets in the trimmed open region; an isolated
vertex or a tangential contact therefore cannot disappear from the statement. -/
def WeakRailedAnnulus.cycleTrimOpen {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : WeakRailedAnnulus A a s) (b : ℕ) (h : 2 * b + 2 ≤ a)
    (c : GraphCycle G) : Set Plane := A.drawing.cycleImage c ∩ R.trimOpen b h

end Q23.Repair
