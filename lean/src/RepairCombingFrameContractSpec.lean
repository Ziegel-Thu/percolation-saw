import RepairCombingSwitchFrame
import RepairCombingCutAnnularNormalizationAugmented

namespace Q23.Repair.CombingSwitch

open Set

section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}

/-- A finite contraction of the specified original frame.  The image of S
is a quotient cycle; each quotient edge is linked to original paths and all
segment/exterior support equations use physical vertices and edge identities.
There is no drawing on the quotient and no switched or lifted cycle here. -/
structure ContractedFrame (F : Frame R b hroom S selected) (T : Set G.Vertex) where
  graph : FiniteMultigraph
  model : PathExpansion G graph
  source : GraphCycle graph
  terminals : Set graph.Vertex
  source_terminal : TerminalCycle graph terminals source
  source_vertices : model.vertices source = S.vertexSet
  source_edges : model.edges source = S.edgeSet
  terminal_forward : ∀ t ∈ T, ∃ x ∈ terminals, (model.branchPath x).vertexSet = {t}
  terminal_backward : ∀ x ∈ terminals, ∃ t ∈ T, (model.branchPath x).vertexSet = {t}
  grid : Grid43Subdivision graph
  grid_vertices : source.vertexSet ∩ grid.vertices = grid.columnVertices
  grid_edges : source.edgeSet ∩ grid.edges = grid.columnEdges
  grid_no_terminals : Disjoint terminals grid.vertices
  branch_cases : ∀ x, (model.branchPath x).length = 0 ∨
    ∃ n, model.branchPath x = F.contact n
  segment_route_vertices : ∀ seg,
    (⋃ f ∈ (grid.segment seg).edgeSet, (model.route f).vertexSet) =
      (F.segment seg).vertexSet
  segment_route_edges : ∀ seg,
    (⋃ f ∈ (grid.segment seg).edgeSet, (model.route f).edgeSet) =
      (F.segment seg).edgeSet
  exterior_route_vertices :
    (⋃ f ∈ source.edgeSet \ grid.edges, (model.route f).vertexSet) = F.exteriorVertices
  exterior_route_edges :
    (⋃ f ∈ source.edgeSet \ grid.edges, (model.route f).edgeSet) = F.exteriorEdges

/-- Physical edges removed by the contraction.  Distinct retained edges are
never identified, even if their endpoint pairs become equal. -/
def contactEdges (F : Frame R b hroom S selected) : Set G.Edge :=
  ⋃ n, (F.contact n).edgeSet

/-- Every one of the manuscript's twelve contacts is a closed-edge run
of the original source, including the singleton runs. Conversely every
positive-length run is a contact. Seam order is the original cyclic order. -/
structure FrameContactRuns (F : Frame R b hroom S selected) where
  runs : ClosedEdgeBranchPartition (contactEdges F) S
  order : PendantGraphInput.SpliceOrder runs
  contact_at : ∀ n, ∃ i, (runs.branch i).vertexSet = (F.contact n).vertexSet ∧
    (runs.branch i).edgeSet = (F.contact n).edgeSet
  positive_contact : ∀ i, 0 < (runs.branch i).length → ∃ n,
    (runs.branch i).vertexSet = (F.contact n).vertexSet ∧
    (runs.branch i).edgeSet = (F.contact n).edgeSet

/-- Physical quotient, before any grid or terminal data is installed.  It
retains original edge identities and preserves the source's original order. -/
structure FramePhysicalQuotient (F : Frame R b hroom S selected) where
  graph : FiniteMultigraph
  model : PathExpansion G graph
  q : G.Vertex → graph.Vertex
  edgeLabel : graph.Edge ↪ G.Edge
  edge_survives : ∀ e, e ∈ Set.range edgeLabel ↔ e ∉ contactEdges F ∧ G.src e ≠ G.dst e
  src_label : ∀ e, q (G.src (edgeLabel e)) = graph.src e
  dst_label : ∀ e, q (G.dst (edgeLabel e)) = graph.dst e
  fiber_exact : ∀ x, q ⁻¹' {x} = (model.branchPath x).vertexSet
  contact_quotient : ∀ n, ∃ x, (model.branchPath x).vertexSet = (F.contact n).vertexSet
  branch_cases : ∀ x, (model.branchPath x).length = 0 ∨
    ∃ n, model.branchPath x = F.contact n
  route_vertices : ∀ e, (model.route e).vertexSet = {G.src (edgeLabel e), G.dst (edgeLabel e)}
  route_edges : ∀ e, (model.route e).edgeSet = {edgeLabel e}
  source : GraphCycle graph
  source_vertex_iff : ∀ v, q v ∈ source.vertexSet ↔ v ∈ S.vertexSet
  source_edge_iff : ∀ e, e ∈ source.edgeSet ↔ edgeLabel e ∈ S.edgeSet
  source_vertices : model.vertices source = S.vertexSet
  source_edges : model.edges source = S.edgeSet

/-- The original seventeen paths, with exactly their original endpoints and
edge labels, give the 4×3 subdivision.  The eight horizontal interiors are not
used by the source, and the route residual is exactly the physical exterior. -/
structure FrameGridImage (F : Frame R b hroom S selected) (Q : FramePhysicalQuotient F) where
  grid : Grid43Subdivision Q.graph
  grid_vertices : Q.source.vertexSet ∩ grid.vertices = grid.columnVertices
  grid_edges : Q.source.edgeSet ∩ grid.edges = grid.columnEdges
  grid_representatives : ∀ x ∈ grid.vertices, ∃ v ∈ F.vertices, Q.q v = x
  segment_route_vertices : ∀ seg,
    (⋃ f ∈ (grid.segment seg).edgeSet, (Q.model.route f).vertexSet) = (F.segment seg).vertexSet
  segment_route_edges : ∀ seg,
    (⋃ f ∈ (grid.segment seg).edgeSet, (Q.model.route f).edgeSet) = (F.segment seg).edgeSet
  exterior_route_vertices :
    (⋃ f ∈ Q.source.edgeSet \ grid.edges, (Q.model.route f).vertexSet) = F.exteriorVertices
  exterior_route_edges :
    (⋃ f ∈ Q.source.edgeSet \ grid.edges, (Q.model.route f).edgeSet) = F.exteriorEdges

/-- Terminals are unchanged singleton fibers, with none in the original frame. -/
structure FrameTerminalImage (F : Frame R b hroom S selected) (Q : FramePhysicalQuotient F)
    (I : FrameGridImage F Q) (T : Set G.Vertex) where
  terminals : Set Q.graph.Vertex
  source_terminal : TerminalCycle Q.graph terminals Q.source
  terminal_forward : ∀ t ∈ T, ∃ x ∈ terminals, (Q.model.branchPath x).vertexSet = {t}
  terminal_backward : ∀ x ∈ terminals, ∃ t ∈ T, (Q.model.branchPath x).vertexSet = {t}
  grid_no_terminals : Disjoint terminals I.grid.vertices

/-- Composition gate for manuscript 343–353.  None of the stage assumptions
contains a proof of the contracted-frame goal, a switched cycle, or topology. -/
theorem contract_frame_of_stages
    (F : Frame R b hroom S selected) (T : Set G.Vertex)
    (hS : TerminalCycle G T S) (hTframe : Disjoint T F.vertices)
    (runs : Nonempty (FrameContactRuns F))
    (quotient : FrameContactRuns F → Nonempty (FramePhysicalQuotient F))
    (subdivision : ∀ Q : FramePhysicalQuotient F, Nonempty (FrameGridImage F Q))
    (terminals : ∀ (Q : FramePhysicalQuotient F) (I : FrameGridImage F Q),
      TerminalCycle G T S → Disjoint T F.vertices → Nonempty (FrameTerminalImage F Q I T)) :
    Nonempty (ContractedFrame F T) := by
  obtain ⟨B⟩ := runs
  obtain ⟨Q⟩ := quotient B
  obtain ⟨I⟩ := subdivision Q
  obtain ⟨U⟩ := terminals Q I hS hTframe
  exact ⟨{
    graph := Q.graph
    model := Q.model
    source := Q.source
    terminals := U.terminals
    source_terminal := U.source_terminal
    source_vertices := Q.source_vertices
    source_edges := Q.source_edges
    terminal_forward := U.terminal_forward
    terminal_backward := U.terminal_backward
    grid := I.grid
    grid_vertices := I.grid_vertices
    grid_edges := I.grid_edges
    grid_no_terminals := U.grid_no_terminals
    branch_cases := Q.branch_cases
    segment_route_vertices := I.segment_route_vertices
    segment_route_edges := I.segment_route_edges
    exterior_route_vertices := I.exterior_route_vertices
    exterior_route_edges := I.exterior_route_edges }⟩

end
end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.contract_frame_of_stages
