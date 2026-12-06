import RepairCombingCutNestedSeamOrder
import Schoenflies.Graph.CycleJordan

open Set Schoenflies
open scoped Graph
namespace Q23.Repair

/-- Disjoint labelled supports of two true embedded edge families give
disjoint actual carriers. This is the geometric compatibility needed
to turn a maximal collection of hybrid supports into disjoint seams. -/
theorem drawn_edge_carriers_disjoint_of_incident_vertices_disjoint
    {β : Type*} {G : Graph Schoenflies.Plane β} {a : β → ℝ → Schoenflies.Plane}
    (h : Graph.IsDrawing G a) (L K : List β)
    (le : ∀ b ∈ L, b ∈ E(G)) (ke : ∀ b ∈ K, b ∈ E(G))
    (hv : Disjoint (G.coveredVertices L) (G.coveredVertices K)) :
    Disjoint (Graph.edgesCover a L) (Graph.edgesCover a K) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨e,he,hpe⟩ := Graph.mem_edgesCover_iff.mp hp
  obtain ⟨f,hf,hpf⟩ := Graph.mem_edgesCover_iff.mp hq
  by_cases ef : e = f
  · subst f
    have inc := (h.edge_param (le _ he)).2.2.inc_left
    exact disjoint_left.mp hv (Graph.mem_coveredVertices he inc) (Graph.mem_coveredVertices hf inc)
  · obtain ⟨_,ie,if'⟩ := h.edge_inter (le e he) (ke f hf) ef hpe hpf
    exact disjoint_left.mp hv (Graph.mem_coveredVertices he ie) (Graph.mem_coveredVertices hf if')

end Q23.Repair
#print axioms Q23.Repair.drawn_edge_carriers_disjoint_of_incident_vertices_disjoint
