import RepairCombedProtectedEmbeddingSpec
import RepairCombedProtectedGraphSpec

open Set
namespace Q23.Repair
section
variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}
variable {C : CombedBandChoice ω A n v P e}
variable (K : CombedProtectedGraph C)

/-- The drawing is identified one original vertex and physical bond at a
time. Local edges have actual unit segments; nonlocal labelled ones miss
the open band, but may touch its boundary. -/
structure CombedProtectedTraceGeometry (D : CombedProtectedGeometry C K.G) : Prop where
  realizes : ∀ x, D.ann.drawing.vertexPoint x = K.realizes x
  region : D.ann.closedRegion = C.B.annulus.closedRegion
  local_edge : ∀ f ∈ D.ann.drawing.localEdges,
    ∃ g : Edge, K.encoding.label f = some g ∧
      D.ann.drawing.edgeImage f = endpointEdgeTrace g
  nonlocal_edge : ∀ f ∉ D.ann.drawing.localEdges, ∀ g : Edge, K.encoding.label f = some g →
    Disjoint (endpointEdgeTrace g) D.ann.openRegion

def CombedProtectedJoinSupport : Prop :=
  ∀ (s : GraphCycle K.G), TerminalCycle K.G K.encoding.terminals s →
    ∀ W : K.encoding.Recovered s,
      (∀ f ∈ repairWalkDiff P.2 W.walk, f ∈ innerEdges (protectedBox A n e)) ∧
      defectEdges ω W.walk.2 ⊆ defectEdges ω P.2

def CombedProtectedJoinTrace (D : CombedProtectedGeometry C K.G) : Prop :=
  ∀ (s : GraphCycle K.G) (W : K.encoding.Recovered s) b hfit,
    endpointWalkTrace W.walk.2 ∩ C.B.railData.toWeakRailedAnnulus.trimOpen b hfit =
      D.ann.drawing.cycleImage s ∩ D.rails.toWeakRailedAnnulus.trimOpen b hfit

/-- Exact original protected-builder output assembled from the finite
encoding and recovered walk, with support and trim readout separated. -/
theorem combedProtectedInput_from_join_stages (D : CombedProtectedGeometry C K.G)
    (geom : CombedProtectedTraceGeometry K D)
    (recover : ∀ s : GraphCycle K.G, TerminalCycle K.G K.encoding.terminals s →
      Nonempty (K.encoding.Recovered s))
    (support : CombedProtectedJoinSupport K) (trace : CombedProtectedJoinTrace K D) :
    Nonempty (CombedProtectedInput C) := by
  obtain ⟨hbudget, hter, hinit⟩ := combed_graph_initial_bound K
  refine ⟨⟨K.G,D.ann,D.rails,K.encoding.terminals,hbudget,hter,?_,hinit,D.trim_eq,D.rail_eq,?_⟩⟩
  · intro t ht
    rw [geom.realizes,geom.region]
    exact K.terminal_outside t ht
  · intro s hs
    obtain ⟨W⟩ := recover s hs
    obtain ⟨hEd,hDef⟩ := support s hs W
    exact ⟨W.walk,W.finish,hEd,hDef,trace s W⟩

end
end Q23.Repair
#print axioms Q23.Repair.combedProtectedInput_from_join_stages
