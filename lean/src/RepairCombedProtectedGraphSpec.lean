import RepairCombedDiskSupport
import RepairCombedProtectedRecoverSpec
import HardCounting

open Set
namespace Q23.Repair

abbrev protectedBox (A : ℝ) (n : ℕ) (e : Edge) := box (edgeAnchor e) (repairRadius A n : ℝ)

def protectedWalkBond {v : Vertex} (P : RepairWalk v) (k : Fin P.1) : Edge :=
  edgeOfAdjacent (P.2.vertices k.castSucc) (P.2.vertices k.succ) (P.2.adjacent k)

abbrev ExteriorWalkStep {v : Vertex} (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) :=
  {k : Fin P.1 // protectedWalkBond P k ∉ innerEdges (protectedBox A n e)}

structure CombedProtectedGraph {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
    {P : RepairWalk v} {e : Edge} (C : CombedBandChoice ω A n v P e) where
  G : FiniteMultigraph
  encoding : ProtectedCycleEncoding G v (P.2.vertices (Fin.last P.1))
  budget : G.vertexCount ≤ 2 * P.1 + boxBudgetSize A n + 2
  initial : ∃ s : GraphCycle G, TerminalCycle G encoding.terminals s
  mid : ExteriorWalkStep A n P e ↪ G.Vertex
  mid_terminal : ∀ k, mid k ∉ encoding.physical
  mid_ne_ghost : ∀ k, mid k ≠ encoding.ghost
  terminals_exact : encoding.terminals = insert encoding.ghost (range mid)
  mid_label : ∀ k, encoding.label (encoding.paid (mid k) (mid_terminal k)) = some (protectedWalkBond P k)
  mid_owner_point : ∀ k, encoding.point (mid k) = P.2.vertices k.val.castSucc
  ordinary : Set G.Edge
  ordinary_exact : ∀ f, f ∈ ordinary ↔ G.src f ∈ encoding.physical ∧ G.dst f ∈ encoding.physical
  ordinary_label : ∀ f ∈ ordinary, ∃ g, encoding.label f = some g
  ordinary_label_inj : ∀ f ∈ ordinary, ∀ g ∈ ordinary, encoding.label f = encoding.label g → f = g
  ordinary_source : ∀ f ∈ ordinary, ∀ g, encoding.label f = some g →
    (g ∈ walkEdges P.2 ∨ ω g = true) ∧ g ∈ innerEdges (protectedBox A n e)
  all_open_inner : ∀ g ∈ innerEdges (protectedBox A n e), ω g = true →
    ∃ f ∈ ordinary, encoding.label f = some g
  paid_source : ∀ f g, encoding.label f = some g →
    g ∈ walkEdges P.2 ∨ (g ∈ innerEdges (protectedBox A n e) ∧ ω g = true)
  physical_complete : ∀ w ∈ protectedBox A n e ∪ range P.2.vertices,
    ∃ x ∈ encoding.physical, encoding.point x = w
  realizes : G.Vertex → Plane
  realizes_injective : Function.Injective realizes
  physical_realizes : ∀ x ∈ encoding.physical, realizes x = latticePoint (encoding.point x)
  mid_realizes : ∀ k, realizes (mid k) =
    midpoint ℝ (latticePoint (P.2.vertices k.val.castSucc)) (latticePoint (P.2.vertices k.val.succ))
  terminal_owner_outside : ∀ x ∈ encoding.terminals,
    latticePoint (encoding.point x) ∉ C.B.annulus.closedRegion
  terminal_outside : ∀ x ∈ encoding.terminals, realizes x ∉ C.B.annulus.closedRegion
  nonordinary_outside : ∀ f ∉ ordinary,
    realizes (G.src f) ∉ C.B.annulus.openRegion ∧ realizes (G.dst f) ∉ C.B.annulus.openRegion

theorem combed_graph_initial_bound {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
    {P : RepairWalk v} {e : Edge} {C : CombedBandChoice ω A n v P e}
    (K : CombedProtectedGraph C) :
    K.G.vertexCount ≤ n^3 ∧ K.encoding.terminals.Nonempty ∧
    ∃ s : GraphCycle K.G, TerminalCycle K.G K.encoding.terminals s := by
  exact ⟨K.budget.trans C.vertexBudget,⟨K.encoding.ghost,K.encoding.ghost_not_physical⟩,K.initial⟩

end Q23.Repair

#print axioms Q23.Repair.combed_graph_initial_bound
