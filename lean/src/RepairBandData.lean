import RepairData
import RepairPlane

open Filter MeasureTheory
namespace Q23.Repair

/-- The fixed straight-line realization of a lattice vertex. -/
def latticePoint (v : Vertex) : Plane := ((v.1 : ℝ), (v.2 : ℝ))

/-- The parameters (3.1), chosen at the PREDETERMINED auxiliary size n³. -/
def diskDepth (N : ℕ) : ℕ := 7 * Nat.log 3 N + 9
def tau (N : ℕ) : ℕ := 18 * (diskDepth N + 1)
def bandCircleCount (n : ℕ) : ℕ := 22 * tau (n ^ 3) + 36
def bandRailCount (n : ℕ) : ℕ := 4 * tau (n ^ 3) + 4

/-- A band is a genuine finite square-lattice graph with its straight drawing,
not an uninterpreted collection of named curves. All its edges are actual
physical lattice edges. No claim about its supply or openness is built in. -/
structure PhysicalBand (a q : ℕ) where
  graph : FiniteMultigraph
  vertex : graph.Vertex → Vertex
  vertex_injective : Function.Injective vertex
  adjacent : ∀ e : graph.Edge, latticeAdj (vertex (graph.src e)) (vertex (graph.dst e))
  annulus : LocalAnnulusEmbedding graph
  railData : RailedAnnulus annulus a q
  vertexPoint_eq : ∀ v, annulus.drawing.vertexPoint v = latticePoint (vertex v)
  all_edges_drawn : annulus.drawing.localEdges = Set.univ
  edgeImage_eq : ∀ e : graph.Edge,
    annulus.drawing.edgeImage e =
      segment ℝ (latticePoint (vertex (graph.src e))) (latticePoint (vertex (graph.dst e)))

/-- Read a genuine physical unoriented edge. -/
def PhysicalBand.edge {a q : ℕ} (B : PhysicalBand a q) (e : B.graph.Edge) : Edge :=
  edgeOfAdjacent (B.vertex (B.graph.src e)) (B.vertex (B.graph.dst e)) (B.adjacent e)

def PhysicalBand.isOpen {a q : ℕ} (B : PhysicalBand a q) (ω : Environment) : Prop :=
  ∀ e : B.graph.Edge, ω (B.edge e) = true

/-- Corollary 4.2 at precisely the parameters used by §4.3. The OUTER DISKS
lie inside the support box with one grid unit to spare; closed annular domains
are pairwise disjoint, and each hole contains the entire geometric B(x,2). -/
def ThreeBandsAt (ω : Environment) (A : ℝ) (n : ℕ) (x : Vertex) : Prop :=
  ∃ B : Fin 3 → PhysicalBand (bandCircleCount n) (bandRailCount n),
    (∀ i, (B i).isOpen ω ∧
      geometricBox (latticePoint x) 2 ⊆ (B i).annulus.hole ∧
      (B i).annulus.outer.closedDisk ⊆
        geometricBox (latticePoint x) ((repairRadius A n : ℝ) - 1)) ∧
    ∀ i j, i ≠ j → (B i).annulus.domainsDisjoint (B j).annulus

end Q23.Repair

#print axioms Q23.Repair.PhysicalBand
