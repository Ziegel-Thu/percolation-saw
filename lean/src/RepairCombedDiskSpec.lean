import RepairBandData
import RepairScale
import RepairEndpoint
import RepairRootConnection
import HardInfinite
import RepairCombingAssembly

namespace Q23.Repair

/-- The actual pre-reconnection output of protected local combing. It retains
both endpoints and exterior edges but is NOT yet an open repaired path. -/
def CombedDiskData (ω : Environment) (A : ℝ) (n : ℕ) (v : Vertex)
    (P : RepairWalk v) (e : Edge) : Prop :=
  ∃ Q : RepairWalk v, ∃ C : EndpointLatticeCircle,
    C.isOpen ω ∧
    endpointVertexPoint (Q.2.vertices 0) ∉ C.disk.boundary ∧
    endpointVertexPoint (Q.2.vertices (Fin.last Q.1)) ∉ C.disk.boundary ∧
    endpointAtMostTwoCrossings C.disk Q.2 ∧
    C.disk.closedDisk ⊆ geometricBox (endpointVertexPoint (edgeAnchor e)) (repairRadius A n : ℝ) ∧
    endpointEdgeTrace e ⊆ C.disk.closedDisk ∧
    (∀ f ∈ repairWalkDiff P.2 Q,
      f ∈ innerEdges (box (edgeAnchor e) (repairRadius A n : ℝ))) ∧
    defectEdges ω Q.2 ⊆ defectEdges ω P.2

end Q23.Repair

open Set
namespace Q23.Repair

/-- The endpoint-free supplied physical band, with the actual selected bad
edge in its open hole and the precise preallocated vertex budget available. -/
structure CombedBandChoice (ω : Environment) (A : ℝ) (n : ℕ) (v : Vertex)
    (P : RepairWalk v) (e : Edge) where
  B : PhysicalBand (bandCircleCount n) (bandRailCount n)
  openBand : B.isOpen ω
  targetInside : endpointEdgeTrace e ⊆ B.annulus.hole
  outerBox : B.annulus.outer.closedDisk ⊆
    geometricBox (latticePoint (edgeAnchor e)) ((repairRadius A n : ℝ) - 1)
  startOutside : latticePoint (P.2.vertices 0) ∉ B.annulus.closedRegion
  finishOutside : latticePoint (P.2.vertices (Fin.last P.1)) ∉ B.annulus.closedRegion
  vertexBudget : 2 * P.1 + boxBudgetSize A n + 2 ≤ n ^ 3

/-- The finite protected closure and its reversible physical interpretation.
Recovery is required for *every* terminal cycle; it does not assert combing,
nor does it assert the contact conclusion about any circle. -/
structure CombedProtectedInput {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
    {P : RepairWalk v} {e : Edge} (C : CombedBandChoice ω A n v P e) where
  G : FiniteMultigraph
  ann : LocalAnnulusEmbedding G
  rails : RailedAnnulus ann (bandCircleCount n) (bandRailCount n)
  T : Set G.Vertex
  vertexCount : G.vertexCount ≤ n ^ 3
  terminals : T.Nonempty
  terminalsOutside : ∀ t ∈ T, ann.drawing.vertexPoint t ∉ ann.closedRegion
  initial : ∃ s : GraphCycle G, TerminalCycle G T s
  trim_eq : ∀ b hfit, rails.toWeakRailedAnnulus.trimOpen b hfit =
    C.B.railData.toWeakRailedAnnulus.trimOpen b hfit
  rail_eq : ∀ j, ann.drawing.pathImage (rails.rail j) =
    C.B.annulus.drawing.pathImage (C.B.railData.rail j)
  recover : ∀ s : GraphCycle G, TerminalCycle G T s →
    ∃ Q : RepairWalk v,
      Q.2.vertices (Fin.last Q.1) = P.2.vertices (Fin.last P.1) ∧
      (∀ f ∈ repairWalkDiff P.2 Q,
        f ∈ innerEdges (box (edgeAnchor e) (repairRadius A n : ℝ))) ∧
      defectEdges ω Q.2 ⊆ defectEdges ω P.2 ∧
      (∀ b hfit, endpointWalkTrace Q.2 ∩ C.B.railData.toWeakRailedAnnulus.trimOpen b hfit =
        ann.drawing.cycleImage s ∩ rails.toWeakRailedAnnulus.trimOpen b hfit)

/-- Once the genuine whole-point-set trace equality is available on the
original supplied band, read off a strict central lattice circle. This
step is independent of the protected graph encoding and the combing theorem. -/
def CombedCentralCircle : Prop :=
  ∀ {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}
    (C : CombedBandChoice ω A n v P e) (Q : RepairWalk v),
    Q.2.vertices (Fin.last Q.1) = P.2.vertices (Fin.last P.1) →
    ∀ (selected : Finset (Fin (bandRailCount n))) (hfit : 2 * trimDepth (n ^ 3) + 2 ≤ bandCircleCount n),
      selected.card ≤ 2 →
      10 ≤ bandCircleCount n - 2 * trimDepth (n ^ 3) →
      endpointWalkTrace Q.2 ∩ C.B.railData.toWeakRailedAnnulus.trimOpen (trimDepth (n ^ 3)) hfit =
        (⋃ j ∈ selected, C.B.annulus.drawing.pathImage (C.B.railData.rail j)) ∩
          C.B.railData.toWeakRailedAnnulus.trimOpen (trimDepth (n ^ 3)) hfit →
      ∃ D : EndpointLatticeCircle,
        D.isOpen ω ∧
        endpointVertexPoint (Q.2.vertices 0) ∉ D.disk.boundary ∧
        endpointVertexPoint (Q.2.vertices (Fin.last Q.1)) ∉ D.disk.boundary ∧
        endpointAtMostTwoCrossings D.disk Q.2 ∧
        D.disk.closedDisk ⊆ geometricBox (endpointVertexPoint (edgeAnchor e)) (repairRadius A n : ℝ) ∧
        endpointEdgeTrace e ⊆ D.disk.closedDisk

def CombedChoiceBuilder : Prop :=
  ∀ (ω : Environment) (A : ℝ) (n : ℕ),
    (3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3) →
    (∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x) →
    ∀ (v : Vertex), v ∈ box (0, 0) (n : ℝ) → ∀ (γ : SAW v n) (P : RepairWalk v),
    P.1 ≤ n + (defectEdges ω γ).card * boxBudgetSize A n →
    defectEdges ω P.2 ⊆ defectEdges ω γ → ∀ e : Edge, e ∈ defectEdges ω P.2 →
    Nonempty (CombedBandChoice ω A n v P e)

def CombedProtectedBuilder : Prop :=
  ∀ {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge},
    e ∈ defectEdges ω P.2 → ∀ C : CombedBandChoice ω A n v P e,
    Nonempty (CombedProtectedInput C)

theorem combedDiskData_from_protected_application (hcombing : LocalAnnulusCombing)
    (choice : CombedChoiceBuilder) (protectedGraph : CombedProtectedBuilder)
    (central : CombedCentralCircle)
    (ω : Environment) (A : ℝ) (n : ℕ)
    (hsize : 3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3)
    (hbands : ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x)
    (v : Vertex) (hv : v ∈ box (0, 0) (n : ℝ)) (γ : SAW v n) (P : RepairWalk v)
    (hlen : P.1 ≤ n + (defectEdges ω γ).card * boxBudgetSize A n)
    (hsub : defectEdges ω P.2 ⊆ defectEdges ω γ) (e : Edge) (he : e ∈ defectEdges ω P.2) :
    CombedDiskData ω A n v P e := by
  obtain ⟨C⟩ := choice ω A n hsize hbands v hv γ P hlen hsub e he
  obtain ⟨K⟩ := protectedGraph he C
  obtain ⟨s, hs, S, hfit, hcard, htrace, hroom⟩ :=
    hcombing (n^3) (bandCircleCount n) (bandRailCount n) K.G K.ann K.T K.rails
      hsize.1 K.vertexCount le_rfl le_rfl K.terminals K.terminalsOutside K.initial
  obtain ⟨Q, hfinish, hsupport, hdef, hrec⟩ := K.recover s hs
  have hQ := (hrec (trimDepth (n^3)) hfit).trans htrace
  simp only [K.rail_eq, K.trim_eq] at hQ
  obtain ⟨D, hDopen, hstart, hend, hcross, hbox, hedge⟩ :=
    central C Q hfinish S hfit hcard hroom hQ
  exact ⟨Q, D, hDopen, hstart, hend, hcross, hbox, hedge, hsupport, hdef⟩

end Q23.Repair

#print axioms Q23.Repair.combedDiskData_from_protected_application
