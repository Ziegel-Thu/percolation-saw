import RepairHarrisData
import RepairExplorationData

open Filter MeasureTheory
namespace Q23.RepairPercolation.Harris.Tail

/-- Countability of the actual unoriented nearest-neighbour edge type.
No claim of countability/discreteness of Environment follows from this. -/
theorem edge_countable : Countable Edge := by
  unfold Edge
  infer_instance

noncomputable def incidentVertices (I : Finset Edge) : Finset Vertex := by
  classical
  exact I.biUnion (fun e => e.val.toFinset)

noncomputable def seedVertices (I : Finset Edge) (v : Vertex) : Finset Vertex :=
  insert v (incidentVertices I)

noncomputable def oldClusterCover (η : Environment) (I : Finset Edge) (v : Vertex) : Set Vertex :=
  ⋃ u ∈ seedVertices I v, openCluster η u

def FiniteChangeInvariant (E : Set Environment) : Prop :=
  ∀ (I : Finset Edge) (ω η : Environment),
    (∀ e ∉ I, ω e = η e) → (ω ∈ E ↔ η ∈ E)

noncomputable def eraseFinite (I : Finset Edge) (ω : Environment) : Environment := by
  classical
  exact fun e => if e ∈ I then false else ω e

@[reducible] noncomputable def edgeSigma (e : Edge) : MeasurableSpace Environment :=
  (inferInstance : MeasurableSpace Bool).comap (fun ω : Environment => ω e)

noncomputable def edgeTailSigma : MeasurableSpace Environment :=
  Filter.limsup edgeSigma Filter.cofinite

def CoverInclusionLaw : Prop :=
  ∀ (I : Finset Edge) (ω η : Environment) (v : Vertex),
    (∀ e ∉ I, ω e = η e) → openCluster ω v ⊆ oldClusterCover η I v

def CoverFiniteLaw : Prop :=
  ∀ (η : Environment) (I : Finset Edge) (v : Vertex),
    (∀ u ∈ seedVertices I v, (openCluster η u).Finite) → (oldClusterCover η I v).Finite

def InfiniteSeedLaw : Prop :=
  ∀ (I : Finset Edge) (ω η : Environment) (v : Vertex),
    (∀ e ∉ I, ω e = η e) → inInfiniteCluster ω v →
      ∃ u ∈ seedVertices I v, inInfiniteCluster η u

def OutsideSupported (E : Set Environment) : Prop :=
  ∀ I : Finset Edge, Exploration.EventSupported ((I : Set Edge)ᶜ) E

end Q23.RepairPercolation.Harris.Tail
