import RepairSharpnessData

/-! Actual finite-set revelation objects for [7] §2.1. Public sharpness data and
all original probability/SAW definitions remain unchanged. -/
open MeasureTheory
namespace Q23.RepairPercolation.Exploration

noncomputable def restrictedCluster (ω : Environment) (S : Finset Vertex) : Finset Vertex := by
  classical
  exact S.filter (fun y => ω ∈ RestrictedConnection S (0, 0) y)

def clusterEvent (S C : Finset Vertex) : Set Environment := {ω | restrictedCluster ω S = C}

def AvoidConnection (C : Finset Vertex) (y : Vertex) (r : ℕ) : Set Environment :=
  {ω | ∃ n : ℕ, ∃ γ : SAW y n, isOpenWalk ω γ ∧
    (∀ i : Fin (n + 1), γ.vertices i ∉ C) ∧
    γ.vertices (Fin.last n) ∉ box y (r : ℝ)}

def bondOpen (x y : Vertex) : Set Environment := {ω | openAdj ω x y}

/-- Only edges incident to the FIXED C and internal to S are revealed.
The continuation may reenter S\C; revealing all internal-S edges would be wrong. -/
def revealEdges (S C : Finset Vertex) : Set Edge :=
  innerEdges (S : Set Vertex) ∩ {e | ∃ v ∈ C, v ∈ e.val}

def outsideEdges (C : Finset Vertex) : Set Edge := innerEdges ((C : Set Vertex)ᶜ)

@[reducible] noncomputable def coordinateSigma (I : Set Edge) : MeasurableSpace Environment :=
  ⨆ e ∈ I, (inferInstance : MeasurableSpace Bool).comap (fun ω : Environment => ω e)

def EventSupported (I : Set Edge) (E : Set Environment) : Prop :=
  MeasurableSet[coordinateSigma I] E

def ScaleFits (S : Finset Vertex) (L : ℕ) : Prop :=
  1 ≤ L ∧ (∀ v ∈ S, v ∈ box (0, 0) ((L - 1 : ℕ) : ℝ)) ∧
    (∀ xy ∈ finiteSetBoundary S, xy.2 ∈ box (0, 0) (L : ℝ))

/-- Last visit to the actual restricted cluster; not merely first exit from S. -/
def LastExitCover : Prop :=
  ∀ (S : Finset Vertex) (L r : ℕ), (0, 0) ∈ S → ScaleFits S L →
    OpenConnection (0, 0) (r + L) ⊆
      ⋃ xy ∈ finiteSetBoundary S,
        ⋃ C ∈ S.powerset.filter (fun C => xy.1 ∈ C),
          (clusterEvent S C ∩ bondOpen xy.1 xy.2) ∩ AvoidConnection C xy.2 r

def ClusterSupport : Prop :=
  ∀ S C : Finset Vertex, (0, 0) ∈ S → C ⊆ S →
    EventSupported (revealEdges S C) (clusterEvent S C)

def TailSupport : Prop :=
  ∀ (C : Finset Vertex) (y : Vertex) (r : ℕ),
    EventSupported (outsideEdges C) (AvoidConnection C y r)

/-- Fixed-C factorization, valid also for impossible/zero-probability C. -/
def FactorizationLaw : Prop :=
  ∀ (q : ℝ), 0 ≤ q → q ≤ 1 → ∀ (S C : Finset Vertex) (x y : Vertex) (r : ℕ),
    (0, 0) ∈ S → C ⊆ S → x ∈ C → y ∉ S → latticeAdj x y →
    percolationMeasure q ((clusterEvent S C ∩ bondOpen x y) ∩ AvoidConnection C y r) =
      percolationMeasure q (clusterEvent S C) * ENNReal.ofReal q *
        percolationMeasure q (AvoidConnection C y r)

def ClusterPartitionLaw : Prop :=
  ∀ (q : ℝ) (S : Finset Vertex), (0, 0) ∈ S → ∀ x : Vertex,
    (∑ C ∈ S.powerset.filter (fun C => x ∈ C),
      percolationMeasure q (clusterEvent S C)) =
        percolationMeasure q (RestrictedConnection S (0, 0) x)

def OpenStationarity : Prop :=
  ∀ (q : ℝ) (x : Vertex) (r : ℕ), percolationMeasure q (OpenConnection x r) =
    percolationMeasure q (OpenConnection (0, 0) r)

theorem finiteSetBoundary_mem (S : Finset Vertex) (xy : Vertex × Vertex)
    (hxy : xy ∈ finiteSetBoundary S) :
    xy.1 ∈ S ∧ xy.2 ∉ S ∧ latticeAdj xy.1 xy.2 := by
  classical
  obtain ⟨x, hx, himage⟩ := Finset.mem_biUnion.mp hxy
  obtain ⟨y, hmem, heq⟩ := Finset.mem_image.mp himage
  obtain ⟨hnei, hout⟩ := Finset.mem_filter.mp hmem
  subst xy
  exact ⟨hx, hout, by simpa using hnei⟩

theorem avoid_connection_subset (C : Finset Vertex) (y : Vertex) (r : ℕ) :
    AvoidConnection C y r ⊆ OpenConnection y r := by
  rintro ω ⟨n, γ, hopen, _, hout⟩
  exact ⟨n, γ, hopen, hout⟩

end Q23.RepairPercolation.Exploration
