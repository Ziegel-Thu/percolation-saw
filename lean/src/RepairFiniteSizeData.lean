import RepairExplorationRevelation

/-! Single canonical finite-size model. Only the actually defined box, finite
edge cube and original strict-escape probability are used. No Sharpness parent,
DualDecay or Soft imports; all new proof interfaces below are propositions,
not asserted axioms. -/
open Filter MeasureTheory
open scoped BigOperators Topology
namespace Q23.RepairPercolation.FiniteSize

section FiniteBool
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def BoolIncreasing (A : Set (ι → Bool)) : Prop :=
  ∀ a b, (∀ i, a i = true → b i = true) → a ∈ A → b ∈ A

def boolPivotal (A : Set (ι → Bool)) (i : ι) : Set (ι → Bool) :=
  {a | Function.update a i false ∉ A ∧ Function.update a i true ∈ A}

noncomputable def boolProb (p : ℝ) (A : Set (ι → Bool)) : ℝ :=
  (Measure.pi (fun _ : ι => edgeMeasure p)).real A

noncomputable def boolPolynomial (A : Set (ι → Bool)) (t : ℝ) : ℝ := by
  classical
  exact ∑ a : ι → Bool,
    if a ∈ A then ∏ i : ι, (if a i = true then t else 1 - t) else 0

noncomputable def boolSliceDifference (A : Set (ι → Bool)) (i : ι) (t : ℝ) : ℝ := by
  classical
  exact ∑ a : ι → Bool,
    if a i = false then
      ((if Function.update a i true ∈ A then (1 : ℝ) else 0) -
        (if Function.update a i false ∈ A then (1 : ℝ) else 0)) *
        ∏ j ∈ (Finset.univ : Finset ι).erase i, (if a j = true then t else 1 - t)
    else 0
end FiniteBool

noncomputable def innerBox (n : ℕ) : Finset Vertex := originBoxVertices n
noncomputable def outerBox (n : ℕ) : Finset Vertex := originBoxVertices (n + 1)
noncomputable def outerShell (n : ℕ) : Finset Vertex := outerBox n \ innerBox n

noncomputable def boxHit (n : ℕ) (x : Vertex) : Set Environment :=
  {ω | ∃ z ∈ outerShell n, ω ∈ RestrictedConnection (outerBox n) x z}

noncomputable def boxEdges (n : ℕ) : Finset Edge :=
  (Exploration.inner_edges_finset_finite (outerBox n)).toFinset

abbrev BoxCoord (n : ℕ) := {e : Edge // e ∈ boxEdges n}

def restrictBox (n : ℕ) (ω : Environment) : BoxCoord n → Bool := fun e => ω e.val

noncomputable def extendBox (n : ℕ) (a : BoxCoord n → Bool) : Environment := by
  classical
  exact fun e => if h : e ∈ boxEdges n then a ⟨e, h⟩ else false

noncomputable def boxFiniteEvent (n : ℕ) : Set (BoxCoord n → Bool) :=
  {a | extendBox n a ∈ boxHit n (0, 0)}

/-- Always the original strict-exit event's actual real probability. -/
noncomputable def theta (n : ℕ) (p : ℝ) : ℝ :=
  (percolationMeasure p).real (OpenConnection (0, 0) n)

noncomputable def latticePivotal (n : ℕ) (e : Edge) : Set Environment :=
  {ω | Function.update ω e false ∉ boxHit n (0, 0) ∧
       Function.update ω e true ∈ boxHit n (0, 0)}

noncomputable def outerCut (n : ℕ) (ω : Environment) : Finset Vertex := by
  classical
  exact (outerBox n).filter (fun x => ω ∉ boxHit n x)

noncomputable def outerCutEvent (n : ℕ) (S : Finset Vertex) : Set Environment :=
  {ω | outerCut n ω = S}

noncomputable def admissibleCuts (n : ℕ) : Finset (Finset Vertex) := by
  classical
  exact (innerBox n).powerset.filter (fun S => (0, 0) ∈ S)

noncomputable def outerCutEdges (n : ℕ) (S : Finset Vertex) : Set Edge :=
  innerEdges (outerBox n : Set Vertex) \ innerEdges (S : Set Vertex)

/-! Precise smaller proof interfaces; none assumes a critical value/certificate. -/
def BoolAtomsLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set (ι → Bool)) (p : ℝ),
    0 ≤ p → p ≤ 1 → boolProb p A = boolPolynomial A p

def BoolDerivativeLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set (ι → Bool)) (p : ℝ),
    HasDerivAt (boolPolynomial A) (∑ i : ι, boolSliceDifference A i p) p

def BoolSliceLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set (ι → Bool)), BoolIncreasing A →
    ∀ (i : ι) (p : ℝ), 0 ≤ p → p ≤ 1 →
      boolSliceDifference A i p = boolProb p (boolPivotal A i)

def BoolOffMassLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set (ι → Bool)) (i : ι) (p : ℝ),
    0 ≤ p → p ≤ 1 → boolProb p (boolPivotal A i ∩ Aᶜ) =
      (1 - p) * boolProb p (boolPivotal A i)

def BoolRussoLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Set (ι → Bool)), BoolIncreasing A →
    ∀ p : ℝ, 0 < p → p < 1 → HasDerivAt (fun t => boolProb t A)
      (∑ i : ι, boolProb p (boolPivotal A i)) p

def RestrictedSawLaw : Prop :=
  ∀ (S : Finset Vertex) (x y : Vertex) (ω : Environment),
    ω ∈ RestrictedConnection S x y ↔ ∃ (m : ℕ) (γ : SAW x m),
      isOpenWalk ω γ ∧ γ.vertices (Fin.last m) = y ∧
        ∀ i : Fin (m + 1), γ.vertices i ∈ S

def FirstExitPrefixLaw : Prop :=
  ∀ (n m : ℕ) (ω : Environment) (γ : SAW (0, 0) m), isOpenWalk ω γ →
    γ.vertices (Fin.last m) ∉ box (0, 0) (n : ℝ) →
      ∃ (k : ℕ) (hk : k ≤ m),
        (sawPrefix γ hk).vertices (Fin.last k) ∈ outerShell n ∧
          ∀ i : Fin (k + 1), (sawPrefix γ hk).vertices i ∈ outerBox n

def BoxHitIdentity : Prop := ∀ n : ℕ, boxHit n (0, 0) = OpenConnection (0, 0) n

def BoxRepresentationLaw : Prop :=
  ∀ n : ℕ, boxHit n (0, 0) = restrictBox n ⁻¹' boxFiniteEvent n

def BoxIncreasingLaw : Prop := ∀ n : ℕ, BoolIncreasing (boxFiniteEvent n)

def BoxRestrictLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ), (percolationMeasure p).map (restrictBox n) =
    Measure.pi (fun _ : BoxCoord n => edgeMeasure p)

def BoxPivotalLaw : Prop :=
  ∀ (n : ℕ) (i : BoxCoord n), latticePivotal n i.val =
    restrictBox n ⁻¹' boolPivotal (boxFiniteEvent n) i

def OneArmEventIdentity : Prop :=
  {ω : Environment | inInfiniteCluster ω (0, 0)} = ⋂ n : ℕ, OpenConnection (0, 0) n

def OneArmMeasurability : Prop := ∀ n : ℕ, MeasurableSet (OpenConnection (0, 0) n)
def OneArmAntitonicity : Prop := Antitone (fun n : ℕ => OpenConnection (0, 0) n)

def OneArmMeasureLimit : Prop :=
  ∀ p : ℝ, Filter.Tendsto (fun n : ℕ => percolationMeasure p (OpenConnection (0, 0) n))
    Filter.atTop (nhds (percolationMeasure p {ω | inInfiniteCluster ω (0, 0)}))

def OneArmRealLimit : Prop :=
  ∀ p : ℝ, Filter.Tendsto (theta · p) Filter.atTop
    (nhds ((percolationMeasure p).real {ω | inInfiniteCluster ω (0, 0)}))

def UniformLowerInfinity : Prop :=
  ∀ (p c : ℝ), (∀ n : ℕ, c ≤ theta n p) →
    c ≤ (percolationMeasure p).real {ω | inInfiniteCluster ω (0, 0)}

def NoCertificateAt (q : ℝ) : Prop :=
  ∀ S : Finset Vertex, (0, 0) ∈ S → 1 ≤ finiteSetPhi q S

def WeightedCutLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p < 1 →
    p * (1 - p) * deriv (theta n) p =
      ∑ S ∈ admissibleCuts n, finiteSetPhi p S * (percolationMeasure p).real (outerCutEvent n S)

def CutMassLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ),
    (∑ S ∈ admissibleCuts n, (percolationMeasure p).real (outerCutEvent n S)) = 1 - theta n p

def FiniteDifferentialLower : Prop :=
  ∀ (p : ℝ) (n : ℕ), 0 < p → p < 1 → NoCertificateAt p →
    1 - theta n p ≤ p * (1 - p) * deriv (theta n) p


/-! Outer-cut proof interfaces. These only name statements over the SAME
canonical objects above; no box/cube/theta definition is changed or duplicated. -/
def RestrictedSupportLaw : Prop :=
  ∀ (S : Finset Vertex) (x y : Vertex),
    Exploration.EventSupported (innerEdges (S : Set Vertex)) (RestrictedConnection S x y)

def CutSubsetLaw : Prop := ∀ (n : ℕ) (ω : Environment), outerCut n ω ⊆ innerBox n
def CutRootLaw : Prop := ∀ (n : ℕ) (ω : Environment),
  (0, 0) ∈ outerCut n ω ↔ ω ∉ boxHit n (0, 0)

def CutCharacterizationLaw : Prop :=
  ∀ (n : ℕ) (S : Finset Vertex), S ⊆ innerBox n →
    outerCutEvent n S =
      {ω | (∀ x ∈ S, ∀ y ∈ outerBox n, y ∉ S → ¬ openAdj ω x y) ∧
        (∀ y ∈ outerBox n, y ∉ S → ∃ z ∈ outerShell n,
          ω ∈ RestrictedConnection (outerBox n \ S) y z)}

def OuterCutSupportLaw : Prop :=
  ∀ (n : ℕ) (S : Finset Vertex), S ⊆ innerBox n →
    Exploration.EventSupported (outerCutEdges n S) (outerCutEvent n S)

def RestrictedCutFactorLaw : Prop :=
  ∀ (n : ℕ) (S : Finset Vertex) (x : Vertex), S ⊆ innerBox n → ∀ p : ℝ,
    (percolationMeasure p).real (RestrictedConnection S (0, 0) x ∩ outerCutEvent n S) =
      (percolationMeasure p).real (RestrictedConnection S (0, 0) x) *
        (percolationMeasure p).real (outerCutEvent n S)

def CutInterPartitionLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ) (E : Set Environment), MeasurableSet E →
    (∑ S ∈ admissibleCuts n, (percolationMeasure p).real (E ∩ outerCutEvent n S)) =
      (percolationMeasure p).real (E ∩ (boxHit n (0, 0))ᶜ)

def BoundaryBoxLaw : Prop :=
  ∀ (n : ℕ) (S : Finset Vertex), S ⊆ innerBox n →
    ∀ xy : Vertex × Vertex, xy ∈ finiteSetBoundary S → ∀ h : latticeAdj xy.1 xy.2,
      edgeOfAdjacent xy.1 xy.2 h ∈ boxEdges n

def BoundaryOrientationLaw : Prop :=
  ∀ (S : Finset Vertex) (xy uv : Vertex × Vertex),
    xy ∈ finiteSetBoundary S → uv ∈ finiteSetBoundary S →
    s(xy.1, xy.2) = s(uv.1, uv.2) → xy = uv

def PivotalCutLaw : Prop :=
  ∀ (n : ℕ) (S : Finset Vertex), S ⊆ innerBox n → (0, 0) ∈ S →
    ∀ (ω : Environment), ω ∈ outerCutEvent n S → ∀ e : Edge,
      (ω ∈ latticePivotal n e ↔ ∃ xy ∈ finiteSetBoundary S,
        e.val = s(xy.1, xy.2) ∧ ω ∈ RestrictedConnection S (0, 0) xy.1)

def PivotOneCutLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ) (S : Finset Vertex), S ⊆ innerBox n → (0, 0) ∈ S →
    (∑ e ∈ boxEdges n, (percolationMeasure p).real (latticePivotal n e ∩ outerCutEvent n S)) =
      ∑ xy ∈ finiteSetBoundary S,
        (percolationMeasure p).real (RestrictedConnection S (0, 0) xy.1 ∩ outerCutEvent n S)

def PivotCutSumLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ),
    (∑ e ∈ boxEdges n, (percolationMeasure p).real (latticePivotal n e ∩ (boxHit n (0, 0))ᶜ)) =
      ∑ S ∈ admissibleCuts n, ∑ xy ∈ finiteSetBoundary S,
        (percolationMeasure p).real (RestrictedConnection S (0, 0) xy.1 ∩ outerCutEvent n S)

def ThetaRussoLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p < 1 → HasDerivAt (theta n)
    (∑ e ∈ boxEdges n, (percolationMeasure p).real (latticePivotal n e)) p

def LatticeOffMassLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ e ∈ boxEdges n,
    (percolationMeasure p).real (latticePivotal n e ∩ (boxHit n (0, 0))ᶜ) =
      (1 - p) * (percolationMeasure p).real (latticePivotal n e)

end Q23.RepairPercolation.FiniteSize
