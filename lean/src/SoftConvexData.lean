import SoftMedianGap

open MeasureTheory
namespace Q23
noncomputable section

def softCube (ι : Type) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i : ι, x i ∈ Set.Icc (0 : ℝ) 1}

def softClosedCoords {ι : Type} [Fintype ι] (x : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => if x i then (0 : ℝ) else 1)

/-- Uniform mean-centered convex Euclidean concentration for arbitrary finite
products of possibly differently biased Bernoulli laws. -/
def FiniteBernoulliConvexConcentration : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (f : EuclideanSpace ℝ ι → ℝ),
    Continuous f → ConvexOn ℝ (softCube ι) f →
    ∀ (L t : ℝ), 0 < L → 0 < t →
      (∀ x ∈ softCube ι, ∀ y ∈ softCube ι, |f x - f y| ≤ L * ‖x - y‖) →
      (Measure.pi ν).real
        {x : ι → Bool | |f (softClosedCoords x) -
          (∫ y : ι → Bool, f (softClosedCoords y) ∂(Measure.pi ν))| > t} ≤
        8 * Real.exp (-(t ^ 2) / (32 * L ^ 2))

/-- Distance of a vertex to the Euclidean convex hull of a vertex set.
For the empty set `Metric.infDist` is zero; the product bound is then trivial. -/
def convexDistance {ι : Type} [Fintype ι] (x : ι → Bool) (A : Set (ι → Bool)) : ℝ :=
  Metric.infDist (softClosedCoords x) (convexHull ℝ (softClosedCoords '' A))

/-- Finite Bernoulli convex-distance (Talagrand) inequality. -/
def FiniteConvexDistanceBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (A : Set (ι → Bool)) (r : ℝ), 0 ≤ r →
      (Measure.pi ν).real A *
        (Measure.pi ν).real {x | r ≤ convexDistance x A} ≤ Real.exp (-(r ^ 2) / 4)

/-- Strong exponential-moment form of finite-product convex distance.
Unlike the desired tail bound this controls the integral of the entire distance
profile; the remaining proof uses coordinate induction and convex geometry. -/
def FiniteConvexDistanceMoment : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (A : Set (ι → Bool)),
    (Measure.pi ν).real A *
      (∫ x : ι → Bool, Real.exp ((convexDistance x A)^2 / 4) ∂(Measure.pi ν)) ≤ 1

/-- Median-center two-sided bound, obtained from convex distance and convexity. -/
def FiniteConvexMedianTail : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (f : EuclideanSpace ℝ ι → ℝ),
    Continuous f → ConvexOn ℝ (softCube ι) f →
    ∀ L : ℝ, 0 < L →
      (∀ x ∈ softCube ι, ∀ y ∈ softCube ι, |f x - f y| ≤ L * ‖x - y‖) →
      ∃ m : ℝ, ∀ r : ℝ, 0 < r →
        (Measure.pi ν).real {x | |f (softClosedCoords x) - m| > r} ≤
          4 * Real.exp (-(r ^ 2) / (4 * L ^ 2))
/-- Ordinary finite probability measures admit a median (no convexity). -/
def FiniteMedianExistence : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (g : (ι → Bool) → ℝ), ∃ m : ℝ,
      (1 : ℝ) / 2 ≤ (Measure.pi ν).real {x | g x ≤ m} ∧
      (1 : ℝ) / 2 ≤ (Measure.pi ν).real {x | m ≤ g x}

namespace ConvexMoment

/-- Moment on one particular finite index type, including all probability biases
and all vertex sets.  `Fintype` and `DecidableEq` are deliberately quantified
inside, so the predicate is invariant under changes of instance. -/
def MomentAt (ι : Type) : Prop :=
  ∀ [Fintype ι] [DecidableEq ι] (ν : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (ν i)] (A : Set (ι → Bool)),
    (Measure.pi ν).real A *
      (∫ x : ι → Bool, Real.exp ((convexDistance x A)^2 / 4) ∂(Measure.pi ν)) ≤ 1

/-- Reindexing the existing Euclidean distance and the product measure. -/
def MomentReindex : Prop :=
  ∀ {ι κ : Type}, (ι ≃ κ) → MomentAt ι → MomentAt κ

/-- Dimension zero, including the empty set and both zero/one probabilities. -/
def MomentBase : Prop := MomentAt PEmpty

/-- One-coordinate induction with no restriction on the new Bernoulli bias. -/
def MomentOptionStep : Prop :=
  ∀ {ι : Type} [Fintype ι], MomentAt ι → MomentAt (Option ι)

/-- Add the new Bool coordinate at `none`. -/
def joinOption {ι : Type} (b : Bool) (x : ι → Bool) : Option ι → Bool :=
  fun i => i.elim b x

def optionSection {ι : Type} (A : Set (Option ι → Bool)) (b : Bool) : Set (ι → Bool) :=
  {x | joinOption b x ∈ A}

def optionProjection {ι : Type} (A : Set (Option ι → Bool)) : Set (ι → Bool) :=
  optionSection A false ∪ optionSection A true

/-- Geometry, nonempty matching section. The last coordinate costs at most
`(1-θ)^2`; the other coordinates use convexity of squared Euclidean norm. -/
def OptionDistanceMix : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : Set (Option ι → Bool)) (b : Bool)
    (x : ι → Bool) (θ : ℝ),
    (optionSection A b).Nonempty → 0 ≤ θ → θ ≤ 1 →
    (convexDistance (joinOption b x) A)^2 ≤
      θ * (convexDistance x (optionSection A b))^2 +
      (1-θ) * (convexDistance x (optionProjection A))^2 + (1-θ)^2

/-- Projection-only geometry, including nonempty but zero-probability matching
sections. Requires `A.Nonempty` because infDist of the empty set is zero. -/
def OptionDistanceProjectionOnly : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : Set (Option ι → Bool)) (b : Bool)
    (x : ι → Bool), A.Nonempty →
    (convexDistance (joinOption b x) A)^2 ≤
      (convexDistance x (optionProjection A))^2 + 1

/-- Fixed-coordinate exponential moment. -/
def branchMoment {ι : Type} [Fintype ι] [DecidableEq ι]
    (ν : Option ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (A : Set (Option ι → Bool)) (b : Bool) : ℝ :=
  ∫ x : ι → Bool, Real.exp ((convexDistance (joinOption b x) A)^2 / 4)
    ∂(Measure.pi (fun i => ν (some i)))

/-- Hölder and the scalar two-point lemma yield this pointwise-in-b integral
bound. `a>0` while `a_b=0` is allowed even if the section is nonempty. -/
def OptionBranchBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : Option ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (A : Set (Option ι → Bool)),
    let μ := Measure.pi (fun i => ν (some i))
    let a := μ.real (optionProjection A)
    0 < a → MomentAt ι → ∀ b : Bool,
      branchMoment ν A b ≤ (2 - μ.real (optionSection A b) / a) / a

/-- Split Fubini and Bernoulli mass identities, including `a = 0`, then combine
branch bounds by `(E q)(2-E q) ≤ 1`. No lower-dimensional moment assumed. -/
def OptionBranchAssembly : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ν : Option ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (A : Set (Option ι → Bool)),
    let μ := Measure.pi (fun i => ν (some i))
    let a := μ.real (optionProjection A)
    (0 < a → ∀ b : Bool,
      branchMoment ν A b ≤ (2 - μ.real (optionSection A b) / a) / a) →
    (Measure.pi ν).real A *
      (∫ x : Option ι → Bool, Real.exp ((convexDistance x A)^2 / 4)
        ∂(Measure.pi ν)) ≤ 1


end ConvexMoment
end
end Q23
