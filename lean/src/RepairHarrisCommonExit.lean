import RepairHarrisTail
import RepairHarrisGeometryArms
import Mathlib.Analysis.Convex.Segment

open Set MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Q23.RepairPercolation.Harris

/-- Physical coordinates in a single plane. Dual vertices have the
half-coordinate shift, not their integer labels. -/
noncomputable def exitPoint (dual : Bool) (v : Vertex) : ℝ × ℝ :=
  if dual then ((v.1 : ℝ) + 1/2,(v.2 : ℝ) + 1/2) else ((v.1 : ℝ),(v.2 : ℝ))

noncomputable def exitRadius (n : ℕ) : ℝ := n + 1/4

def commonClosedDisc (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1^2 + p.2^2 ≤ (exitRadius n)^2}

def commonBoundary (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1^2 + p.2^2 = (exitRadius n)^2}

/-- The four open arcs in cyclic order west, north, east, south.
Separate finite geometry must prove the excluded arc endpoints never
lie on the primal or shifted dual edge set at the chosen radius. -/
def exitArc (n : ℕ) (s : Fin 4) : Set (ℝ × ℝ) :=
  {p | p ∈ commonBoundary n ∧
    if s = 0 then p.1 < -|p.2| else
    if s = 1 then |p.1| < p.2 else
    if s = 2 then |p.2| < p.1 else p.2 < -|p.1|}

/-- A ray whose entire drawn tail, including edges between its
vertices, avoids the common closed disc. -/
def ExteriorRay (n : ℕ) (dual : Bool) (ω : Environment) (y : Vertex) : Prop :=
  ∃ f : ℕ → Vertex, Function.Injective f ∧ f 0 = y ∧
    ∀ i, openAdj ω (f i) (f (i+1)) ∧
      segment ℝ (exitPoint dual (f i)) (exitPoint dual (f (i+1))) ⊆ (commonClosedDisc n)ᶜ

/-- An exit is a physical point on an actually traversed open edge,
with the remaining part of that edge and the entire infinite tail
outside the one common curve. Side membership of a lattice label
does not suffice. -/
def CommonExit (n : ℕ) (dual : Bool) (s : Fin 4) : Set Environment :=
  {ω | ∃ (x y : Vertex) (p : ℝ × ℝ), openAdj ω x y ∧
    p ∈ exitArc n s ∧ p ∈ openSegment ℝ (exitPoint dual x) (exitPoint dual y) ∧
    (segment ℝ p (exitPoint dual y) \ {p}) ⊆ (commonClosedDisc n)ᶜ ∧
    ExteriorRay n dual ω y}

def CommonMiss (n : ℕ) (dual : Bool) : Set Environment :=
  ⋂ s : Fin 4, (CommonExit n dual s)ᶜ

def GenuineZhangEvent (n : ℕ) : Set Environment :=
  CommonExit n false 0 ∩ CommonExit n false 2 ∩
    dualEnvironment ⁻¹' CommonExit n true 1 ∩ dualEnvironment ⁻¹' CommonExit n true 3

/-- The exact probabilistic exhaustion/marginal leaf for the common
physical exit events, not the legacy nested label-square arm events. -/
def CommonExitExhaustion : Prop :=
  (∀ᵐ ω ∂percolationMeasure (1 / 2), ω ∈ AnyInfinite) →
    ∃ n : ℕ, 0 < n ∧ ∀ d : Bool,
      (percolationMeasure (1 / 2) (CommonMiss n d)).toReal < (1 / 8 : ℝ)^4

def CommonExitMarginalSymmetry : Prop :=
  ∀ (n : ℕ) (d : Bool) (s t : Fin 4),
    percolationMeasure (1 / 2) (CommonExit n d s)ᶜ =
    percolationMeasure (1 / 2) (CommonExit n d t)ᶜ

def CommonExitCorrelation : Prop :=
  ∀ (n : ℕ) (d : Bool),
    (∏ s : Fin 4, (percolationMeasure (1 / 2) (CommonExit n d s)ᶜ).toReal) ≤
     (percolationMeasure (1 / 2) (CommonMiss n d)).toReal

/-- Geometric finite extraction on actual alternation. This replaces
the false old statement; it is an explicit theorem parameter in the
assembly, not a new axiom or a proved proposition. -/
def GenuineAlternateFiniteExtraction : Prop :=
  ∀ (ω : Environment) (n : ℕ), 0 < n →
    ω ∈ GenuineZhangEvent n → UniqueInfinite ω → UniqueInfinite (dualEnvironment ω) →
    Nonempty (OpenDualCrossingWitness ω)

theorem common_exit_small_miss_side
    (symm : CommonExitMarginalSymmetry) (corr : CommonExitCorrelation)
    (n : ℕ) (d : Bool) (s : Fin 4)
    (hm : (percolationMeasure (1 / 2) (CommonMiss n d)).toReal < (1 / 8 : ℝ)^4) :
    percolationMeasure (1 / 2) (CommonExit n d s)ᶜ < 1 / 8 := by
  let q := (percolationMeasure (1 / 2) (CommonExit n d s)ᶜ).toReal
  have hsym (t : Fin 4) : (percolationMeasure (1 / 2) (CommonExit n d t)ᶜ).toReal = q :=
    congrArg ENNReal.toReal (symm n d t s)
  have prod := corr n d
  simp only [hsym,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at prod
  have hq4 : q ^ 4 < (1 / 8 : ℝ)^4 := prod.trans_lt hm
  have hq : q < 1 / 8 := (pow_lt_pow_iff_left₀ ENNReal.toReal_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by decide : (4 : ℕ) ≠ 0)).mp hq4
  calc
    percolationMeasure (1 / 2) (CommonExit n d s)ᶜ = ENNReal.ofReal q :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ < ENNReal.ofReal (1 / 8) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hq
    _ = 1 / 8 := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]; norm_num

/-- Exact coexistence result of the legacy parent, now assembled from
new exit events. No theorem of the old false crossing branch is used. -/
theorem half_no_coexistence_from_common_exits
    (exhaust : CommonExitExhaustion) (symm : CommonExitMarginalSymmetry)
    (corr : CommonExitCorrelation) (cross : GenuineAlternateFiniteExtraction)
    (hu : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω)
    (hd : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite (dualEnvironment ω)) :
    ∀ᵐ ω ∂percolationMeasure (1 / 2), ¬ (ω ∈ AnyInfinite ∧ dualEnvironment ω ∈ AnyInfinite) := by
  rcases any_infinite_zero_or_ae (1 / 2) with hz | ha
  · have hnone : ∀ᵐ ω ∂percolationMeasure (1 / 2), ω ∉ AnyInfinite := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_mem_eq] using hz
    filter_upwards [hnone] with ω hω
    exact fun h => hω h.1
  · obtain ⟨n,hn,hsmall⟩ := exhaust ha
    have hb (d : Bool) (s : Fin 4) : percolationMeasure (1 / 2) (CommonExit n d s)ᶜ < 1/8 :=
      common_exit_small_miss_side symm corr n d s (hsmall d)
    have dual (s : Fin 4) : percolationMeasure (1/2)
        (dualEnvironment ⁻¹' CommonExit n true s)ᶜ < 1/8 := by
      change percolationMeasure (1/2) (dualEnvironment ⁻¹' (CommonExit n true s)ᶜ) < 1/8
      rw [half_dual_preimage_measure]
      exact hb true s
    have hpos : percolationMeasure (1 / 2) (GenuineZhangEvent n) ≠ 0 :=
      four_events_inter_nonzero _ _ _ _ _ (hb false 0) (hb false 2) (dual 1) (dual 3)
    have hno : ∀ᵐ ω ∂percolationMeasure (1 / 2), ω ∉ GenuineZhangEvent n := by
      filter_upwards [hu,hd] with ω hω hdω
      exact fun he => no_open_dual_crossing ω (cross ω n hn he hω hdω)
    have hzero : percolationMeasure (1 / 2) (GenuineZhangEvent n) = 0 := by
      simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hno
    exact (hpos hzero).elim

end Q23.RepairPercolation.Harris

open MeasureTheory
namespace Q23.RepairPercolation

/-- Exact unchanged target of RepairSubhalfPlanar, compiled as an
implication from independently named source-faithful leaves. -/
theorem square_half_no_infinite_from_common_exits
    (exhaust : Harris.CommonExitExhaustion) (symm : Harris.CommonExitMarginalSymmetry)
    (corr : Harris.CommonExitCorrelation) (cross : Harris.GenuineAlternateFiniteExtraction)
    (hu : ∀ᵐ ω ∂percolationMeasure (1 / 2), Harris.UniqueInfinite ω) :
    (percolationMeasure (1 / 2)) {ω | inInfiniteCluster ω (0, 0)} = 0 := by
  by_contra hroot
  rcases Harris.any_infinite_zero_or_ae (1 / 2) with hzero | hany
  · exact hroot (le_antisymm ((measure_mono Harris.root_subset_any).trans_eq hzero) bot_le)
  · have hdual : ∀ᵐ ω ∂percolationMeasure (1 / 2), dualEnvironment ω ∈ Harris.AnyInfinite :=
      Harris.half_dual_preserving.quasiMeasurePreserving.ae hany
    have hd : ∀ᵐ ω ∂percolationMeasure (1 / 2), Harris.UniqueInfinite (dualEnvironment ω) :=
      Harris.half_dual_preserving.quasiMeasurePreserving.ae hu
    have hn := Harris.half_no_coexistence_from_common_exits exhaust symm corr cross hu hd
    have hfalse : ∀ᵐ _ω ∂percolationMeasure (1 / 2), False := by
      filter_upwards [hany,hdual,hn] with ω h1 h2 h3
      exact h3 ⟨h1,h2⟩
    have hbad : percolationMeasure (1 / 2) Set.univ = 0 := by
      simpa only [MeasureTheory.ae_iff,not_false_eq_true,Set.setOf_true] using hfalse
    have hh : (1 : ENNReal) = 0 := by simpa only [measure_univ] using hbad
    exact one_ne_zero hh

end Q23.RepairPercolation

#print axioms Q23.RepairPercolation.Harris.half_no_coexistence_from_common_exits
#print axioms Q23.RepairPercolation.square_half_no_infinite_from_common_exits
