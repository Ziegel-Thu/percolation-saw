import RepairHarrisCommonExit
import RepairHarrisFiniteCorrelation

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace Q23.RepairPercolation.Harris

/-- Each of the two differently labelled physical lattices sees the
same inner finite box inside the common circle. This is a radius
choice made after the box, never a new assumption on percolation. -/
def BoxFitsCommonDisc (m n : ℕ) : Prop :=
  ∀ (dual : Bool) (v : Vertex), v ∈ box (0, 0) (m : ℝ) →
    exitPoint dual v ∈ commonClosedDisc n \ commonBoundary n

def CommonDiscCofinal : Prop := ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧ BoxFitsCommonDisc m n

/-- Extract a genuine last exit from an infinite component intersecting
the finite inner box. The same n is used for either colour. -/
def LastExitCoversBox : Prop :=
  ∀ (m n : ℕ) (d : Bool) (ω : Environment), BoxFitsCommonDisc m n →
    (∃ v ∈ box (0, 0) (m : ℝ), inInfiniteCluster ω v) →
    ∃ s : Fin 4, ω ∈ CommonExit n d s

theorem common_exit_exhaustion_from_box_cover
    (cofinal : CommonDiscCofinal) (cover : LastExitCoversBox) :
    CommonExitExhaustion := by
  classical
  intro hAny
  obtain ⟨m,hm⟩ := no_infinite_box_small (1/2) hAny ((1/8 : ℝ)^4) (by norm_num)
  obtain ⟨n,hn,fit⟩ := cofinal m
  refine ⟨n,hn,fun d => (measureReal_mono ?_).trans_lt hm⟩
  intro ω miss
  change ∀ v ∈ box (0, 0) (m : ℝ), ¬ inInfiniteCluster ω v
  intro v hv hi
  obtain ⟨s,hs⟩ := cover m n d ω fit ⟨v,hv,hi⟩
  exact (Set.mem_iInter.mp miss s) hs

/-- A positive quarter-turn about the physical origin; its effect
on labels differs between the original and shifted lattice. -/
def commonExitTurn (d : Bool) (v : Vertex) : Vertex :=
  (-v.2 - (if d then 1 else 0),v.1)

/-- Uniform product law acts via the edge reindexing of true physical
rotations. The clockwise sector index is decreased by a positive turn.
The primal-to-dual bit complement is not used in this same-colour step. -/
def CommonExitQuarterTurnCovariance : Prop :=
  ∀ (n : ℕ) (d : Bool) (s t : Fin 4),
    ∃ (k : Fin 4) (e : Vertex ≃ Vertex)
      (adj : ∀ x y, latticeAdj (e x) (e y) ↔ latticeAdj x y),
      (∀ v, e v = (commonExitTurn d)^[k.val] v) ∧
      t = s + 3 * k ∧
      Symmetry.pullback (Symmetry.edgeEquiv e adj) ⁻¹' CommonExit n d s = CommonExit n d t

theorem common_exit_marginal_symmetry_from_covariance
    (h : CommonExitQuarterTurnCovariance) : CommonExitMarginalSymmetry := by
  intro n d s t
  obtain ⟨k,e,adj,eh,st,cov⟩ := h n d s t
  calc
    _ = (percolationMeasure (1/2))
        (Symmetry.pullback (Symmetry.edgeEquiv e adj) ⁻¹' (CommonExit n d s)ᶜ) :=
      (Symmetry.pullback_measure _ _ _).symm
    _ = _ := by rw [Set.preimage_compl,cov]

/-- Length-m truncation of the named exterior ray, with the same
actual open clipped step. There is no endpoint-corner shortcut. -/
def CommonExitCutoff (n : ℕ) (d : Bool) (s : Fin 4) (m : ℕ) : Set Environment :=
  {ω | ∃ (x y : Vertex) (p : ℝ × ℝ), openAdj ω x y ∧
    p ∈ exitArc n s ∧ p ∈ openSegment ℝ (exitPoint d x) (exitPoint d y) ∧
    (segment ℝ p (exitPoint d y) \ {p}) ⊆ (commonClosedDisc n)ᶜ ∧
    ∃ f : Fin (m+1) → Vertex, Function.Injective f ∧ f 0 = y ∧
      ∀ i : Fin m, openAdj ω (f i.castSucc) (f i.succ) ∧
        segment ℝ (exitPoint d (f i.castSucc)) (exitPoint d (f i.succ)) ⊆ (commonClosedDisc n)ᶜ}

def CommonMissCutoff (n : ℕ) (d : Bool) (m : ℕ) : Set Environment :=
  ⋂ s : Fin 4, (CommonExitCutoff n d s m)ᶜ

/-- Exact finite support of the true clipped-step events; any
coordinates used by the inequalities are sampled from the actual
product, no replacement independence assumption. -/
def CommonExitFiniteCylinder : Prop :=
  ∀ (n : ℕ) (d : Bool) (m : ℕ),
    ∃ (I : Finset Edge) (B : Fin 4 → Set (I → Bool)),
      (∀ s, IsLowerSet (B s)) ∧
      ∀ s, (CommonExitCutoff n d s m)ᶜ = I.restrict ⁻¹' (B s)

/-- This identifies the finite cutoff limit with the actual infinite
rays, not with existence of arbitrarily long paths that lose the
geometric portal. It is separately verified from finite FKG. -/
def CommonExitProbabilityLimits : Prop :=
  ∀ (n : ℕ) (d : Bool),
    (∀ s : Fin 4,
      Tendsto (fun m : ℕ => (percolationMeasure (1/2) (CommonExitCutoff n d s m)ᶜ).toReal)
        atTop (𝓝 (percolationMeasure (1/2) (CommonExit n d s)ᶜ).toReal)) ∧
    Tendsto (fun m : ℕ => (percolationMeasure (1/2) (CommonMissCutoff n d m)).toReal)
      atTop (𝓝 (percolationMeasure (1/2) (CommonMiss n d)).toReal)

theorem common_exit_correlation_from_cutoffs
    (cyl : CommonExitFiniteCylinder) (lim : CommonExitProbabilityLimits) :
    CommonExitCorrelation := by
  intro n d
  have finite (m : ℕ) :
      (∏ s : Fin 4, (percolationMeasure (1/2) (CommonExitCutoff n d s m)ᶜ).toReal) ≤
        (percolationMeasure (1/2) (CommonMissCutoff n d m)).toReal := by
    obtain ⟨I,B,hB,rep⟩ := cyl n d m
    have joint : CommonMissCutoff n d m = I.restrict ⁻¹' (⋂ s : Fin 4, B s) := by
      ext ω
      simp only [CommonMissCutoff,Set.mem_iInter,rep,Set.mem_preimage]
    calc
      (∏ s : Fin 4, (percolationMeasure (1/2) (CommonExitCutoff n d s m)ᶜ).toReal) =
          ∏ s : Fin 4, cubeProbability (1/2) (B s) := by
        apply Finset.prod_congr rfl
        intro s _
        rw [rep s]
        exact finite_restriction_probability (1/2) I (B s)
      _ ≤ cubeProbability (1/2) (⋂ s : Fin 4, B s) := cube_lower_family_fkg (1/2) B hB
      _ = (percolationMeasure (1/2) (CommonMissCutoff n d m)).toReal := by
        rw [joint]
        exact (finite_restriction_probability (1/2) I (⋂ s : Fin 4, B s)).symm
  have hprod := tendsto_finsetProd (Finset.univ : Finset (Fin 4)) (fun s _ => (lim n d).1 s)
  exact le_of_tendsto_of_tendsto' hprod (lim n d).2 finite

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.common_exit_exhaustion_from_box_cover
#print axioms Q23.RepairPercolation.Harris.common_exit_marginal_symmetry_from_covariance
#print axioms Q23.RepairPercolation.Harris.common_exit_correlation_from_cutoffs
