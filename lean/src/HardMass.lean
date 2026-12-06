import HardInfinite
import HardScales
import HardFiber
import HardTail

open Filter
open scoped Topology
namespace Q23

/-- The soft sum dominates open walks at every temperature, with no sign assumption. -/
theorem soft_partition_ge_sigma (ω : Environment) (v : Vertex) (n : ℕ) (β : ℝ) :
    (sigma ω v n : ℝ) ≤ softPartition ω v n β := by
  classical
  have hopen (γ : SAW v n) (hγ : isOpenWalk ω γ) : defectEdges ω γ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have he' := Finset.mem_filter.mp he
    have ho := hγ e he'.1
    simp_all
  calc
    (sigma ω v n : ℝ) = ∑ γ : SAW v n, if isOpenWalk ω γ then (1 : ℝ) else 0 := by
      simp [sigma, Finset.sum_boole]
    _ ≤ softPartition ω v n β := by
      unfold softPartition
      apply Finset.sum_le_sum
      intro γ _
      by_cases hγ : isOpenWalk ω γ
      · simp [hγ, hopen γ hγ]
      · simp only [hγ, if_false]
        exact (Real.exp_pos _).le

/-- Deterministic low/high split followed by the geometric sum. -/
theorem hard_window_mass_from_counts (ω : Environment) (v : Vertex) (n : ℕ) (C : ℝ)
    (hn : 1 ≤ n) (hv : inInfiniteCluster ω v)
    (hgap : Real.log 2 ≤ coolingBeta n - C * (logScale n)^4)
    (hcounts : ∀ k ≤ hardDefectCutoff n, (defectCount ω v n k : ℝ) ≤
      Real.exp (C * (k : ℝ) * (logScale n)^4) *
        (∑ m ∈ hardLengthWindow C n, (sigma ω v m : ℝ)))
    (htail : hardHighMass ω v n ≤ Real.exp (-2 * (n : ℝ))) :
    softPartition ω v n (coolingBeta n) / 4 ≤
      ∑ m ∈ hardLengthWindow C n, (sigma ω v m : ℝ) := by
  classical
  let S : ℝ := ∑ m ∈ hardLengthWindow C n, (sigma ω v m : ℝ)
  let K := hardDefectCutoff n
  let β := coolingBeta n
  let d : SAW v n → ℕ := fun γ => (defectEdges ω γ).card
  let w : SAW v n → ℝ := fun γ => Real.exp (-β * (d γ : ℝ))
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hfiber (k : ℕ) :
      (∑ γ ∈ (Finset.univ : Finset (SAW v n)).filter (fun γ => d γ = k), w γ) =
        Real.exp (-β * (k : ℝ)) * (defectCount ω v n k : ℝ) := by
    calc
      _ = ∑ _γ ∈ (Finset.univ : Finset (SAW v n)).filter (fun γ => d γ = k),
          Real.exp (-β * (k : ℝ)) := by
            apply Finset.sum_congr rfl
            intro γ hγ
            have h := (Finset.mem_filter.mp hγ).2
            simp [w, h]
      _ = _ := by simp [defectCount, d, mul_comm]
  have hlow :
      (∑ k ∈ Finset.range (K + 1),
        Real.exp (-β * (k : ℝ)) * (defectCount ω v n k : ℝ)) =
      ∑ γ ∈ (Finset.univ : Finset (SAW v n)).filter (fun γ => d γ ∈ Finset.range (K + 1)), w γ := by
    calc
      _ = ∑ k ∈ Finset.range (K + 1),
          ∑ γ ∈ (Finset.univ : Finset (SAW v n)).filter (fun γ => d γ = k), w γ := by
            apply Finset.sum_congr rfl
            intro k _
            exact (hfiber k).symm
      _ = _ := Finset.sum_fiberwise_eq_sum_filter _ _ _ _
  have hhigh : hardHighMass ω v n =
      ∑ γ ∈ (Finset.univ : Finset (SAW v n)).filter (fun γ => ¬ d γ ∈ Finset.range (K + 1)), w γ := by
    unfold hardHighMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro γ _
    simp [d, w, β, K, Finset.mem_range]
  have hsplit : softPartition ω v n (coolingBeta n) =
      (∑ k ∈ Finset.range (K + 1),
        Real.exp (-β * (k : ℝ)) * (defectCount ω v n k : ℝ)) + hardHighMass ω v n := by
    rw [hlow, hhigh]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SAW v n))
      (fun γ => d γ ∈ Finset.range (K + 1)) w).symm
  let q := Real.exp (-(β - C * (logScale n)^4))
  have hq : q ≤ (1 : ℝ) / 2 := by
    calc
      q ≤ Real.exp (-(Real.log 2)) := by
        apply Real.exp_le_exp.mpr
        dsimp [q, β]
        linarith
      _ = (1 : ℝ) / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hw (k : ℕ) :
      Real.exp (-β * (k : ℝ)) * Real.exp (C * (k : ℝ) * (logScale n)^4) ≤
        ((1 : ℝ) / 2)^k := by
    calc
      _ = q^k := by
        dsimp [q]
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ ((1 : ℝ) / 2)^k := pow_le_pow_left₀ (Real.exp_pos _).le hq k
  have hlowbound :
      (∑ k ∈ Finset.range (K + 1),
        Real.exp (-β * (k : ℝ)) * (defectCount ω v n k : ℝ)) ≤ 2 * S := by
    calc
      _ ≤ ∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / 2)^k * S := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ hardDefectCutoff n := by
          simpa [K, Finset.mem_range, Nat.lt_succ_iff] using hk
        calc
          _ ≤ Real.exp (-β * (k : ℝ)) *
              (Real.exp (C * (k : ℝ) * (logScale n)^4) * S) :=
            mul_le_mul_of_nonneg_left (hcounts k hk') (Real.exp_pos _).le
          _ = (Real.exp (-β * (k : ℝ)) *
              Real.exp (C * (k : ℝ) * (logScale n)^4)) * S := by ring
          _ ≤ ((1 : ℝ) / 2)^k * S := mul_le_mul_of_nonneg_right (hw k) hS
      _ = (∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / 2)^k) * S := by
        rw [Finset.sum_mul]
      _ ≤ 2 * S := mul_le_mul_of_nonneg_right (sum_geometric_two_le _) hS
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have htail' : hardHighMass ω v n ≤ (1 : ℝ) / 2 := by
    calc
      _ ≤ Real.exp (-2 * (n : ℝ)) := htail
      _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = (1 : ℝ) / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hz : 1 ≤ softPartition ω v n (coolingBeta n) := by
    have hsigma : (1 : ℝ) ≤ (sigma ω v n : ℝ) := by
      exact_mod_cast sigma_pos_of_infinite ω v n hv
    exact hsigma.trans (soft_partition_ge_sigma ω v n _)
  change softPartition ω v n (coolingBeta n) / 4 ≤ S
  linarith

/-- The cooling gap diverges for every fixed finite repair constant. -/
theorem hard_cooling_gap (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ coolingBeta n - C * (logScale n)^4 := by
  have hevent : ∀ᶠ n : ℕ in atTop, max 1 (C + Real.log 2) ≤ logScale n :=
    hard_logScale_tendsto.eventually (eventually_ge_atTop _)
  filter_upwards [hevent] with n hn
  have h1 : 1 ≤ logScale n := le_trans (le_max_left _ _) hn
  have h2 : C + Real.log 2 ≤ logScale n := le_trans (le_max_right _ _) hn
  have hL : 0 ≤ logScale n := by linarith
  have hp2 : 1 ≤ (logScale n)^2 := by nlinarith
  have hp4 : 1 ≤ (logScale n)^4 := by nlinarith [sq_nonneg ((logScale n)^2 - 1)]
  have hp3 : logScale n ≤ (logScale n)^3 := by
    calc
      logScale n = logScale n * 1 := by ring
      _ ≤ logScale n * (logScale n)^2 := mul_le_mul_of_nonneg_left hp2 hL
      _ = (logScale n)^3 := by ring
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hdiff : 0 ≤ (logScale n)^3 - C := by linarith
  have hmul : 0 ≤ ((logScale n)^4 - 1) * ((logScale n)^3 - C) :=
    mul_nonneg (by linarith) hdiff
  unfold coolingBeta
  nlinarith


end Q23
#print axioms Q23.soft_partition_ge_sigma
#print axioms Q23.hard_window_mass_from_counts
#print axioms Q23.hard_cooling_gap
