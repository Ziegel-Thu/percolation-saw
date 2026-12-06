import HardInfinite
import HardScales
import HardFiber
import HardTail
import HardMass

open Filter
open scoped Topology
namespace Q23

/-- A finite-window pigeonhole/logarithm argument. -/
theorem hard_coefficient_of_mass (ω : Environment) (v : Vertex) (n : ℕ) (C : ℝ)
    (hmass : softPartition ω v n (coolingBeta n) / 4 ≤
      ∑ m ∈ hardLengthWindow C n, (sigma ω v m : ℝ)) :
    ∃ m : ℕ, m ∈ hardLengthWindow C n ∧ 1 ≤ sigma ω v m ∧
      softLog ω v n (coolingBeta n) - Real.log 4 -
        Real.log (2 * (hardWindowRadius C n : ℝ) + 1) ≤
          Real.log (sigma ω v m : ℝ) := by
  classical
  let W := hardLengthWindow C n
  let d : ℝ := 2 * (hardWindowRadius C n : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hW : W.Nonempty := by
    refine ⟨n, ?_⟩
    simp [W, hardLengthWindow]
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image W (fun m => (sigma ω v m : ℝ)) hW
  have hsum : (∑ j ∈ W, (sigma ω v j : ℝ)) ≤ d * (sigma ω v m : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ W, (sigma ω v m : ℝ) :=
        Finset.sum_le_sum (fun j hj => hmax j hj)
      _ = (W.card : ℝ) * (sigma ω v m : ℝ) := by simp
      _ ≤ d * (sigma ω v m : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have hc := hard_length_window_card_le C n
        dsimp [d, W]
        exact_mod_cast hc
  have hz : 0 < softPartition ω v n (coolingBeta n) := by
    unfold softPartition
    exact Finset.sum_pos' (fun γ _ => (Real.exp_pos _).le)
      ⟨straightSAW v n, Finset.mem_univ _, Real.exp_pos _⟩
  have hb : softPartition ω v n (coolingBeta n) ≤
      4 * d * (sigma ω v m : ℝ) := by
    have : softPartition ω v n (coolingBeta n) / 4 ≤ d * (sigma ω v m : ℝ) :=
      hmass.trans hsum
    linarith
  have hs : 0 < (sigma ω v m : ℝ) := by
    by_contra h
    have hs0 : (sigma ω v m : ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    rw [hs0, mul_zero] at hb
    exact (not_le_of_gt hz) hb
  refine ⟨m, hm, ?_, ?_⟩
  · exact_mod_cast hs
  · have hl := Real.log_le_log hz hb
    rw [Real.log_mul (by positivity : (4 * d : ℝ) ≠ 0) (ne_of_gt hs),
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hd)] at hl
    change Real.log (softPartition ω v n (coolingBeta n)) - Real.log 4 - Real.log d ≤ _
    linarith

/-- §6.1: every sufficiently late window has a large actual hard coefficient.
The statement is rootwise and needs no sign assumption on a limiting free energy. -/
theorem hard_window_large_coefficient (ω : Environment) (v : Vertex)
    (hv : inInfiniteCluster ω v) (hr : RootLowDefectRepair ω v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, m ∈ hardLengthWindow C n ∧ 1 ≤ sigma ω v m ∧
        softLog ω v n (coolingBeta n) - Real.log 4 -
          Real.log (2 * (hardWindowRadius C n : ℝ) + 1) ≤
            Real.log (sigma ω v m : ℝ) := by
  obtain ⟨C, hC, hr⟩ := hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [hr, hard_high_mass_small, hard_cooling_gap C,
    eventually_ge_atTop 1] with n hr ht hg hn
  apply hard_coefficient_of_mass
  apply hard_window_mass_from_counts ω v n C hn hv hg
  · intro k hk
    exact hard_repair_count_at_k ω v n k C (by linarith) hk (hr k hk)
  · exact ht ω v

end Q23
#print axioms Q23.soft_partition_ge_sigma
#print axioms Q23.hard_window_large_coefficient
