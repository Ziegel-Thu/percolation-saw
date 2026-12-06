import HardCounting
import HardScales

open Filter
open scoped Topology
namespace Q23

/-- Equation (6.6): actual finite fibers of a same-root repair. -/
theorem hard_repair_count_at_k (ω : Environment) (v : Vertex) (n k : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hk : k ≤ hardDefectCutoff n)
    (hr : LowDefectRepairAt ω v C n k) :
    (defectCount ω v n k : ℝ) ≤
      Real.exp (C * (k : ℝ) * (logScale n)^4) *
        (∑ m ∈ hardLengthWindow C n, (sigma ω v m : ℝ)) := by
  classical
  obtain ⟨Φ, hopen, hfiber, _⟩ := hr
  have hcost : C * (k : ℝ) * (logScale n)^4 ≤ (hardWindowRadius C n : ℝ) := by
    calc
      C * (k : ℝ) * (logScale n)^4 ≤
          C * (hardDefectCutoff n : ℝ) * (logScale n)^4 := by
            gcongr
      _ ≤ (hardWindowRadius C n : ℝ) := by
            unfold hardWindowRadius
            exact Nat.le_ceil _
  have hwindow (γ : SAW v n) (hγ : (defectEdges ω γ).card = k) :
      (Φ γ).1 ∈ hardLengthWindow C n := by
    have h := le_trans (hopen γ hγ).2 hcost
    have habs := abs_le.mp h
    have hlo : (n : ℝ) ≤ ((Φ γ).1 : ℝ) + (hardWindowRadius C n : ℝ) := by
      linarith [habs.1]
    have hhi : ((Φ γ).1 : ℝ) ≤ (n : ℝ) + (hardWindowRadius C n : ℝ) := by
      linarith [habs.2]
    have hlo' : n ≤ (Φ γ).1 + hardWindowRadius C n := by exact_mod_cast hlo
    have hhi' : (Φ γ).1 ≤ n + hardWindowRadius C n := by exact_mod_cast hhi
    apply (hard_length_window_mem C n (Φ γ).1).2
    omega
  let D := {γ : SAW v n // (defectEdges ω γ).card = k}
  let W := {m : ℕ // m ∈ hardLengthWindow C n}
  let O := Σ m : W, {γ : SAW v m.val // isOpenWalk ω γ}
  let f : D → O := fun γ =>
    ⟨⟨(Φ γ.val).1, hwindow γ.val γ.property⟩,
      ⟨(Φ γ.val).2, (hopen γ.val γ.property).1⟩⟩
  have hcountD : Fintype.card D = defectCount ω v n k := by
    simp [D, defectCount, Fintype.card_subtype]
  have hcountO : (Fintype.card O : ℝ) =
      ∑ m ∈ hardLengthWindow C n, (sigma ω v m : ℝ) := by
    dsimp only [O]
    rw [Fintype.card_sigma, Nat.cast_sum]
    change (∑ x : (hardLengthWindow C n),
      (Fintype.card {γ : SAW v x.val // isOpenWalk ω γ} : ℝ)) = _
    have hs (m : ℕ) : Fintype.card {γ : SAW v m // isOpenWalk ω γ} = sigma ω v m := by
      simp [sigma, Fintype.card_subtype]
    simp_rw [hs]
    exact Finset.sum_coe_sort (hardLengthWindow C n) (fun m => (sigma ω v m : ℝ))
  have hcard (η : O) :
      (Fintype.card {x : D // f x = η} : ℝ) ≤
        Real.exp (C * (k : ℝ) * (logScale n)^4) := by
    let g : {x : D // f x = η} →
        {γ : SAW v n // γ ∈ repairFiber ω n v k Φ ⟨η.1.val, η.2.val⟩} := fun x =>
      ⟨x.val.val, by
        simp only [repairFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨x.val.property, ?_⟩
        have hx := congrArg (fun z : O => (⟨z.1.val, z.2.val⟩ : RepairWalk v)) x.property
        exact hx⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {γ : SAW v n //
        γ ∈ repairFiber ω n v k Φ ⟨η.1.val, η.2.val⟩} => z.val) hab
    have hle := Fintype.card_le_of_injective g hg
    have hle' : (Fintype.card {x : D // f x = η} : ℝ) ≤
        ((repairFiber ω n v k Φ ⟨η.1.val, η.2.val⟩).card : ℝ) := by
      exact_mod_cast (by simpa using hle)
    exact le_trans hle' (hfiber ⟨η.1.val, η.2.val⟩)
  calc
    (defectCount ω v n k : ℝ) =
        ∑ η : O, (Fintype.card {x : D // f x = η} : ℝ) := by
      rw [← hcountD]
      have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
      rw [Fintype.card_sigma] at hc
      exact_mod_cast hc.symm
    _ ≤ ∑ _η : O, Real.exp (C * (k : ℝ) * (logScale n)^4) := by
      apply Finset.sum_le_sum
      intro η _
      exact hcard η
    _ = Real.exp (C * (k : ℝ) * (logScale n)^4) *
        (∑ m ∈ hardLengthWindow C n, (sigma ω v m : ℝ)) := by
      rw [← hcountO]
      simp [mul_comm]

end Q23
#print axioms Q23.hard_repair_count_at_k
