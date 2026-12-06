import RepairBandSupplyData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter

namespace Q23.Repair

/-- The coarse half-widths in manuscript §4.1, with its real inner radius
rounded once, into a coarse shell index. -/
noncomputable def uniformSupplyInner (L q : ℕ) (H : ℝ) : ℕ :=
  q + 3 + ⌈H / (20 * (L : ℝ))⌉₊

noncomputable def uniformSupplyOuter (L m q : ℕ) (H : ℝ) : ℕ :=
  uniformSupplyInner L q H + 2 * (m - 1)

/-- Translation by x and dilation by the literal manuscript mesh length. -/
def uniformSupplySite (L : ℕ) (x u : Vertex) : Vertex :=
  (x.1 + 20 * (L : ℤ) * u.1, x.2 + 20 * (L : ℤ) * u.2)

/-- Physical outer allowance, before comparing to the uniform log-squared bound. -/
noncomputable def uniformSupplyRadius (L m q : ℕ) (H : ℝ) : ℝ :=
  20 * (L : ℝ) * uniformSupplyOuter L m q H + 2 * (L : ℝ)

theorem uniformSupply_window_numeric (L m q : ℕ) (H : ℝ)
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hH : 0 ≤ H) :
    H < 20 * (L : ℝ) * uniformSupplyInner L q H - 2 * (L : ℝ) - 1 ∧
      uniformSupplyRadius L m q H ≤ H + 50 * (L : ℝ) * ((m : ℝ) + q + 3) := by
  let D : ℝ := 20 * (L : ℝ)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hD : 0 < D := by positivity
  have hceil : H ≤ D * (⌈H / D⌉₊ : ℝ) := by
    have hh := (div_le_iff₀ hD).mp (Nat.le_ceil (H / D))
    linarith
  have hceil' : D * (⌈H / D⌉₊ : ℝ) < H + D := by
    have hh := Nat.ceil_lt_add_one (div_nonneg hH hD.le)
    have hh' := (lt_div_iff₀ hD).mp (show (⌈H / D⌉₊ : ℝ) < (H + D) / D from by
      rwa [add_div, div_self hD.ne'])
    linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 ≤ (q : ℝ) := by positivity
  have hsize : 0 ≤ (L : ℝ) * (q : ℝ) := mul_nonneg (by positivity) hq
  have hlm : (L : ℝ) ≤ (L : ℝ) * m := by nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) - 1 by linarith) (show 0 ≤ (L:ℝ) by positivity)]
  change H < D * uniformSupplyInner L q H - 2 * (L:ℝ) - 1 ∧ _
  unfold uniformSupplyRadius uniformSupplyOuter uniformSupplyInner
  push_cast [Nat.cast_sub hm]
  change _ ∧ D * ((q:ℝ) + 3 + (⌈H/D⌉₊:ℝ) + 2 * ((m:ℝ) - 1)) + 2 * (L:ℝ) ≤ _
  constructor <;> dsimp [D] at * <;> nlinarith only [hceil,hceil',hsize,hL',hlm]

/-- All required coarse centers, *including translations*, lie in the one
common event's center set. This estimate does not discretize or union over H. -/
theorem uniformSupply_center_box (L m q n : ℕ) (H : ℝ) (x u : Vertex)
    (hx : x ∈ box (0, 0) (2 * (n : ℝ)))
    (hu : u ∈ box (0, 0) (uniformSupplyOuter L m q H))
    (hR : uniformSupplyRadius L m q H ≤ 2 * (n : ℝ)) :
    uniformSupplySite L x u ∈ box (0, 0) (4 * (n : ℝ)) := by
  simp only [box, Set.mem_setOf_eq, Int.cast_zero, sub_zero] at hx hu ⊢
  have hL : 0 ≤ 20 * (L : ℝ) := by positivity
  have hR' : 20 * (L : ℝ) * uniformSupplyOuter L m q H ≤ 2 * (n : ℝ) := by
    unfold uniformSupplyRadius at hR
    linarith [Nat.cast_nonneg (α := ℝ) L]
  constructor
  · change |((x.1 + 20 * (L : ℤ) * u.1 : ℤ) : ℝ)| ≤ _
    push_cast
    calc
      _ ≤ |(x.1 : ℝ)| + |20 * (L : ℝ) * (u.1 : ℝ)| := abs_add_le _ _
      _ ≤ 2 * (n : ℝ) + 20 * (L : ℝ) * uniformSupplyOuter L m q H := by
        rw [abs_mul, abs_of_nonneg hL]
        exact add_le_add hx.1 (mul_le_mul_of_nonneg_left hu.1 hL)
      _ ≤ _ := by linarith
  · change |((x.2 + 20 * (L : ℤ) * u.2 : ℤ) : ℝ)| ≤ _
    push_cast
    calc
      _ ≤ |(x.2 : ℝ)| + |20 * (L : ℝ) * (u.2 : ℝ)| := abs_add_le _ _
      _ ≤ 2 * (n : ℝ) + 20 * (L : ℝ) * uniformSupplyOuter L m q H := by
        rw [abs_mul, abs_of_nonneg hL]
        exact add_le_add hx.2 (mul_le_mul_of_nonneg_left hu.2 hL)
      _ ≤ _ := by linarith

/-- The single logarithmic scale works simultaneously for all H, m, q.
The two conclusions are the physical margin and the center-budget estimate. -/
theorem uniformSupply_eventually_window (a B₀ : ℝ) (ha : 0 < a) (hB₀ : 0 < B₀)
    (L : ℕ → ℕ)
    (hL : ∀ n, 1 ≤ L n)
    (hscale : ∀ n, (L n : ℝ) ≤ a * Real.log ((n : ℝ) + 2) + 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ H : ℝ, 0 ≤ H → H ≤ (n : ℝ) →
      ∀ m q : ℕ, 2 ≤ m → 2 ≤ q → ((m + q : ℕ) : ℝ) ≤ B₀ * Real.log ((n : ℝ) + 2) →
        uniformSupplyRadius (L n) m q H ≤ H + (bandExtraRadius C n : ℝ) ∧
        uniformSupplyRadius (L n) m q H ≤ 2 * (n : ℝ) := by
  let C : ℝ := 50 * (a + 4) * (B₀ + 3)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hx
  have hlittle := (isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num)).comp_tendsto hx
  have hsmall := hlittle.bound (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [hlog.eventually_ge_atTop 1, hsmall, eventually_ge_atTop (2 : ℕ)]
    with n hlog₁ hs hn H hH hHn m q hm hq hcounts
  simp only [Function.comp_apply] at hlog₁ hs
  rw [Real.rpow_two, Real.rpow_one,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 2)] at hs
  let l := Real.log ((n : ℝ) + 2)
  have hl : 1 ≤ l := hlog₁
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hCsmall : C * l ^ 2 ≤ (n : ℝ) := by
    have hh : l ^ 2 * (2 * C) ≤ (n : ℝ) + 2 := by
      apply (le_div_iff₀ (show 0 < 2 * C by positivity)).mp
      simpa [l, one_div, div_eq_mul_inv, mul_comm] using hs
    nlinarith only [hh, hN]
  have hsc : (L n : ℝ) ≤ (a + 4) * l := by
    have hh := hscale n
    change (L n : ℝ) ≤ a * l + 4 at hh
    nlinarith
  have hco : (m : ℝ) + q + 3 ≤ (B₀ + 3) * l := by
    push_cast at hcounts
    change (m : ℝ) + q ≤ B₀ * l at hcounts
    nlinarith
  have hbound : 50 * (L n : ℝ) * ((m : ℝ) + q + 3) ≤ C * l ^ 2 := by
    calc
      _ ≤ 50 * ((a + 4) * l) * ((B₀ + 3) * l) := by gcongr
      _ = C * l ^ 2 := by dsimp [C]; ring
  have hwidth := (uniformSupply_window_numeric (L n) m q H (hL n) (by omega) hH).2
  have hceil : C * l ^ 2 ≤ (bandExtraRadius C n : ℝ) := Nat.le_ceil _
  constructor <;> linarith

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_window_numeric
#print axioms Q23.Repair.uniformSupply_center_box
#print axioms Q23.Repair.uniformSupply_eventually_window
