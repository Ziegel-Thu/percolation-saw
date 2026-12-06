import SoftCore
import SoftDiagonal

open Filter MeasureTheory
open scoped Topology

namespace Q23

/-- A node with `q` leaves contributes at most a 3/4-power cost. -/
private lemma balanced_node_cost (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    Real.sqrt (((q*k:ℕ):ℝ) * Real.log (((q*k:ℕ):ℝ)+2)) ≤
      4 * Real.sqrt ((k:ℝ)*Real.log ((k:ℝ)+2)) * (q:ℝ)^(3/4:ℝ) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hk0 : (0:ℝ) < k := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have hlogk : 1 ≤ Real.log ((k:ℝ)+2) := by
    have hh := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    norm_num at hh
    calc
      1 ≤ Real.log 3 := hh
      _ ≤ Real.log ((k:ℝ)+2) := Real.log_le_log (by norm_num) (by linarith)
  have hsqrtq : 1 ≤ Real.sqrt (q:ℝ) := by
    simpa using Real.sqrt_le_sqrt hq1
  have hlogq : Real.log (q:ℝ) ≤ 2 * Real.sqrt (q:ℝ) := by
    have h := Real.log_le_rpow_div (le_of_lt hq0) (show (0:ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have harg : (q:ℝ)*(k:ℝ)+2 ≤ (q:ℝ)*((k:ℝ)+2) := by nlinarith
  have hlog : Real.log ((q:ℝ)*(k:ℝ)+2) ≤
      3 * Real.log ((k:ℝ)+2) * Real.sqrt (q:ℝ) := by
    have h := Real.log_le_log (show 0 < (q:ℝ)*(k:ℝ)+2 by positivity) harg
    rw [Real.log_mul (ne_of_gt hq0) (by positivity : (k:ℝ)+2 ≠ 0)] at h
    have hprod1 := mul_nonneg (sub_nonneg.mpr hlogk) (sub_nonneg.mpr hsqrtq)
    nlinarith
  have hR : 0 ≤ (q:ℝ)^(3/4:ℝ) := Real.rpow_nonneg hq0.le _
  have hRsq : ((q:ℝ)^(3/4:ℝ))^2 = (q:ℝ)*Real.sqrt (q:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hq0,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hS : 0 ≤ Real.sqrt ((k:ℝ)*Real.log ((k:ℝ)+2)) := Real.sqrt_nonneg _
  have hSsq : (Real.sqrt ((k:ℝ)*Real.log ((k:ℝ)+2)))^2 =
      (k:ℝ)*Real.log ((k:ℝ)+2) := Real.sq_sqrt (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (q:ℝ)*(k:ℝ) by positivity)
  have hL : 0 ≤ Real.sqrt ((q:ℝ)*(k:ℝ)*Real.log ((q:ℝ)*(k:ℝ)+2)) := Real.sqrt_nonneg _
  have hLsq : (Real.sqrt ((q:ℝ)*(k:ℝ)*Real.log ((q:ℝ)*(k:ℝ)+2)))^2 =
      (q:ℝ)*(k:ℝ)*Real.log ((q:ℝ)*(k:ℝ)+2) := by
    apply Real.sq_sqrt
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    nlinarith
  have hbound : Real.sqrt ((q:ℝ)*(k:ℝ)*Real.log ((q:ℝ)*(k:ℝ)+2)) ≤
      4 * Real.sqrt ((k:ℝ)*Real.log ((k:ℝ)+2)) * (q:ℝ)^(3/4:ℝ) := by
    have hpositive : 0 ≤ (k:ℝ)*Real.log ((k:ℝ)+2) * ((q:ℝ)*Real.sqrt (q:ℝ)) := by positivity
    have hsquared :
        (Real.sqrt ((q:ℝ)*(k:ℝ)*Real.log ((q:ℝ)*(k:ℝ)+2)))^2 ≤
        (4 * Real.sqrt ((k:ℝ)*Real.log ((k:ℝ)+2)) * (q:ℝ)^(3/4:ℝ))^2 := by
      rw [mul_pow, mul_pow, hSsq, hRsq, hLsq]
      nlinarith
    nlinarith [mul_nonneg hS hR]
  exact_mod_cast hbound

-- A quantitative concavity gap for 3/4-power, with balanced children.
private lemma balanced_rpow_gap (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxb : 4*x ≤ 3*(x+y)) (hyb : 4*y ≤ 3*(x+y)) :
    16*(x+y)^(3/4:ℝ) ≤ 15*(x^(3/4:ℝ) + y^(3/4:ℝ)) := by
  let n := x+y
  have hn : 0 < n := by dsimp [n]; positivity
  have hquarter (z : ℝ) (hz : 0 < z) (hzb : 4*z ≤ 3*n) :
      z^(1/4:ℝ) ≤ (15/16:ℝ) * n^(1/4:ℝ) := by
    have hratio : 0 ≤ z/n := by positivity
    have hbern := rpow_one_add_le_one_add_mul_self
      (s := z/n - 1) (by linarith) (p := (1/4:ℝ)) (by norm_num) (by norm_num)
    have hrat : z/n ≤ (3/4:ℝ) := (div_le_iff₀ hn).2 (by linarith)
    have hratpow : (z/n)^(1/4:ℝ) ≤ (15/16:ℝ) := by
      have heq : 1 + (z/n - 1) = z/n := by ring
      rw [heq] at hbern
      linarith
    have hmul := mul_le_mul_of_nonneg_right hratpow (Real.rpow_nonneg hn.le (1/4:ℝ))
    rw [Real.div_rpow hz.le hn.le] at hmul
    have hpos : 0 < n^(1/4:ℝ) := Real.rpow_pos_of_pos hn _
    field_simp at hmul
    linarith
  have hxq : x^(1/4:ℝ) ≤ (15/16:ℝ) * n^(1/4:ℝ) := hquarter x hx hxb
  have hyq : y^(1/4:ℝ) ≤ (15/16:ℝ) * n^(1/4:ℝ) := hquarter y hy hyb
  have hxmul : x^(3/4:ℝ) * x^(1/4:ℝ) = x := by
    rw [← Real.rpow_add hx, show (3/4:ℝ)+(1/4:ℝ) = 1 by norm_num, Real.rpow_one]
  have hymul : y^(3/4:ℝ) * y^(1/4:ℝ) = y := by
    rw [← Real.rpow_add hy, show (3/4:ℝ)+(1/4:ℝ) = 1 by norm_num, Real.rpow_one]
  have hnmul : n^(3/4:ℝ) * n^(1/4:ℝ) = n := by
    rw [← Real.rpow_add hn, show (3/4:ℝ)+(1/4:ℝ) = 1 by norm_num, Real.rpow_one]
  have hxl := mul_le_mul_of_nonneg_left hxq (Real.rpow_nonneg hx.le (3/4:ℝ))
  have hyl := mul_le_mul_of_nonneg_left hyq (Real.rpow_nonneg hy.le (3/4:ℝ))
  rw [hxmul] at hxl
  rw [hymul] at hyl
  have hbound : (16*n^(3/4:ℝ)) * n^(1/4:ℝ) ≤
      (15*(x^(3/4:ℝ)+y^(3/4:ℝ))) * n^(1/4:ℝ) := by
    rw [mul_assoc, hnmul]
    dsimp [n] at *
    nlinarith
  exact le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos hn (1/4:ℝ))

private lemma balanced_rpow_recurrence
    (f : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (hone : f 1 ≤ 0)
    (hsplit : ∀ n : ℕ, 2 ≤ n →
      f n ≤ f (n/2) + f (n-n/2) + D*(n:ℝ)^(3/4:ℝ)) :
    ∀ n : ℕ, 1 ≤ n → f n ≤ 32*D*n := by
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      f n ≤ 16*D*((n:ℝ) - (n:ℝ)^(3/4:ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        simpa using hone
      have hn2 : 2 ≤ n := by omega
      let a := n/2
      let b := n-n/2
      have ha : 1 ≤ a := by dsimp [a]; omega
      have hb : 1 ≤ b := by dsimp [b]; omega
      have han : a < n := by dsimp [a]; omega
      have hbn : b < n := by dsimp [b]; omega
      have hab : a+b = n := by dsimp [a,b]; omega
      have habound : 4*a ≤ 3*n := by dsimp [a]; omega
      have hbbound : 4*b ≤ 3*n := by dsimp [b]; omega
      have hgap : 16*(n:ℝ)^(3/4:ℝ) ≤
          15*((a:ℝ)^(3/4:ℝ) + (b:ℝ)^(3/4:ℝ)) := by
        have hg := balanced_rpow_gap (a:ℝ) (b:ℝ)
          (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast (show 0 < b by omega))
          (by rw [show (a:ℝ)+(b:ℝ) = n by exact_mod_cast hab]; exact_mod_cast habound)
          (by rw [show (a:ℝ)+(b:ℝ) = n by exact_mod_cast hab]; exact_mod_cast hbbound)
        have heq : (a:ℝ)+(b:ℝ) = n := by exact_mod_cast hab
        rw [heq] at hg
        exact hg
      have hparta := ih a han ha
      have hpartb := ih b hbn hb
      have hstep := hsplit n hn2
      change f n ≤ f a + f b + D*(n:ℝ)^(3/4:ℝ) at hstep
      have hcast : (a:ℝ)+(b:ℝ) = n := by exact_mod_cast hab
      have hgapD := mul_le_mul_of_nonneg_left hgap hD
      have hcastD := congrArg (fun z : ℝ => (16*D)*z) hcast
      have hpowD : 0 ≤ D*(n:ℝ)^(3/4:ℝ) := mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      nlinarith
  intro n hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hr : 0 ≤ (n:ℝ)^(3/4:ℝ) := Real.rpow_nonneg hn0 _
  have h := hstrong n hn
  nlinarith


/-- The balanced ⌊q/2⌋/⌈q/2⌉ tree, for every positive integer q, (5.13). -/
theorem soft_balanced_blocks_of_subadditive
    (hsubadditive : SoftAlmostSubadditive) : SoftBalancedBlocks := by
  obtain ⟨C, hC, hsub⟩ := hsubadditive
  refine ⟨128*C, by positivity, ?_⟩
  intro p β hβ k q hk hq
  let S := Real.sqrt ((k:ℝ) * Real.log ((k:ℝ)+2))
  let D := C * β * (4*S)
  let f : ℕ → ℝ := fun n => meanSoftLog p (n*k) β - n * meanSoftLog p k β
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h1 : f 1 ≤ 0 := by simp [f]
  have hsplit : ∀ n : ℕ, 2 ≤ n →
      f n ≤ f (n/2) + f (n-n/2) + D*(n:ℝ)^(3/4:ℝ) := by
    intro n hn
    have hdiv : 1 ≤ n/2 := by omega
    have hrem : 1 ≤ n-n/2 := by omega
    have hnadd : (n/2)*k + (n-n/2)*k = n*k := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hkle : 1 ≤ (n/2)*k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hkre : 1 ≤ (n-n/2)*k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hsplit' := hsub p β hβ ((n/2)*k) ((n-n/2)*k) hkle hkre
    have hlog : 0 ≤ Real.log (((n*k:ℕ):ℝ) + 2) := by
      apply Real.log_nonneg
      have : (0:ℝ) ≤ (n*k:ℕ) := Nat.cast_nonneg _
      linarith
    have hmin : ((min ((n/2)*k) ((n-n/2)*k) : ℕ) : ℝ) ≤ (n*k:ℕ) := by
      exact_mod_cast le_trans (min_le_left _ _) (by omega : (n/2)*k ≤ n*k)
    have hsqrt : Real.sqrt (((min ((n/2)*k) ((n-n/2)*k) : ℕ) : ℝ) *
        Real.log ((((n/2)*k:ℕ):ℝ) + (((n-n/2)*k:ℕ):ℝ) + 2)) ≤
        4*S*(n:ℝ)^(3/4:ℝ) := by
      have hcast : (((n/2)*k:ℕ):ℝ) + (((n-n/2)*k:ℕ):ℝ) = ((n*k:ℕ):ℝ) := by exact_mod_cast hnadd
      rw [hcast]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmin hlog)).trans (balanced_node_cost k n hk (by omega))
    have hfac : 0 ≤ C * β := mul_nonneg hC.le hβ.le
    have hs' := mul_le_mul_of_nonneg_left hsqrt hfac
    have hcast : (((n/2):ℕ):ℝ) + (((n-n/2):ℕ):ℝ) = (n:ℝ) := by exact_mod_cast (show n/2 + (n-n/2) = n by omega)
    have hcastMean := congrArg (fun z : ℝ => z * meanSoftLog p k β) hcast
    simp only [f] at *
    rw [hnadd] at hsplit'
    dsimp [D] at *
    nlinarith
  have hr := balanced_rpow_recurrence f D hD h1 hsplit q hq
  have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog : 0 ≤ Real.log ((k:ℝ)+2) := by apply Real.log_nonneg; linarith
  have hsidentity : S = (k:ℝ)*Real.sqrt (Real.log ((k:ℝ)+2)/k) := by
    dsimp [S]
    have hspos : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.2 hkpos
    have hs2 : Real.sqrt (k:ℝ) * Real.sqrt (k:ℝ) = k := Real.mul_self_sqrt hkpos.le
    rw [Real.sqrt_mul hkpos.le, Real.sqrt_div hlog]
    field_simp
    simp [pow_two, hs2]
  dsimp [f, D] at hr
  rw [hsidentity] at hr
  nlinarith

private lemma scale_error_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log ((n:ℝ)+2) / n)) atTop (𝓝 0) := by
  have harg : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 (by norm_num)).comp harg
  have hlog' : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+2) / n) atTop (𝓝 0) := by
    convert hlog using 1 <;> funext n <;> simp
  simpa using hlog'.sqrt

private lemma remainder_scale_bound (k n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((k:ℝ) * Real.log ((n:ℝ)+2)) / n ≤
      Real.sqrt k * Real.sqrt (Real.log ((n:ℝ)+2) / n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hlog : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
  have hsq : Real.sqrt (n:ℝ) ≤ n := by
    have a := Real.sqrt_le_sqrt hn1
    have b := Real.sq_sqrt hnpos.le
    have c := Real.sqrt_nonneg (n:ℝ)
    simp only [Real.sqrt_one] at a
    nlinarith
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div hlog]
  have h := div_le_div_of_nonneg_left (Real.sqrt_nonneg (Real.log ((n:ℝ)+2)))
    (Real.sqrt_pos.2 hnpos) hsq
  have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (k:ℝ))
  simpa [mul_div_assoc] using h'

private lemma progression_atTop (k r : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun q : ℕ => k*q+r) atTop atTop := by
  apply tendsto_atTop_mono (fun q => ?_) tendsto_id
  calc
    q = 1*q := by simp
    _ ≤ k*q := Nat.mul_le_mul_right q hk
    _ ≤ k*q+r := Nat.le_add_right _ _

private lemma progression_ratio_limit (a b : ℝ) (k r : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun q : ℕ => ((q:ℝ)*a+b) / ((k*q+r:ℕ):ℝ)) atTop
      (𝓝 (a/k)) := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h : Tendsto (fun x : ℝ => (a + b / x) / ((k:ℝ) + (r:ℝ) / x))
      atTop (𝓝 ((a + 0) / ((k:ℝ) + 0))) :=
    (tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop tendsto_id).div
      (tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop tendsto_id) (by simpa using hkpos.ne')
  have h' : Tendsto (fun x : ℝ => (x*a+b) / (x*(k:ℝ)+(r:ℝ))) atTop (𝓝 (a/k)) := by
    simp only [add_zero] at h
    refine h.congr' <| (eventually_ne_atTop 0).mono fun x hx => ?_
    simp only [add_div' _ _ _ hx, div_div_div_cancel_right₀ hx, mul_comm]
  have h'' := h'.comp tendsto_natCast_atTop_atTop
  convert h'' using 1 <;> funext q <;> simp [Nat.cast_add, Nat.cast_mul, mul_comm]

private lemma remainder_estimate (a : ℕ → ℝ) (K B : ℝ) (k q r : ℕ)
    (hK : 0 ≤ K) (hk : 1 ≤ k) (hq : 1 ≤ q) (hr : r < k)
    (hblock : a (k*q) ≤ (q:ℝ) * (a k + (k:ℝ)*B))
    (hsub : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      a (n+m) ≤ a n + a m + K * Real.sqrt ((min n m:ℕ) * Real.log ((n:ℝ) + m + 2))) :
    a (k*q+r) ≤ (q:ℝ) * (a k + (k:ℝ)*B) + |a r| +
      K * Real.sqrt ((k:ℝ) * Real.log (((k*q+r:ℕ):ℝ) + 2)) := by
  have hlog : 0 ≤ Real.log (((k*q+r:ℕ):ℝ) + 2) := by
    apply Real.log_nonneg
    have h : (0:ℝ) ≤ ((k*q+r:ℕ):ℝ) := Nat.cast_nonneg _
    linarith
  have herr : 0 ≤ K * Real.sqrt ((k:ℝ) * Real.log (((k*q+r:ℕ):ℝ) + 2)) :=
    mul_nonneg hK (Real.sqrt_nonneg _)
  by_cases hr0 : r = 0
  · subst r
    simp only [Nat.add_zero] at herr ⊢
    have := abs_nonneg (a 0)
    linarith
  · have hr1 : 1 ≤ r := by omega
    have hkq : 1 ≤ k*q := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    have hstep := hsub (k*q) r hkq hr1
    have hmin : ((min (k*q) r:ℕ):ℝ) ≤ k := by
      exact_mod_cast le_trans (min_le_right _ _) (Nat.le_of_lt hr)
    have hcast : (((k*q:ℕ):ℝ) + (r:ℝ) + 2) = (((k*q+r:ℕ):ℝ) + 2) := by push_cast; ring
    rw [hcast] at hstep
    have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmin hlog)
    have hcost := mul_le_mul_of_nonneg_left hsqrt hK
    have ha := le_abs_self (a r)
    linarith


/-- The arithmetic-progression form of the remainder estimate. -/
private lemma remainder_eventually_upper (a : ℕ → ℝ) (K B : ℝ) (k : ℕ)
    (hK : 0 ≤ K) (hk : 1 ≤ k)
    (hblock : ∀ q : ℕ, 1 ≤ q → a (k*q) ≤ (q:ℝ) * (a k + (k:ℝ)*B))
    (hsub : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      a (n+m) ≤ a n + a m + K * Real.sqrt ((min n m:ℕ) * Real.log ((n:ℝ) + m + 2)))
    (L : ℝ) (hL : a k / k + B < L) :
    ∀ᶠ n : ℕ in atTop, a n / n < L := by
  refine Eventually.atTop_of_arithmetic (by omega : k ≠ 0) fun r hr => ?_
  let A : ℝ := a k + (k:ℝ)*B
  let E : ℕ → ℝ := fun n => Real.sqrt (Real.log ((n:ℝ)+2) / n)
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hratio := progression_ratio_limit A |a r| k r hk
  have herr := scale_error_tendsto.comp (progression_atTop k r hk)
  have hlim := hratio.add (herr.const_mul (K * Real.sqrt (k:ℝ)))
  have hlim' : Tendsto
      (fun q : ℕ => ((q:ℝ)*A + |a r|) / ((k*q+r:ℕ):ℝ) +
        K * Real.sqrt (k:ℝ) * E (k*q+r)) atTop (𝓝 (a k / k + B)) := by
    convert hlim using 1 <;> simp [A, E, hkpos.ne', add_div, mul_div_cancel_left₀]
  filter_upwards [hlim'.eventually (gt_mem_nhds hL), eventually_ge_atTop 1] with q hqL hq
  have hN : 1 ≤ k*q+r := by
    have : 1 ≤ k*q := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hNpos : (0:ℝ) < ((k*q+r:ℕ):ℝ) := by exact_mod_cast (show 0 < k*q+r by omega)
  have hrem := remainder_estimate a K B k q r hK hk hq hr (hblock q hq) hsub
  have hdiv := div_le_div_of_nonneg_right hrem hNpos.le
  have hscale := remainder_scale_bound k (k*q+r) hN
  have hscale' := mul_le_mul_of_nonneg_left hscale hK
  dsimp [A, E] at *
  simp only [add_div, mul_div_assoc, mul_assoc] at hdiv hqL hscale'
  linarith

/-- Divide N=qk+r with 0≤r<k, obtain (5.16), then compare limsup/liminf.
The same absolute constant gives the finite-scale bound for every β. -/
theorem soft_mean_limits_of_balanced
    (hestimates : SoftMeanEstimates) (hsubadditive : SoftAlmostSubadditive)
    (hbalanced : SoftBalancedBlocks) : SoftMeanLimitData := by
  obtain ⟨C₀, hC₀, hsub⟩ := hsubadditive
  obtain ⟨C₁, hC₁, hblocks⟩ := hbalanced
  have hmain (p β : ℝ) (hβ : 0 < β) :
      Tendsto (fun n : ℕ => meanSoftLog p n β / (n:ℝ)) atTop
        (𝓝 (softFreeEnergy p β)) ∧
      ∀ k : ℕ, 1 ≤ k → softFreeEnergy p β ≤
        meanSoftLog p k β / k + C₁ * β * Real.sqrt (Real.log ((k:ℝ)+2) / k) := by
    let a : ℕ → ℝ := fun n => meanSoftLog p n β
    let u : ℕ → ℝ := fun n => a n / n
    let E : ℕ → ℝ := fun n => Real.sqrt (Real.log ((n:ℝ)+2) / n)
    let d : ℝ := C₁ * β
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hbelow : IsBoundedUnder (· ≥ ·) atTop u := by
      apply isBoundedUnder_of_eventually_ge (a := -β)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h := (hestimates.1 p β hβ n hn).1
      dsimp [u, a]
      apply (le_div_iff₀ hnpos).2
      simpa using h
    have habove : IsBoundedUnder (· ≤ ·) atTop u := by
      apply isBoundedUnder_of_eventually_le (a := Real.log 4 + Real.log 3)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0:ℝ) < n := by linarith
      have h := (hestimates.1 p β hβ n hn).2
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hmult := mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) hlog4
      dsimp [u, a]
      apply (div_le_iff₀ hnpos).2
      nlinarith
    have hupper (k : ℕ) (hk : 1 ≤ k) (L : ℝ) (hL : u k + d*E k < L) :
        ∀ᶠ n in atTop, u n < L := by
      have hsplit : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
          a (n+m) ≤ a n + a m + (C₀*β) * Real.sqrt
            ((min n m:ℕ) * Real.log ((n:ℝ) + m + 2)) := by
        intro n m hn hm
        exact hsub p β hβ n m hn hm
      have hblock : ∀ q : ℕ, 1 ≤ q → a (k*q) ≤ (q:ℝ)*(a k + (k:ℝ)*(d*E k)) := by
        intro q hq
        have h := hblocks p β hβ k q hk hq
        calc
          a (k*q) ≤ (q:ℝ) * a k + C₁ * (q:ℝ) * k * β * E k := by
            simpa only [a, E, Nat.mul_comm] using h
          _ = (q:ℝ)*(a k + (k:ℝ)*(d*E k)) := by dsimp [d]; ring
      exact remainder_eventually_upper a (C₀*β) (d*E k) k
        (mul_nonneg hC₀.le hβ.le) hk hblock hsplit L hL
    let F : ℝ := Filter.liminf u atTop
    have hlim : Tendsto u atTop (𝓝 F) := by
      apply tendsto_order.2
      constructor
      · intro l hl
        exact eventually_lt_of_lt_liminf hl hbelow
      · intro L hL
        let ε : ℝ := (L-F)/3
        have hε : 0 < ε := by dsimp [ε]; linarith
        have hfreq : ∃ᶠ k in atTop, u k < F + ε :=
          frequently_lt_of_liminf_lt habove.isCobounded_ge (by dsimp [F]; linarith)
        have herr : ∀ᶠ k in atTop, d*E k < ε := by
          have h := scale_error_tendsto.const_mul d
          have h' : Tendsto (fun k : ℕ => d*E k) atTop (𝓝 0) := by simpa [E] using h
          exact h'.eventually (gt_mem_nhds hε)
        obtain ⟨k, ⟨⟨hku, hke⟩, hk⟩⟩ :=
          ((hfreq.and_eventually herr).and_eventually (eventually_ge_atTop 1)).exists
        apply hupper k hk L
        dsimp [ε] at *
        linarith
    have hfinite (k : ℕ) (hk : 1 ≤ k) : F ≤ u k + d*E k := by
      apply le_of_forall_gt_imp_ge_of_dense
      intro L hL
      exact le_of_tendsto hlim ((hupper k hk L hL).mono fun _ h => h.le)
    constructor
    · simpa [u, a, F, softFreeEnergy] using hlim
    · intro k hk
      simpa [u, a, d, E, F, softFreeEnergy] using hfinite k hk
  constructor
  · intro p β hβ
    exact (hmain p β hβ).1
  · refine ⟨C₁, hC₁, ?_⟩
    intro p β hβ k hk
    have h := (hmain p β hβ).2 k hk
    linarith

/-- Proposition 5.3, (5.9)–(5.16), with the actual balanced block proof input. -/
theorem soft_mean_limits_of_estimates_subadditive
    (hestimates : SoftMeanEstimates) (hsubadditive : SoftAlmostSubadditive) :
    SoftMeanLimitData :=
  soft_mean_limits_of_balanced hestimates hsubadditive
    (soft_balanced_blocks_of_subadditive hsubadditive)

/-- Fixed-temperature Borel–Cantelli, with a countable intersection over roots. -/
theorem soft_fixed_temperature_of_concentration_mean
    (hconcentration : SoftConcentrationBound) (hmean : SoftMeanLimitData) :
    SoftFixedTemperatureLimit := by
  intro p β hβ
  have htail (ε : ℝ) (hε : 0 < ε) :
      Summable (fun n : ℕ =>
        8 * Real.exp (-(ε ^ 2) * (n : ℝ) / (32 * β ^ 2))) := by
    have hneg : -(ε ^ 2) / (32 * β ^ 2) < 0 := by
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hε)) (by positivity)
    have hsum := (Real.summable_exp_nat_mul_iff.mpr hneg).mul_left 8
    have heq : (fun n : ℕ => 8 * Real.exp (-(ε ^ 2) * (n : ℝ) / (32 * β ^ 2))) =
        (fun n : ℕ => 8 * Real.exp ((n : ℝ) * (-(ε ^ 2) / (32 * β ^ 2)))) := by
      funext n
      congr 2
      ring
    rw [heq]
    exact hsum
  have hfluct := soft_fluctuations_of_summable_tails hconcentration (fun _ => β)
    (fun _ => hβ) htail p
  filter_upwards [hfluct] with ω hω
  intro v
  have h := (hω v).add (hmean.1 p β hβ)
  simpa only [sub_div, sub_add_cancel, zero_add] using h

end Q23
#print axioms Q23.soft_balanced_blocks_of_subadditive
#print axioms Q23.soft_mean_limits_of_balanced
#print axioms Q23.soft_fixed_temperature_of_concentration_mean
