import RepairHarrisCommonExitAngularStart
import RepairHarrisCommonExitExteriorPaths

open Set
namespace Q23.RepairPercolation.Harris
open Q23.Repair.AnnularSlit
noncomputable section

def clockComplex (p : ExitPlane) : ℂ := ⟨p.1,-p.2⟩
def clockEnergy (p : ExitPlane) : ℝ := p.1^2+p.2^2

theorem clockComplex_continuous : Continuous clockComplex :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : ExitPlane => (p.1,-p.2)) by fun_prop)

theorem clockEnergy_continuous : Continuous clockEnergy := by unfold clockEnergy; fun_prop

theorem clockComplex_injective : Function.Injective clockComplex := by
  intro p q h
  exact Prod.ext (congrArg Complex.re h) (neg_injective (congrArg Complex.im h))

theorem clockEnergy_eq (p : ExitPlane) : ‖clockComplex p‖^2 = clockEnergy p := by
  rw [← Complex.normSq_eq_norm_sq]
  change p.1*p.1+(-p.2)*(-p.2) = p.1^2+p.2^2
  ring

theorem clockComplex_norm_eq {p : ExitPlane} {r : ℝ} (hr : 0 ≤ r)
    (hp : clockEnergy p = r^2) : ‖clockComplex p‖ = r := by
  have h := clockEnergy_eq p
  rw [hp] at h
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id
    (fun e => by linarith [norm_nonneg (clockComplex p)])

def clockPolar (p : ExitPlane) (hp : clockComplex p ≠ 0) : Circle :=
  ⟨clockComplex p / (‖clockComplex p‖ : ℂ), by
    change clockComplex p / (‖clockComplex p‖ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hp)]⟩

theorem clockPolar_boundary {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hp : clockComplex (clockwisePoint r θ) ≠ 0) :
    clockPolar (clockwisePoint r θ) hp = Circle.exp θ := by
  have en : clockEnergy (clockwisePoint r θ) = r^2 := by
    unfold clockEnergy clockwisePoint
    change (r * Real.cos θ)^2+(-(r * Real.sin θ))^2 = r^2
    nlinarith [congrArg (fun x : ℝ => r^2*x) (Real.cos_sq_add_sin_sq θ)]
  apply Subtype.ext
  change clockComplex (clockwisePoint r θ) / (‖clockComplex (clockwisePoint r θ)‖ : ℂ) =
    Complex.exp ((θ : ℂ)*Complex.I)
  rw [clockComplex_norm_eq hr.le en,Complex.exp_mul_I]
  apply Complex.ext
  · simp [clockComplex,clockwisePoint,Complex.div_ofReal_re,Complex.mul_re,hr.ne',← Complex.ofReal_cos]
  · simp [clockComplex,clockwisePoint,Complex.div_ofReal_im,Complex.mul_im,hr.ne',← Complex.ofReal_sin]

/-- The single cylindrical chart remembers the actual physical point,
so separated physical carriers remain separated after lifting. -/
theorem clockPolar_energy_injective {p q : ExitPlane} {hp : clockComplex p ≠ 0}
    {hq : clockComplex q ≠ 0} (ha : clockPolar p hp = clockPolar q hq)
    (he : clockEnergy p = clockEnergy q) : p = q := by
  have hn := clockComplex_norm_eq (norm_nonneg (clockComplex q)) (he.trans (clockEnergy_eq q).symm)
  have ht := congrArg Subtype.val ha
  change clockComplex p / (‖clockComplex p‖ : ℂ) = clockComplex q / (‖clockComplex q‖ : ℂ) at ht
  rw [hn] at ht
  exact clockComplex_injective ((div_left_inj' (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq))).mp ht)

theorem clockComplex_ne_zero {p : ExitPlane} {r : ℝ} (hr : 0 < r)
    (hp : r^2 ≤ clockEnergy p) : clockComplex p ≠ 0 := by
  intro h
  have e := clockEnergy_eq p
  rw [h,norm_zero] at e
  nlinarith

def clockHeight (r R : ℝ) (p : ExitPlane) : ℝ :=
  (clockEnergy p-r^2)/(R^2-r^2)

/-- A connector bounded by the physical annulus, wired into the
fixed orientated circle-and-height chart. -/
def cylinderOfAnnularPath {x y : ExitPlane} {r R : ℝ}
    (hr : 0 < r) (hR : r < R) (p : Path x y)
    (hx : clockEnergy x = r^2) (hy : clockEnergy y = R^2)
    (H : ∀ t, r^2 ≤ clockEnergy (p t) ∧ clockEnergy (p t) ≤ R^2) : CylinderPath where
  angle := ⟨fun t => clockPolar (p t) (clockComplex_ne_zero hr (H t).1),
    (((clockComplex_continuous.comp p.continuous).div
      (Complex.continuous_ofReal.comp ((clockComplex_continuous.comp p.continuous).norm))
      (fun t => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (clockComplex_ne_zero hr (H t).1)))).subtype_mk _)⟩
  height := ⟨fun t => clockHeight r R (p t), by unfold clockHeight; exact ((clockEnergy_continuous.comp p.continuous).sub continuous_const).div_const _⟩
  start_height := by change clockHeight r R (p 0) = 0; rw [p.source]; simp [clockHeight,hx]
  finish_height := by
    change clockHeight r R (p 1) = 1
    rw [p.target]
    have hd : 0 < R^2-r^2 := by nlinarith
    simp [clockHeight,hy,hd.ne']
  in_height t := by
    change 0 ≤ (clockEnergy (p t)-r^2)/(R^2-r^2) ∧ (clockEnergy (p t)-r^2)/(R^2-r^2) ≤ 1
    have hd : 0 < R^2-r^2 := by nlinarith
    exact ⟨div_nonneg (sub_nonneg.mpr (H t).1) hd.le,(div_le_one hd).mpr (by linarith [(H t).2])⟩

theorem cylinderOfAnnularPath_separated {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {a b c d : ExitPlane} (p : Path a b) (q : Path c d)
    (ha : clockEnergy a = r^2) (hb : clockEnergy b = R^2)
    (hc : clockEnergy c = r^2) (hd : clockEnergy d = R^2)
    (hp : ∀ t, r^2 ≤ clockEnergy (p t) ∧ clockEnergy (p t) ≤ R^2)
    (hq : ∀ t, r^2 ≤ clockEnergy (q t) ∧ clockEnergy (q t) ≤ R^2)
    (sep : Disjoint (range p) (range q)) :
    (cylinderOfAnnularPath hr hR p ha hb hp).Separated (cylinderOfAnnularPath hr hR q hc hd hq) := by
  intro t u he ha
  change clockHeight r R (p t) = clockHeight r R (q u) at ha
  have hn : R^2-r^2 ≠ 0 := ne_of_gt (by nlinarith)
  have hh : clockEnergy (p t) = clockEnergy (q u) := by
    unfold clockHeight at ha
    linarith [(div_left_inj' hn).mp ha]
  have heq : p t = q u := clockPolar_energy_injective (hp := clockComplex_ne_zero hr (hp t).1)
    (hq := clockComplex_ne_zero hr (hq u).1) he hh
  exact Set.disjoint_left.mp sep (mem_range_self t) ⟨u,heq.symm⟩

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.cylinderOfAnnularPath_separated
#print axioms Q23.RepairPercolation.Harris.clockPolar_boundary
