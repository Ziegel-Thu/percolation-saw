import RepairPlanarInvarianceWork

namespace Q23.Repair
open Set
noncomputable section

abbrev ParameterSquare := UnitInterval × UnitInterval

def squareBoundary (p : ParameterSquare) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

private def clip (t : ℝ) : UnitInterval := Set.projIcc 0 1 (by norm_num) t

private theorem clip_continuous : Continuous clip := by
  unfold clip
  exact continuous_projIcc

private theorem clip_val_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (clip x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem _ hx)

private theorem clip_eq_interior {x : ℝ} {y : UnitInterval} (h₀ : 0 < (y:ℝ))
    (h₁ : (y:ℝ) < 1) (h : clip x = y) : x = y := by
  have he := congrArg (fun t : UnitInterval => (t:ℝ)) h
  change max 0 (min 1 x) = (y:ℝ) at he
  rcases le_or_gt x 0 with hx|hx
  · rw [min_eq_right (by linarith),max_eq_left hx] at he
    linarith
  rcases le_or_gt x 1 with hx'|hx'
  · simpa only [min_eq_right hx',max_eq_right hx.le] using he
  · rw [min_eq_left hx'.le,max_eq_right (by norm_num)] at he
    linarith

private def sqRay (c : ParameterSquare) (r : ℝ) (z : Circle) : ParameterSquare :=
  (clip ((c.1:ℝ) + r*(z:ℂ).re), clip ((c.2:ℝ) + r*(z:ℂ).im))

private theorem sqRay_cont (c : ParameterSquare) {X : Type*} [TopologicalSpace X]
    {r : X → ℝ} {z : X → Circle} (hr : Continuous r) (hz : Continuous z) :
    Continuous (fun x => sqRay c (r x) (z x)) := by
  unfold sqRay
  have hz' : Continuous (fun x => (z x:ℂ)) := continuous_subtype_val.comp hz
  exact (clip_continuous.comp (continuous_const.add (hr.mul (Complex.continuous_re.comp hz')))).prodMk
    (clip_continuous.comp (continuous_const.add (hr.mul (Complex.continuous_im.comp hz'))))

private theorem sqRay_two_boundary (c : ParameterSquare) (z : Circle) : squareBoundary (sqRay c 2 z) := by
  classical
  by_contra H
  let x := (c.1:ℝ) + 2*(z:ℂ).re
  let y := (c.2:ℝ) + 2*(z:ℂ).im
  have hc : ∀ t : ℝ, clip t ≠ 0 → clip t ≠ 1 → 0 < t ∧ t < 1 := by
    intro t h₀ h₁
    constructor
    · exact lt_of_not_ge (fun h => h₀ (Set.projIcc_of_le_left _ h))
    · exact lt_of_not_ge (fun h => h₁ (Set.projIcc_of_right_le _ h))
  have hx := hc x (fun h => H (Or.inl h)) (fun h => H (Or.inr (Or.inl h)))
  have hy := hc y (fun h => H (Or.inr (Or.inr (Or.inl h))))
    (fun h => H (Or.inr (Or.inr (Or.inr h))))
  dsimp [x] at hx
  dsimp [y] at hy
  have ha : -(1:ℝ)/2 ≤ (z:ℂ).re ∧ (z:ℂ).re ≤ 1/2 := by
    constructor <;> linarith [c.1.2.1,c.1.2.2,hx.1,hx.2]
  have hb : -(1:ℝ)/2 ≤ (z:ℂ).im ∧ (z:ℂ).im ≤ 1/2 := by
    constructor <;> linarith [c.2.2.1,c.2.2.2,hy.1,hy.2]
  have hsq := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hsq
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (by linarith [ha.1] : 0 ≤ (z:ℂ).re+1/2),
    mul_nonneg (sub_nonneg.mpr hb.2) (by linarith [hb.1] : 0 ≤ (z:ℂ).im+1/2)]

private theorem sqRay_ne_center {c : ParameterSquare} (hc : 0 < (c.1:ℝ) ∧ (c.1:ℝ) < 1 ∧
    0 < (c.2:ℝ) ∧ (c.2:ℝ) < 1)
    {r : ℝ} (hr : 0 < r) (z : Circle) : sqRay c r z ≠ c := by
  intro h
  have hx := clip_eq_interior hc.1 hc.2.1 (congrArg Prod.fst h)
  have hy := clip_eq_interior hc.2.2.1 hc.2.2.2 (congrArg Prod.snd h)
  have hx₀ : r*(z:ℂ).re = 0 := by linarith
  have hy₀ : r*(z:ℂ).im = 0 := by linarith
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, (mul_eq_zero.mp hx₀).resolve_left hr.ne',
    (mul_eq_zero.mp hy₀).resolve_left hr.ne'] at hn
  norm_num at hn

private theorem sqRay_small {c : ParameterSquare} (hc : 0 < (c.1:ℝ) ∧ (c.1:ℝ) < 1 ∧
    0 < (c.2:ℝ) ∧ (c.2:ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 2 ∧ ∀ z : Circle,
      ((sqRay c ε z).1:ℝ) = (c.1:ℝ) + ε*(z:ℂ).re ∧
      ((sqRay c ε z).2:ℝ) = (c.2:ℝ) + ε*(z:ℂ).im := by
  let ε := min (min (c.1:ℝ) (1-(c.1:ℝ))) (min (c.2:ℝ) (1-(c.2:ℝ)))
  have hp : 0 < ε := lt_min (lt_min hc.1 (by linarith [hc.2.1]))
    (lt_min hc.2.2.1 (by linarith [hc.2.2.2]))
  have hx₀ : ε ≤ (c.1:ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hx₁ : ε ≤ 1-(c.1:ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hy₀ : ε ≤ (c.2:ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hy₁ : ε ≤ 1-(c.2:ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hp,by linarith [hc.2.1],fun z => ⟨clip_val_of_mem ⟨?_,?_⟩,clip_val_of_mem ⟨?_,?_⟩⟩⟩
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  all_goals
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    have hx : -(1:ℝ) ≤ (z:ℂ).re ∧ (z:ℂ).re ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg ((z:ℂ).re+1), sq_nonneg ((z:ℂ).re-1),
        sq_nonneg (z:ℂ).im]
    have hy : -(1:ℝ) ≤ (z:ℂ).im ∧ (z:ℂ).im ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg ((z:ℂ).im+1), sq_nonneg ((z:ℂ).im-1),
        sq_nonneg (z:ℂ).re]
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hp.le, mul_le_mul_of_nonneg_left hx.2 hp.le,
      mul_le_mul_of_nonneg_left hy.1 hp.le, mul_le_mul_of_nonneg_left hy.2 hp.le]

private theorem direction_congr {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x = y) : PlanarInvariance.direction x hx = PlanarInvariance.direction y hy := by
  subst y
  rfl

private theorem boundary_phase_of_base
    (H : UnitInterval × ParameterSquare → ℂ) (hH : Continuous H)
    (hB : ∀ (t : UnitInterval) (p : ParameterSquare), squareBoundary p → H (t,p) ≠ 0)
    (c : ParameterSquare) (hn : ∀ p, H (0,p) ≠ 0) :
    ∃ l : C(Circle,ℝ), ∀ z,
      Circle.exp (l z) = PlanarInvariance.direction (H (1,sqRay c 2 z))
        (hB _ _ (sqRay_two_boundary c z)) := by
  let R : UnitInterval × Circle → ℂ := fun (t,z) => H (0, sqRay c (2*(t:ℝ)) z)
  have hR : Continuous R := hH.comp (continuous_const.prodMk
    (sqRay_cont c (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) continuous_snd))
  have hRn (p : UnitInterval × Circle) : R p ≠ 0 := hn _
  let l : C(Circle, ℝ) := ⟨fun _ => Complex.arg
    (PlanarInvariance.direction (R (0,1)) (hRn (0,1)) : ℂ), continuous_const⟩
  have h0 (z : Circle) : Circle.exp (l z) = PlanarInvariance.direction (R (0,z)) (hRn (0,z)) := by
    have h : R (0,z) = R (0,1) := by simp [R,sqRay]
    exact (Circle.exp_arg _).trans (direction_congr _ _ h.symm)
  obtain ⟨m,hm⟩ := PlanarInvariance.phase_transport R hR hRn l h0
  let S : UnitInterval × Circle → ℂ := fun (t,z) => H (t,sqRay c 2 z)
  have hS : Continuous S := hH.comp (continuous_fst.prodMk
    (sqRay_cont c continuous_const continuous_snd))
  have hSn (p : UnitInterval × Circle) : S p ≠ 0 := hB _ _ (sqRay_two_boundary c p.2)
  have hm' (z : Circle) : Circle.exp (m z) = PlanarInvariance.direction (S (0,z)) (hSn (0,z)) := by
    have h : R (1,z) = S (0,z) := by change H (0,sqRay c (2*(↑(1:UnitInterval):ℝ)) z) = _; norm_num [S]
    exact (hm z).trans (direction_congr _ _ h)
  exact PlanarInvariance.phase_transport S hS hSn m hm'

private theorem affine_boundary_phase_impossible
    (G : ParameterSquare → ℂ) (hG : Continuous G)
    (c : ParameterSquare)
    (hc : 0 < (c.1:ℝ) ∧ (c.1:ℝ) < 1 ∧ 0 < (c.2:ℝ) ∧ (c.2:ℝ) < 1)
    (L : ℝ × ℝ →ₗ[ℝ] ℂ) (hL : Function.Injective L)
    (hAff : ∀ p : ParameterSquare, G p = L ((p.1:ℝ)-(c.1:ℝ),(p.2:ℝ)-(c.2:ℝ)))
    (hGn : ∀ z, G (sqRay c 2 z) ≠ 0)
    (n : C(Circle,ℝ))
    (hn' : ∀ z, Circle.exp (n z) = PlanarInvariance.direction (G (sqRay c 2 z)) (hGn z)) :
    False := by
  obtain ⟨ε,hε,he2,he⟩ := sqRay_small hc
  let ρ : UnitInterval → ℝ := fun t => 2 + (t:ℝ)*(ε-2)
  have hρ (t : UnitInterval) : 0 < ρ t := by
    dsimp [ρ]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr he2)]
  let V : UnitInterval × Circle → ℂ := fun (t,z) => G (sqRay c (ρ t) z)
  have hV : Continuous V := hG.comp
    (sqRay_cont c ((show Continuous ρ from continuous_const.add (continuous_subtype_val.mul continuous_const)).comp continuous_fst) continuous_snd)
  have hVn (p : UnitInterval × Circle) : V p ≠ 0 := by
    intro hp
    change G (sqRay c (ρ p.1) p.2) = 0 at hp
    rw [hAff,← L.map_zero] at hp
    have h := hL hp
    have hh : sqRay c (ρ p.1) p.2 = c := by
      apply Prod.ext <;> apply Subtype.ext
      · have h1 := congrArg Prod.fst h
        change ((sqRay c (ρ p.1) p.2).1:ℝ)-(c.1:ℝ) = 0 at h1
        linarith
      · have h2 := congrArg Prod.snd h
        change ((sqRay c (ρ p.1) p.2).2:ℝ)-(c.2:ℝ) = 0 at h2
        linarith
    exact sqRay_ne_center hc (hρ _) _ hh
  have hn'' (z : Circle) : Circle.exp (n z) = PlanarInvariance.direction (V (0,z)) (hVn (0,z)) := by
    have h : G (sqRay c 2 z) = V (0,z) := by change G (sqRay c 2 z) = G (sqRay c (ρ 0) z); simp [ρ]
    exact (hn' z).trans (direction_congr _ _ h)
  obtain ⟨v,hv⟩ := PlanarInvariance.phase_transport V hV hVn n hn''
  let e : Circle → UnitInterval × Circle := fun z => (1,z)
  have hec : Continuous e := continuous_const.prodMk continuous_id
  let d : UnitInterval × Circle → Circle := fun p => PlanarInvariance.direction (V p) (hVn p)
  have hdc : Continuous d := PlanarInvariance.continuous_direction V hV hVn
  let g : C(Circle, Circle) := ⟨d ∘ e,hdc.comp hec⟩
  have Vsmall (z : Circle) :
      V (1,z) = L (ε*(z:ℂ).re,ε*(z:ℂ).im) := by
    have hρ1 : ρ 1 = ε := by simp [ρ]
    simp only [V,hρ1,hAff,(he z).1,(he z).2,add_sub_cancel_left]
  have odd (z : Circle) : g (-z) = -g z := by

    have hh : V (1,-z) = -V (1,z) := by
      rw [Vsmall,Vsmall,← L.map_neg]
      congr 1
      simp [mul_neg]
    change PlanarInvariance.direction (V (1,-z)) (hVn (1,-z)) = -PlanarInvariance.direction (V (1,z)) (hVn (1,z))
    exact (direction_congr _ (neg_ne_zero.mpr (hVn (1,z))) hh).trans
      (PlanarInvariance.direction_neg _ (hVn (1,z)))
  exact PlanarInvariance.odd_not_hasLog g odd ⟨v,hv⟩

/-- A homotopy without zeros on the four parameter edges cannot connect an
everywhere nonzero map to a nonsingular affine map with an interior zero. -/
theorem square_homotopy_zero (H : UnitInterval × ParameterSquare → ℂ) (hH : Continuous H)
    (hB : ∀ (t : UnitInterval) (p : ParameterSquare), squareBoundary p → H (t,p) ≠ 0)
    (c : ParameterSquare) (hc : 0 < (c.1:ℝ) ∧ (c.1:ℝ) < 1 ∧ 0 < (c.2:ℝ) ∧ (c.2:ℝ) < 1)
    (L : ℝ × ℝ →ₗ[ℝ] ℂ) (hL : Function.Injective L)
    (hAff : ∀ p : ParameterSquare, H (1,p) = L ((p.1:ℝ)-(c.1:ℝ),(p.2:ℝ)-(c.2:ℝ))) :
    ∃ p : ParameterSquare, H (0,p) = 0 := by
  classical
  by_contra! hn
  obtain ⟨n,hn'⟩ := boundary_phase_of_base H hH hB c hn
  exact affine_boundary_phase_impossible (fun p => H (1,p))
    (hH.comp (continuous_const.prodMk continuous_id)) c hc L hL hAff _ n hn'

#print axioms square_homotopy_zero
end
end Q23.Repair
