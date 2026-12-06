import Q23CommonExitWithJoinedTraces
import RepairDiskPathCrossing

open Set Metric
namespace Q23.RepairPercolation.Harris
open Q23.Repair
noncomputable section

private def roundNorm (R m : ℝ) (z : ExitPlane) : ℂ :=
  (⟨z.1/R,z.2/R⟩ : ℂ) * ⟨Real.cos m,Real.sin m⟩

private theorem roundNorm_continuous (R m : ℝ) : Continuous (roundNorm R m) := by
  unfold roundNorm
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun z : ExitPlane => (z.1/R,z.2/R)) by fun_prop)).mul continuous_const

private theorem roundNorm_injective {R m : ℝ} (hR : 0 < R) :
    Function.Injective (roundNorm R m) := by
  have hu : (⟨Real.cos m,Real.sin m⟩ : ℂ) ≠ 0 := by
    intro he
    have h₁ := congrArg Complex.re he
    have h₂ := congrArg Complex.im he
    change Real.cos m = 0 at h₁
    change Real.sin m = 0 at h₂
    nlinarith [Real.cos_sq_add_sin_sq m]
  intro x y he
  have ee := mul_right_cancel₀ hu he
  have e₁ := congrArg Complex.re ee
  have e₂ := congrArg Complex.im ee
  change x.1/R = y.1/R at e₁
  change x.2/R = y.2/R at e₂
  exact Prod.ext ((div_left_inj' hR.ne').mp e₁) ((div_left_inj' hR.ne').mp e₂)

private theorem normSq_roundNorm {R m : ℝ} (hR : 0 < R) (z : ExitPlane) :
    Complex.normSq (roundNorm R m z) = (z.1^2+z.2^2)/R^2 := by
  rw [roundNorm,Complex.normSq_mul]
  have hu : Complex.normSq ⟨Real.cos m,Real.sin m⟩ = 1 := by
    change Real.cos m * Real.cos m + Real.sin m * Real.sin m = 1
    nlinarith [Real.cos_sq_add_sin_sq m]
  rw [hu,mul_one]
  change z.1/R*(z.1/R)+z.2/R*(z.2/R) = _
  field_simp
  <;> ring

private def clockwiseUnit (a : ℝ) : ℂ := ⟨Real.cos a,-Real.sin a⟩

private theorem clockwiseUnit_norm (a : ℝ) : ‖clockwiseUnit a‖ = 1 := by
  have he := Complex.normSq_eq_norm_sq (clockwiseUnit a)
  change Real.cos a * Real.cos a + (-Real.sin a)*(-Real.sin a) = _ at he
  nlinarith [Real.cos_sq_add_sin_sq a, norm_nonneg (clockwiseUnit a)]

private theorem roundNorm_boundary {R : ℝ} (hR : 0 < R) (m a : ℝ) :
    roundNorm R m (clockwisePoint R a) = clockwiseUnit (a-m) := by
  apply Complex.ext
  · simp [roundNorm,clockwisePoint,clockwiseUnit,Complex.mul_re,Real.cos_sub]
    field_simp
    <;> ring
  · simp [roundNorm,clockwisePoint,clockwiseUnit,Complex.mul_im,Real.sin_sub]
    field_simp
    <;> ring

private theorem roundNorm_closed {R m : ℝ} (hR : 0 < R) {z : ExitPlane}
    (h : z.1^2+z.2^2 ≤ R^2) : roundNorm R m z ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall,dist_zero_right]
  have ho := normSq_roundNorm (m := m) hR z
  rw [Complex.normSq_eq_norm_sq] at ho
  have he := (div_le_one (sq_pos_of_pos hR)).mpr h
  nlinarith [norm_nonneg (roundNorm R m z)]

private theorem cos_lt_around_round {a x : ℝ} (ha : 0 < a)
    (hx₀ : a < x) (hx₁ : x < 2*Real.pi-a) : Real.cos x < Real.cos a := by
  by_cases h : x ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.le h hx₀
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.le (by linarith) (by linarith)

/-- The geometry needed by the continuous-disk theorem is literal
transverse straight-chord intersection in diameter coordinates. -/
private theorem crossing_vertical_chords {a b c d : ℂ} {k v : ℝ}
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (ha₁ : a.re = k) (hb₁ : b.re = k) (ha₂ : a.im = v) (hb₂ : b.im = -v)
    (h₂ : k^2+v^2 = 1) (hv : 0 < v) (hc₁ : k < c.re) (hd₁ : d.re < k) :
    ∃ p : ParameterSquare,
      (0 < (p.1:ℝ) ∧ (p.1:ℝ) < 1 ∧ 0 < (p.2:ℝ) ∧ (p.2:ℝ) < 1) ∧
      diskChordAt p.1 a b = diskChordAt p.2 c d ∧
      ∀ x y : ℝ, x • (b-a) - y • (d-c) = 0 → x = 0 ∧ y = 0 := by
  let q := (c.re-k)/(c.re-d.re)
  have hden : 0 < c.re-d.re := by linarith
  have hq₀ : 0 < q := div_pos (by linarith) hden
  have hq₁ : q < 1 := (div_lt_one hden).mpr (by linarith)
  let t : UnitInterval := ⟨q,hq₀.le,hq₁.le⟩
  let z := diskChordAt t c d
  have hz₁ : z.re = k := by
    have hq : q * (c.re-d.re) = c.re-k := (div_mul_cancel₀ _ hden.ne')
    simp only [z,diskChordAt,Complex.add_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,t]
    linarith
  have hzNorm : ‖z‖ < 1 := by
    have hn : c ≠ d := fun h => (not_lt_of_ge hc₁.le) (h ▸ hd₁)
    have h := (strictConvex_closedBall ℝ (0:ℂ) 1)
      (by simpa [mem_closedBall, dist_zero_right, hc] : c ∈ closedBall (0:ℂ) 1)
      (by simpa [mem_closedBall, dist_zero_right, hd] : d ∈ closedBall (0:ℂ) 1) hn
      (sub_pos.mpr hq₁) hq₀ (by ring : 1-q+q = 1)
    simpa [interior_closedBall,z,diskChordAt,t] using h
  have hz₂ : |z.im| < v := by
    have eq := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply,hz₁] at eq
    have hh : z.im^2 < v^2 := by nlinarith [norm_nonneg z]
    exact (sq_lt_sq.mp hh).trans_le (abs_of_pos hv).le
  let u := (v-z.im)/(2*v)
  have huv : 0 < 2*v := by positivity
  have hu₀ : 0 < u := div_pos (by linarith [(abs_lt.mp hz₂).2]) huv
  have hu₁ : u < 1 := (div_lt_one huv).mpr (by linarith [(abs_lt.mp hz₂).1])
  let s : UnitInterval := ⟨u,hu₀.le,hu₁.le⟩
  refine ⟨(s,t),⟨hu₀,hu₁,hq₀,hq₁⟩,?_,?_⟩
  · change diskChordAt s a b = z
    apply Complex.ext
    · simp only [diskChordAt,Complex.add_re,Complex.real_smul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,ha₁,hb₁,hz₁]
      ring
    · have hh : u * (2*v) = v-z.im := div_mul_cancel₀ _ huv.ne'
      simp only [diskChordAt,Complex.add_im,Complex.real_smul,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_add,ha₂,hb₂,s]
      linarith
  · intro x y h
    have e₁ := congrArg Complex.re h
    simp [Complex.real_smul,Complex.sub_re,Complex.mul_re,ha₁,hb₁] at e₁
    have hy : y = 0 := e₁.resolve_right (by linarith)
    have e₂ := congrArg Complex.im h
    simp [Complex.real_smul,Complex.sub_im,Complex.mul_im,ha₂,hb₂,hy] at e₂
    exact ⟨e₂.resolve_right (by linarith),hy⟩

/-- Strict clockwise angular alternation supplies transverse crossing;
the two paths may revisit interior points. -/
theorem round_disk_paths_of_angular_order {R : ℝ} (hR : 0 < R)
    (θ : Fin 4 → ℝ) (ord : StrictMono θ) (hf : θ 3 < θ 0+2*Real.pi)
    (p : Path (clockwisePoint R (θ 0)) (clockwisePoint R (θ 2)))
    (q : Path (clockwisePoint R (θ 1)) (clockwisePoint R (θ 3)))
    (pin : ∀ t, (p t).1^2+(p t).2^2 ≤ R^2)
    (qin : ∀ t, (q t).1^2+(q t).2^2 ≤ R^2) :
    (range p ∩ range q).Nonempty := by
  have h01 : θ 0 < θ 1 := ord (by decide)
  have h12 : θ 1 < θ 2 := ord (by decide)
  have h23 : θ 2 < θ 3 := ord (by decide)
  let m := (θ 0+θ 2)/2
  let e := (θ 2-θ 0)/2
  have he₀ : 0 < e := by dsimp [e]; linarith
  have he₁ : e < Real.pi := by dsimp [e]; linarith
  let T := roundNorm R m
  let A := T (clockwisePoint R (θ 0))
  let B := T (clockwisePoint R (θ 2))
  let C := T (clockwisePoint R (θ 1))
  let D := T (clockwisePoint R (θ 3))
  have Aeq : A = clockwiseUnit (-e) := by
    change roundNorm R m (clockwisePoint R (θ 0)) = _
    rw [roundNorm_boundary hR,show θ 0-m = -e by dsimp [m,e]; ring]
  have Beq : B = clockwiseUnit e := by
    change roundNorm R m (clockwisePoint R (θ 2)) = _
    rw [roundNorm_boundary hR,show θ 2-m = e by dsimp [m,e]; ring]
  have Ceq : C = clockwiseUnit (θ 1-m) := roundNorm_boundary hR m (θ 1)
  have Deq : D = clockwiseUnit (θ 3-m) := roundNorm_boundary hR m (θ 3)
  have hA₁ : A.re = Real.cos e := by rw [Aeq]; change Real.cos (-e) = _; exact Real.cos_neg e
  have hB₁ : B.re = Real.cos e := by rw [Beq]; rfl
  have hA₂ : A.im = Real.sin e := by rw [Aeq]; change -Real.sin (-e) = _; simp
  have hB₂ : B.im = -Real.sin e := by rw [Beq]; rfl
  have hc₁ : Real.cos e < C.re := by
    rw [Ceq]
    change Real.cos e < Real.cos (θ 1-m)
    rw [← Real.cos_abs (θ 1-m)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) he₁.le
      (abs_lt.mpr ⟨by dsimp [e,m]; linarith,by dsimp [e,m]; linarith⟩)
  have hd₁ : D.re < Real.cos e := by
    rw [Deq]
    exact cos_lt_around_round he₀ (by dsimp [e,m]; linarith) (by dsimp [e,m]; linarith)
  have ha : ‖A‖ = 1 := Aeq ▸ clockwiseUnit_norm _
  have hb : ‖B‖ = 1 := Beq ▸ clockwiseUnit_norm _
  have hc : ‖C‖ = 1 := Ceq ▸ clockwiseUnit_norm _
  have hd : ‖D‖ = 1 := Deq ▸ clockwiseUnit_norm _
  have hsv := Real.sin_pos_of_pos_of_lt_pi he₀ he₁
  obtain ⟨s,hs,hSc,hSt⟩ := crossing_vertical_chords hc hd hA₁ hB₁ hA₂ hB₂
    (Real.cos_sq_add_sin_sq e) hsv hc₁ hd₁
  let P : Path A B := p.map (roundNorm_continuous R m)
  let Q : Path C D := q.map (roundNorm_continuous R m)
  have hP (t : UnitInterval) : P t ∈ closedBall (0:ℂ) 1 := roundNorm_closed hR (pin t)
  have hQ (t : UnitInterval) : Q t ∈ closedBall (0:ℂ) 1 := roundNorm_closed hR (qin t)
  have wrong {X : ℂ} (hx : ‖X‖ = 1) : X ∉ ball (0:ℂ) 1 := by
    simp [mem_ball,dist_zero_right,hx]
  have hab : A ≠ B := fun h => by
    have e := congrArg Complex.im h
    rw [hA₂,hB₂] at e
    linarith
  have hcd : C ≠ D := fun h => by
    have e := congrArg Complex.re h
    linarith
  have hac : A ≠ C := fun h => by rw [← h,hA₁] at hc₁; exact lt_irrefl _ hc₁
  have had : A ≠ D := fun h => by rw [← h,hA₁] at hd₁; exact lt_irrefl _ hd₁
  have hbc : B ≠ C := fun h => by rw [← h,hB₁] at hc₁; exact lt_irrefl _ hc₁
  have hbd : B ≠ D := fun h => by rw [← h,hB₁] at hd₁; exact lt_irrefl _ hd₁
  obtain ⟨z,⟨x,hx⟩,⟨y,hy⟩⟩ := disk_paths_intersect_of_crossing_chords P Q
    hP hQ (wrong ha) (wrong hb) (wrong hc) (wrong hd)
    hab hcd hac had hbc hbd s hs hSc hSt
  have eq : p x = q y := roundNorm_injective hR (hx.trans hy.symm)
  exact ⟨p x,⟨x,rfl⟩,⟨y,eq.symm⟩⟩

theorem actual_finite_path_topological_intersection : FinitePathTopologicalIntersection := by
  intro n ω out
  let R := out.radius
  have hR : 0 < R := (show 0 < exitRadius n by unfold exitRadius; positivity).trans out.larger
  let P := Path.mk
    ⟨out.primal.trace, out.primal.continuous_trace⟩ out.primal.at_zero out.primal.at_one
  let Q := Path.mk
    ⟨out.dual.trace, out.dual.continuous_trace⟩ out.dual.at_zero out.dual.at_one
  have hor (α : ℝ) : (clockwisePoint R α).1^2 + (clockwisePoint R α).2^2 = R^2 := by
    unfold clockwisePoint
    calc
      (R * Real.cos α)^2 + (-(R * Real.sin α))^2 = R^2*(Real.cos α^2+Real.sin α^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one]
  have hinside {d : Bool} {η : Environment} {x y : ℝ}
      (f : OuterOpenPath d η R (clockwisePoint R x) (clockwisePoint R y))
      (t : UnitInterval) : (f.trace t).1^2+(f.trace t).2^2 ≤ R^2 := by
    by_cases h0 : t = 0
    · subst t
      have e₀ : f.trace (0 : UnitInterval) = clockwisePoint R x := f.at_zero
      exact (e₀.symm ▸ hor x).le
    by_cases h1 : t = 1
    · subst t
      have e₁ : f.trace (1 : UnitInterval) = clockwisePoint R y := f.at_one
      exact (e₁.symm ▸ hor y).le
    exact (f.inside t (lt_of_le_of_ne t.2.1 (fun h => h0 (Subtype.ext h.symm)))
      (lt_of_le_of_ne t.2.2 (fun h => h1 (Subtype.ext h)))).le
  exact round_disk_paths_of_angular_order hR out.angles out.order out.single_turn P Q
    (hinside out.primal) (hinside out.dual)

end
end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.round_disk_paths_of_angular_order
#print axioms Q23.RepairPercolation.Harris.actual_finite_path_topological_intersection
