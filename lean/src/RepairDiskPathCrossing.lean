import RepairSquarePhase

namespace Q23.Repair
open Set Metric
noncomputable section

def diskChordAt (t : UnitInterval) (x y : ℂ) : ℂ := (1-(t:ℝ)) • x + (t:ℝ) • y

@[simp] theorem diskChordAt_zero (x y : ℂ) : diskChordAt 0 x y = x := by simp [diskChordAt]
@[simp] theorem diskChordAt_one (x y : ℂ) : diskChordAt 1 x y = y := by simp [diskChordAt]
@[simp] theorem diskChordAt_self (t : UnitInterval) (x : ℂ) : diskChordAt t x x = x := by
  rw [diskChordAt,← add_smul]
  simp

private theorem mix_closed {x y : ℂ} (hx : x ∈ closedBall (0:ℂ) 1)
    (hy : y ∈ closedBall (0:ℂ) 1) (t : UnitInterval) : diskChordAt t x y ∈ closedBall (0:ℂ) 1 :=
  (convex_closedBall (0:ℂ) 1) hx hy (sub_nonneg.mpr t.2.2) t.2.1 (by ring)

private theorem mix_open {x y : ℂ} (hx : x ∈ closedBall (0:ℂ) 1)
    (hy : y ∈ closedBall (0:ℂ) 1) (hne : x ≠ y) (t : UnitInterval)
    (ht₀ : (t:ℝ) > 0) (ht₁ : (t:ℝ) < 1) : diskChordAt t x y ∈ ball (0:ℂ) 1 := by
  have h := (strictConvex_closedBall ℝ (0:ℂ) 1) hx hy hne (sub_pos.mpr ht₁) ht₀
    (by ring : 1-(t:ℝ)+(t:ℝ) = 1)
  simpa [diskChordAt,interior_closedBall] using h

private theorem mix_avoid_boundary {x y z : ℂ} (hx : x ∈ closedBall (0:ℂ) 1)
    (hy : y ∈ ball (0:ℂ) 1) (hz : z ∉ ball (0:ℂ) 1)
    (t : UnitInterval) (ht : t ≠ 0) : diskChordAt t x y ≠ z := by
  have h0 : (0:ℝ) < t := lt_of_le_of_ne t.2.1 (by
    intro h; apply ht; exact Subtype.ext h.symm)
  have h : diskChordAt t x y ∈ ball (0:ℂ) 1 := by
    by_cases hxy : x = y
    · subst x
      have E : diskChordAt t y y = y := by rw [diskChordAt,← add_smul]; simp
      rwa [E]
    by_cases h1 : t = 1
    · subst t
      simpa [diskChordAt] using hy
    · exact mix_open hx (ball_subset_closedBall hy) hxy t h0
        (lt_of_le_of_ne t.2.2 (fun h => h1 (Subtype.ext h)))
  exact fun hne => hz (hne ▸ h)

private theorem homotopic_path_avoids_external {u v z : ℂ} (f : Path u v)
    (hf : ∀ t, f t ∈ closedBall (0:ℂ) 1)
    (huv : u ≠ v) (hz : z ∉ ball (0:ℂ) 1) (hzu : u ≠ z) (hzv : v ≠ z)
    (hne : ∀ t, f t ≠ z) (w t : UnitInterval) : diskChordAt w (f t) (diskChordAt t u v) ≠ z := by
  by_cases hw : w = 0
  · subst w
    simpa [diskChordAt] using hne t
  by_cases h₀ : t = 0
  · subst t
    have E : diskChordAt w u u = u := by rw [diskChordAt,← add_smul]; simp
    simpa only [f.source, show diskChordAt (0:UnitInterval) u v = u by simp [diskChordAt], E] using hzu
  by_cases h₁ : t = 1
  · subst t
    have E : diskChordAt w v v = v := by rw [diskChordAt,← add_smul]; simp
    simpa only [f.target, show diskChordAt (1:UnitInterval) u v = v by simp [diskChordAt], E] using hzv
  have ht₀ : (0:ℝ) < t := lt_of_le_of_ne t.2.1 (fun h => h₀ (Subtype.ext h.symm))
  have ht₁ : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => h₁ (Subtype.ext h))
  exact mix_avoid_boundary (hf t) (mix_open (by simpa using hf 0) (by simpa using hf 1)
    huv t ht₀ ht₁) hz w hw

/-- If two pairs of distinct unit-circle endpoints have an interior,
transverse crossing of their straight chords, their continuous paths in the
closed disk necessarily meet. The paths need not be simple or smooth. -/
theorem disk_paths_intersect_of_crossing_chords {a b c d : ℂ}
    (f : Path a b) (g : Path c d) (hf : ∀ t, f t ∈ closedBall (0:ℂ) 1)
    (hg : ∀ t, g t ∈ closedBall (0:ℂ) 1)
    (ha : a ∉ ball (0:ℂ) 1) (hb : b ∉ ball (0:ℂ) 1)
    (hc : c ∉ ball (0:ℂ) 1) (hd : d ∉ ball (0:ℂ) 1)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (p : ParameterSquare) (hp : 0 < (p.1:ℝ) ∧ (p.1:ℝ) < 1 ∧ 0 < (p.2:ℝ) ∧ (p.2:ℝ) < 1)
    (hm : diskChordAt p.1 a b = diskChordAt p.2 c d)
    (htransverse : ∀ x y : ℝ, x • (b-a) - y • (d-c) = 0 → x = 0 ∧ y = 0) :
    (Set.range f ∩ Set.range g).Nonempty := by
  classical
  by_contra h
  have hne (i j : UnitInterval) : f i ≠ g j := by
    intro he
    exact h ⟨f i,⟨i,rfl⟩,⟨j,he.symm⟩⟩
  let H : UnitInterval × ParameterSquare → ℂ := fun (t,(s,u)) =>
    diskChordAt t (f s) (diskChordAt s a b) - diskChordAt t (g u) (diskChordAt u c d)
  have hH : Continuous H := by
    change Continuous (fun q : UnitInterval × ParameterSquare =>
      diskChordAt q.1 (f q.2.1) (diskChordAt q.2.1 a b) - diskChordAt q.1 (g q.2.2) (diskChordAt q.2.2 c d))
    unfold diskChordAt
    fun_prop
  have hbnd (t : UnitInterval) (q : ParameterSquare) (hq : squareBoundary q) :
      H (t,q) ≠ 0 := by
    rcases q with ⟨s,u⟩
    obtain rfl|rfl|rfl|rfl := hq
    · have hd' := homotopic_path_avoids_external g hg hcd ha hac.symm had.symm
        (fun j => by simpa only [f.source] using (hne 0 j).symm) t u
      simpa only [H,sub_ne_zero,diskChordAt_zero,diskChordAt_one,diskChordAt_self,Path.source] using (sub_ne_zero.mpr hd'.symm)
    · have hd' := homotopic_path_avoids_external g hg hcd hb hbc.symm hbd.symm
        (fun j => by simpa only [f.target] using (hne 1 j).symm) t u
      simpa only [H,sub_ne_zero,diskChordAt_zero,diskChordAt_one,diskChordAt_self,Path.target] using (sub_ne_zero.mpr hd'.symm)
    · have hd' := homotopic_path_avoids_external f hf hab hc hac hbc
        (fun j => by simpa only [g.source] using hne j 0) t s
      simpa only [H,sub_ne_zero,diskChordAt_zero,diskChordAt_one,diskChordAt_self,Path.source] using hd'
    · have hd' := homotopic_path_avoids_external f hf hab hd had hbd
        (fun j => by simpa only [g.target] using hne j 1) t s
      simpa only [H,sub_ne_zero,diskChordAt_zero,diskChordAt_one,diskChordAt_self,Path.target] using hd'
  let L : ℝ × ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun q => q.1 • (b-a) - q.2 • (d-c)
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intro r x; simp only [Prod.smul_fst,Prod.smul_snd,smul_sub,smul_smul,RingHom.id_apply,smul_eq_mul] }
  have hL : Function.Injective L := by
    intro u v h'
    have heq : L (u-v) = 0 := by rw [L.map_sub,h',sub_self]
    have h' := htransverse (u.1-v.1) (u.2-v.2) heq
    exact Prod.ext (sub_eq_zero.mp h'.1) (sub_eq_zero.mp h'.2)
  have hAff (q : ParameterSquare) : H (1,q) =
      L ((q.1:ℝ)-(p.1:ℝ),(q.2:ℝ)-(p.2:ℝ)) := by
    change diskChordAt (1:UnitInterval) (f q.1) (diskChordAt q.1 a b) -
      diskChordAt (1:UnitInterval) (g q.2) (diskChordAt q.2 c d) = _
    simp only [diskChordAt_one]
    calc
      _ = (diskChordAt q.1 a b - diskChordAt q.2 c d) -
          (diskChordAt p.1 a b - diskChordAt p.2 c d) := by
        rw [sub_eq_zero.mpr hm,sub_zero]
      _ = _ := by
        change _ = ((q.1:ℝ)-(p.1:ℝ)) • (b-a) - ((q.2:ℝ)-(p.2:ℝ)) • (d-c)
        simp only [diskChordAt,Complex.real_smul,Complex.ofReal_sub]
        ring
  obtain ⟨⟨i,j⟩,hz⟩ := square_homotopy_zero H hH hbnd p hp L hL hAff
  apply hne i j
  exact sub_eq_zero.mp (by simpa only [H,diskChordAt_zero] using hz)

#print axioms disk_paths_intersect_of_crossing_chords

/-- A chord between distinct circle points has a transverse chord through
its midpoint. Choose the diameter perpendicular to its direction. -/
theorem boundary_crossing_chord_exists (a b : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ∃ c d : ℂ, ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    ∃ p : ParameterSquare,
      (0 < (p.1:ℝ) ∧ (p.1:ℝ) < 1 ∧ 0 < (p.2:ℝ) ∧ (p.2:ℝ) < 1) ∧
      diskChordAt p.1 a b = diskChordAt p.2 c d ∧
      ∀ x y : ℝ, x • (b-a) - y • (d-c) = 0 → x = 0 ∧ y = 0 := by
  let m := (a+b)/2
  let v := b-a
  have hv : v ≠ 0 := sub_ne_zero.mpr hab.symm
  let r := ‖v‖
  have hr : 0 < r := norm_pos_iff.mpr hv
  let e : ℂ := Complex.I * v / (r:ℂ)
  have he : ‖e‖ = 1 := by
    rw [show e = _ from rfl,norm_div,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_self hr.ne']
  have hes : e ≠ 0 := fun h => by rw [h,norm_zero] at he; norm_num at he
  have hdot : (m/v).re = 0 := by
    rw [Complex.div_re,← add_div]
    suffices h : m.re*v.re+m.im*v.im = 0 by rw [h,zero_div]
    dsimp [m,v]
    simp only [Complex.add_re,Complex.add_im,
      show (2:ℂ) = (↑(2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re,Complex.div_ofReal_im]
    have hA := Complex.normSq_eq_norm_sq a
    have hB := Complex.normSq_eq_norm_sq b
    rw [ha,Complex.normSq_apply] at hA
    rw [hb,Complex.normSq_apply] at hB
    nlinarith
  let τ := (m/v).im*r
  have hτ : m = τ • e := by
    have hq : m/v = (↑((m/v).im):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [hdot,Complex.mul_re,Complex.mul_im]
    rw [← div_mul_cancel₀ m hv,hq]
    simp only [τ,e,Complex.real_smul,Complex.ofReal_mul]
    field_simp [show (r:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hr.ne']
  let half : UnitInterval := ⟨1/2,by norm_num⟩
  have hm : diskChordAt half a b = m := by
    simp [diskChordAt,half,m,Complex.real_smul]
    ring
  have hmNorm : ‖m‖ < 1 := by
    rw [← hm]
    simpa only [mem_ball,dist_zero_right] using
      mix_open (x:=a) (y:=b) (by simp [mem_closedBall,ha]) (by simp [mem_closedBall,hb])
        hab half (by norm_num [half]) (by norm_num [half])
  have hτnorm : |τ| < 1 := by
    simpa only [hτ,norm_smul,he,mul_one,Real.norm_eq_abs] using hmNorm
  have htrans (x y : ℝ) (h : x • v - y • (e - -e) = 0) : x = 0 ∧ y = 0 := by
    have eq : (↑x - (↑(2*y/r):ℂ)*Complex.I)*v = 0 := by
      calc
        _ = x • v - y • (e - -e) := by
          simp only [e,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
          ring
        _ = 0 := h
    have eq' := (mul_eq_zero.mp eq).resolve_right hv
    have hx := congrArg Complex.re eq'
    have hy := congrArg Complex.im eq'
    simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] at hx hy
    exact ⟨hx,hy.resolve_right hr.ne'⟩
  have hA (σ : ℝ) : a ≠ σ • e := by
    intro hh
    have h : (-1/2:ℝ) • v - ((σ-τ)/2) • (e - -e) = 0 := by
      have hrel : a-m = (-1/2:ℝ) • v := by dsimp [m,v]; simp; ring
      rw [← hrel,hτ,hh]
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
      ring
    have := (htrans _ _ h).1
    norm_num at this
  have hB (σ : ℝ) : b ≠ σ • e := by
    intro hh
    have h : (1/2:ℝ) • v - ((σ-τ)/2) • (e - -e) = 0 := by
      have hrel : b-m = (1/2:ℝ) • v := by dsimp [m,v]; simp; ring
      rw [← hrel,hτ,hh]
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
      ring
    have := (htrans _ _ h).1
    norm_num at this
  obtain ⟨htl,htu⟩ := abs_lt.mp hτnorm
  let k : UnitInterval := ⟨(τ+1)/2,by constructor <;> linarith⟩
  refine ⟨-e,e,by simpa using he,he,?_,?_,?_,?_,?_,⟨half,k⟩,
    ⟨by norm_num [half],by norm_num [half],by dsimp [k]; linarith,by dsimp [k]; linarith⟩,
    ?_,htrans⟩
  · intro h
    have ht := congrArg (fun z : ℂ => z+e) h
    simp only [neg_add_cancel] at ht
    exact hes (by linear_combination -ht / 2)
  · simpa using hA (-1)
  · simpa using hA 1
  · simpa using hB (-1)
  · simpa using hB 1
  · rw [hm,hτ]
    simp only [diskChordAt,k,Complex.real_smul]
    push_cast
    ring

#print axioms boundary_crossing_chord_exists
end
end Q23.Repair
