import RepairDiskPathCrossing

open Set
namespace Q23.Repair.AnnularSlit
noncomputable section

private theorem chord_im (t : UnitInterval) (x y : ℂ) :
    (diskChordAt t x y).im = (1-(t:ℝ))*x.im + (t:ℝ)*y.im := by
  simp [diskChordAt, Complex.real_smul]

private theorem chord_re (t : UnitInterval) (x y : ℂ) :
    (diskChordAt t x y).re = (1-(t:ℝ))*x.re + (t:ℝ)*y.re := by
  simp [diskChordAt, Complex.real_smul]

private theorem strip_homotopy_avoids {u v z : ℂ} {H : ℝ}
    (f : Path u v) (Hpos : 0 < H)
    (hu : u.im = 0) (hv : v.im = H) (hz : z.im = 0 ∨ z.im = H)
    (hf : ∀ t, 0 ≤ (f t).im ∧ (f t).im ≤ H)
    (hu' : u ≠ z) (hv' : v ≠ z) (hne : ∀ t, f t ≠ z)
    (w t : UnitInterval) :
    diskChordAt w (f t) (diskChordAt t u v) ≠ z := by
  by_cases hw : w = 0
  · subst w
    simpa using hne t
  by_cases h₀ : t = 0
  · subst t
    simpa only [f.source,diskChordAt_zero,diskChordAt_self] using hu'
  by_cases h₁ : t = 1
  · subst t
    simpa only [f.target,diskChordAt_one,diskChordAt_self] using hv'
  have ht₀ : (0:ℝ) < t := lt_of_le_of_ne t.2.1
    (fun e => h₀ (Subtype.ext e.symm))
  have ht₁ : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2
    (fun e => h₁ (Subtype.ext e))
  have hw₀ : (0:ℝ) < w := lt_of_le_of_ne w.2.1
    (fun e => hw (Subtype.ext e.symm))
  have hn₀ : 0 < (diskChordAt t u v).im := by
    rw [chord_im,hu,hv, mul_zero,zero_add]
    exact mul_pos ht₀ Hpos
  have hn₁ : (diskChordAt t u v).im < H := by
    rw [chord_im,hu,hv, mul_zero,zero_add]
    nlinarith
  have hmix₀ : 0 < (diskChordAt w (f t) (diskChordAt t u v)).im := by
    rw [chord_im]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr w.2.2) (hf t).1) (mul_pos hw₀ hn₀)
  have hmix₁ : (diskChordAt w (f t) (diskChordAt t u v)).im < H := by
    rw [chord_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr w.2.2) (sub_nonneg.mpr (hf t).2),
      mul_pos hw₀ (sub_pos.mpr hn₁)]
  intro he
  rcases hz with h | h
  · exact hmix₀.ne ((congrArg Complex.im he).trans h).symm
  · exact hmix₁.ne ((congrArg Complex.im he).trans h)

/-- Opposite linear endpoint orders force an intersection of arbitrary
continuous paths in the closed horizontal strip. The paths need not be
proper crosscuts: touching the boundary away from their endpoints is
allowed. No slit/curve separation axiom is added. -/
theorem strip_paths_intersect_if_order_flips {a b c d : ℂ} {H : ℝ}
    (f : Path a b) (g : Path c d)
    (Hpos : 0 < H)
    (hA : a.im = 0) (hB : b.im = H) (hC : c.im = 0) (hD : d.im = H)
    (hL : a.re < c.re) (hR : d.re < b.re)
    (hf : ∀ t, 0 ≤ (f t).im ∧ (f t).im ≤ H)
    (hg : ∀ t, 0 ≤ (g t).im ∧ (g t).im ≤ H) :
    (range f ∩ range g).Nonempty := by
  classical
  by_contra hn
  have hne (i j : UnitInterval) : f i ≠ g j := by
    intro he
    exact hn ⟨f i,⟨i,rfl⟩,⟨j,he.symm⟩⟩
  have hac : a ≠ c := fun h => hL.ne (congrArg Complex.re h)
  have hbd : b ≠ d := fun h => hR.ne (congrArg Complex.re h).symm
  have had : a ≠ d := fun h => Hpos.ne (by simpa [hA,hD] using congrArg Complex.im h)
  have hbc : b ≠ c := fun h => Hpos.ne' (by simpa [hB,hC] using congrArg Complex.im h)
  let den := (c.re-a.re)+(b.re-d.re)
  have hden : 0 < den := by dsimp [den]; linarith
  let t₀ : UnitInterval := ⟨(c.re-a.re)/den,le_of_lt (div_pos (sub_pos.mpr hL) hden),
    le_of_lt ((div_lt_one hden).mpr (by dsimp [den]; linarith))⟩
  let p : ParameterSquare := (t₀,t₀)
  have hp₀ : 0 < (t₀:ℝ) := div_pos (sub_pos.mpr hL) hden
  have hp₁ : (t₀:ℝ) < 1 := (div_lt_one hden).mpr (by dsimp [den]; linarith)
  have hmul : (t₀:ℝ)*den = c.re-a.re := div_mul_cancel₀ _ hden.ne'
  have hmeet : diskChordAt t₀ a b = diskChordAt t₀ c d := by
    apply Complex.ext
    · rw [chord_re,chord_re]
      dsimp [den] at hmul
      nlinarith
    · rw [chord_im,chord_im,hA,hB,hC,hD]
  have htransverse (x y : ℝ) (h : x • (b-a) - y • (d-c) = 0) : x = 0 ∧ y = 0 := by
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.smul_im,Complex.zero_im,hA,hB,hC,hD,sub_zero,smul_eq_mul] at hi
    have hEq : x = y := by
      have he : (x-y)*H = 0 := by nlinarith
      rcases mul_eq_zero.mp he with he | he
      · exact sub_eq_zero.mp he
      · exact (Hpos.ne' he).elim
    subst y
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.smul_re,Complex.zero_re,smul_eq_mul] at hr
    have hxd : x*den = 0 := by dsimp [den]; nlinarith
    have hx := (mul_eq_zero.mp hxd).resolve_right hden.ne'
    exact ⟨hx,hx⟩
  let F : UnitInterval × ParameterSquare → ℂ := fun (t,(s,u)) =>
    diskChordAt t (f s) (diskChordAt s a b) - diskChordAt t (g u) (diskChordAt u c d)
  have hF : Continuous F := by
    change Continuous (fun q : UnitInterval × ParameterSquare =>
      diskChordAt q.1 (f q.2.1) (diskChordAt q.2.1 a b) - diskChordAt q.1 (g q.2.2) (diskChordAt q.2.2 c d))
    unfold diskChordAt
    fun_prop
  have hbnd (t : UnitInterval) (q : ParameterSquare) (hq : squareBoundary q) : F (t,q) ≠ 0 := by
    rcases q with ⟨s,u⟩
    obtain rfl|rfl|rfl|rfl := hq
    · have hh := strip_homotopy_avoids g Hpos hC hD (Or.inl hA) hg hac.symm had.symm
        (fun j => by simpa only [f.source] using (hne 0 j).symm) t u
      simpa only [F,sub_ne_zero,diskChordAt_zero,diskChordAt_self,Path.source] using
        (sub_ne_zero.mpr hh.symm)
    · have hh := strip_homotopy_avoids g Hpos hC hD (Or.inr hB) hg hbc.symm hbd.symm
        (fun j => by simpa only [f.target] using (hne 1 j).symm) t u
      simpa only [F,sub_ne_zero,diskChordAt_one,diskChordAt_self,Path.target] using
        (sub_ne_zero.mpr hh.symm)
    · have hh := strip_homotopy_avoids f Hpos hA hB (Or.inl hC) hf hac hbc
        (fun j => by simpa only [g.source] using hne j 0) t s
      simpa only [F,sub_ne_zero,diskChordAt_zero,diskChordAt_self,Path.source] using hh
    · have hh := strip_homotopy_avoids f Hpos hA hB (Or.inr hD) hf had hbd
        (fun j => by simpa only [g.target] using hne j 1) t s
      simpa only [F,sub_ne_zero,diskChordAt_one,diskChordAt_self,Path.target] using hh
  let T : ℝ × ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun q => q.1 • (b-a) - q.2 • (d-c)
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intro r x; simp only [Prod.smul_fst,Prod.smul_snd,smul_sub,smul_smul,RingHom.id_apply,smul_eq_mul] }
  have hT : Function.Injective T := by
    intro u v h
    have he : T (u-v) = 0 := by rw [T.map_sub,h,sub_self]
    have he' := htransverse (u.1-v.1) (u.2-v.2) he
    exact Prod.ext (sub_eq_zero.mp he'.1) (sub_eq_zero.mp he'.2)
  have hAff (q : ParameterSquare) : F (1,q) =
      T ((q.1:ℝ)-(p.1:ℝ),(q.2:ℝ)-(p.2:ℝ)) := by
    change diskChordAt (1:UnitInterval) (f q.1) (diskChordAt q.1 a b) -
      diskChordAt (1:UnitInterval) (g q.2) (diskChordAt q.2 c d) = _
    simp only [diskChordAt_one]
    calc
      _ = (diskChordAt q.1 a b - diskChordAt q.2 c d) -
          (diskChordAt t₀ a b - diskChordAt t₀ c d) := by
        rw [hmeet,sub_self,sub_zero]
      _ = _ := by
        change _ = ((q.1:ℝ)-(t₀:ℝ)) • (b-a) - ((q.2:ℝ)-(t₀:ℝ)) • (d-c)
        simp only [diskChordAt,Complex.real_smul,Complex.ofReal_sub]
        ring
  obtain ⟨⟨i,j⟩,hz⟩ := square_homotopy_zero F hF hbnd p ⟨hp₀,hp₁,hp₀,hp₁⟩ T hT hAff
  apply hne i j
  exact sub_eq_zero.mp (by simpa only [F,diskChordAt_zero] using hz)

end
end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.strip_paths_intersect_if_order_flips
