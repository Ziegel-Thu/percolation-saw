import RepairAnnularSignedTrim

namespace Q23.Repair.AnnularSlit
noncomputable section

def reverseCylinderTime (u : UnitInterval) : UnitInterval :=
  ⟨1-u.val,by obtain ⟨h₀,h₁⟩ := u.2; constructor <;> linarith⟩

theorem reverseCylinderTime_continuous : Continuous reverseCylinderTime :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

@[simp] theorem reverseCylinderTime_zero : reverseCylinderTime 0 = 1 := by
  apply Subtype.ext
  norm_num [reverseCylinderTime]

@[simp] theorem reverseCylinderTime_one : reverseCylinderTime 1 = 0 := by
  apply Subtype.ext
  norm_num [reverseCylinderTime]

@[simp] theorem reverseCylinderTime_twice (u : UnitInterval) :
    reverseCylinderTime (reverseCylinderTime u) = u := by
  apply Subtype.ext
  simp [reverseCylinderTime]

theorem reverseCylinderTime_strictAnti : StrictAnti reverseCylinderTime := by
  intro s t h
  change 1-t.val < 1-s.val
  exact sub_lt_sub_left (show s.val < t.val from h) (1 : ℝ)

def CylinderPath.reverse (P : CylinderPath) : CylinderPath where
  angle := P.angle.comp ⟨reverseCylinderTime,reverseCylinderTime_continuous⟩
  height := ⟨fun u => 1 - P.height (reverseCylinderTime u),
    continuous_const.sub (P.height.continuous.comp reverseCylinderTime_continuous)⟩
  start_height := by
    change 1 - P.height (reverseCylinderTime 0) = 0
    rw [reverseCylinderTime_zero,P.finish_height,sub_self]
  finish_height := by
    change 1 - P.height (reverseCylinderTime 1) = 1
    rw [reverseCylinderTime_one,P.start_height,sub_zero]
  in_height := by
    intro u
    have h := P.in_height (reverseCylinderTime u)
    change 0 ≤ 1-P.height (reverseCylinderTime u) ∧ 1-P.height (reverseCylinderTime u) ≤ 1
    constructor <;> linarith [h.1,h.2]

/-- Resolve bottom ties, then top ties (possibly assigned using a distinct
permutation). All actual surviving path points are retained. The common
new lower/upper rims are graphs over the same original circle coordinate. -/
theorem exists_common_double_trim {ι : Type*} [Fintype ι] [Nonempty ι]
    (P Q : ι → CylinderPath) (π : ι ≃ ι)
    (a z : ι → UnitInterval) (u v : C(Circle, ℝ))
    (hu : ∀ θ, 0 ≤ u θ) (hv : ∀ θ, 0 ≤ v θ)
    (hSpaceP : ∀ i, a i ≤ reverseCylinderTime (z i))
    (hSpaceQ : ∀ i, a (π i) ≤ reverseCylinderTime (z i))
    (hbot : ∀ i, u ((P i).angle 0) = 0)
    (htop : ∀ i, v ((P i).reverse.angle 0) = 0)
    (hbAgree : ∀ i t, t ≤ a i →
      (P i).angle t = (Q i).angle t ∧ (P i).height t = (Q i).height t)
    (htAgree : ∀ i t, t ≤ z i →
      (P i).reverse.angle t = (Q (π i)).reverse.angle t ∧
        (P i).reverse.height t = (Q (π i)).reverse.height t)
    (hbp : ∀ i t, a i ≤ t → 0 < (P i).height t + u ((P i).angle t))
    (hbq : ∀ i t, a i ≤ t → 0 < (Q i).height t + u ((Q i).angle t))
    (htp : ∀ i t, z i ≤ t → 0 < (P i).reverse.height t + v ((P i).reverse.angle t))
    (htq : ∀ i t, z i ≤ t → 0 < (Q (π i)).reverse.height t + v ((Q (π i)).reverse.angle t)) :
    ∃ (b t : C(Circle, ℝ)) (hsep : ∀ θ, b θ < t θ)
      (XP : ∀ i, CylinderTrim (P i) b t) (XQ : ∀ i, CylinderTrim (Q i) b t),
      (∀ i, (XP i).lo = (XQ i).lo ∧ (P i).angle (XP i).lo = (Q i).angle (XQ i).lo) ∧
      (∀ i, (XP i).hi = (XQ (π i)).hi ∧ (P i).angle (XP i).hi = (Q (π i)).angle (XQ (π i)).hi) := by
  obtain ⟨ε,hε,hε',hlo⟩ := exists_common_signed_bottom_bump P Q a u hbot hbAgree hbp hbq
  obtain ⟨δ,hδ,hδ',hhi⟩ := exists_common_signed_bottom_bump
    (fun i => (P i).reverse) (fun i => (Q (π i)).reverse) z v htop htAgree htp htq
  choose lo hlo hAngleLo hPlo hQlo hLow using hlo
  choose hi hhi hAngleHi hPhi hQhi hHigh using hhi
  let b : C(Circle, ℝ) := ⟨fun θ => ε-u θ,continuous_const.sub u.continuous⟩
  let t : C(Circle, ℝ) := ⟨fun θ => 1-δ+v θ,continuous_const.add v.continuous⟩
  have hsep (θ : Circle) : b θ < t θ := by
    change ε-u θ < 1-δ+v θ
    linarith [hu θ,hv θ]
  have hiP (i) : (P i).height (reverseCylinderTime (hi i)) =
      t ((P i).angle (reverseCylinderTime (hi i))) := by
    have h := hPhi i
    change 1 - (P i).height (reverseCylinderTime (hi i)) =
      δ - v ((P i).angle (reverseCylinderTime (hi i))) at h
    change (P i).height _ = 1-δ+v ((P i).angle _)
    linarith
  have hiQ (i) : (Q (π i)).height (reverseCylinderTime (hi i)) =
      t ((Q (π i)).angle (reverseCylinderTime (hi i))) := by
    have h := hQhi i
    change 1 - (Q (π i)).height (reverseCylinderTime (hi i)) =
      δ - v ((Q (π i)).angle (reverseCylinderTime (hi i))) at h
    change (Q (π i)).height _ = 1-δ+v ((Q (π i)).angle _)
    linarith
  have upper (i) (s : UnitInterval) (hs : s < reverseCylinderTime (hi i)) :
      (P i).height s < t ((P i).angle s) ∧ (Q (π i)).height s < t ((Q (π i)).angle s) := by
    have hr : hi i < reverseCylinderTime s := by
      simpa only [reverseCylinderTime_twice] using reverseCylinderTime_strictAnti hs
    have h := hHigh i (reverseCylinderTime s) hr
    change δ-v ((P i).angle (reverseCylinderTime (reverseCylinderTime s))) <
      1-(P i).height (reverseCylinderTime (reverseCylinderTime s)) ∧
      δ-v ((Q (π i)).angle (reverseCylinderTime (reverseCylinderTime s))) <
      1-(Q (π i)).height (reverseCylinderTime (reverseCylinderTime s)) at h
    rw [reverseCylinderTime_twice] at h
    change (P i).height s < 1-δ+v ((P i).angle s) ∧ (Q (π i)).height s < 1-δ+v ((Q (π i)).angle s)
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  let XP (i) : CylinderTrim (P i) b t :=
    ⟨lo i,reverseCylinderTime (hi i),(hlo i).le.trans
      ((hSpaceP i).trans (reverseCylinderTime_strictAnti (hhi i)).le),hPlo i,hiP i,by
      intro s hl hh
      constructor
      · rcases lt_or_eq_of_le hl with ht|rfl
        · exact (hLow i s ht).1.le
        · exact (hPlo i).ge
      · rcases lt_or_eq_of_le hh with ht|rfl
        · exact (upper i s ht).1.le
        · exact (hiP i).le⟩
  have hiQ' (i) : (Q i).height (reverseCylinderTime (hi (π.symm i))) =
      t ((Q i).angle (reverseCylinderTime (hi (π.symm i)))) := by
    simpa only [Equiv.apply_symm_apply] using hiQ (π.symm i)
  have hSpaceQ' (i) : a i ≤ reverseCylinderTime (z (π.symm i)) := by
    simpa only [Equiv.apply_symm_apply] using hSpaceQ (π.symm i)
  let XQ (i) : CylinderTrim (Q i) b t :=
    ⟨lo i,reverseCylinderTime (hi (π.symm i)),(hlo i).le.trans
      ((hSpaceQ' i).trans (reverseCylinderTime_strictAnti (hhi (π.symm i))).le),hQlo i,hiQ' i,by
      intro s hl hh
      constructor
      · rcases lt_or_eq_of_le hl with ht|rfl
        · exact (hLow i s ht).2.le
        · exact (hQlo i).ge
      · rcases lt_or_eq_of_le hh with ht|rfl
        · simpa only [Equiv.apply_symm_apply] using (upper (π.symm i) s ht).2.le
        · exact (hiQ' i).le⟩
  refine ⟨b,t,hsep,XP,XQ,fun i => ⟨rfl,hAngleLo i⟩,fun i => ?_⟩
  change reverseCylinderTime (hi i) = reverseCylinderTime (hi (π.symm (π i))) ∧
    (P i).angle (reverseCylinderTime (hi i)) = (Q (π i)).angle (reverseCylinderTime (hi (π.symm (π i))))
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,hAngleHi i⟩

end
end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.exists_common_double_trim
