import RepairAnnularSignedDoubleTrim

namespace Q23.Repair.AnnularSlit
noncomputable section

/-- The common rims retain precisely the last bottom and first top hits;
these times are strictly inside the original parameter interval. -/
theorem exists_common_double_trim_strict {ι : Type*} [Fintype ι] [Nonempty ι]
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
      (∀ i, (XP i).hi = (XQ (π i)).hi ∧ (P i).angle (XP i).hi = (Q (π i)).angle (XQ (π i)).hi) ∧
      (∀ i, 0 < (XP i).lo ∧ (XP i).hi < 1) ∧
      (∀ i, 0 < (XQ i).lo ∧ (XQ i).hi < 1) ∧
      (∀ i s, (XP i).lo < s → b ((P i).angle s) < (P i).height s) ∧
      (∀ i s, s < (XP i).hi → (P i).height s < t ((P i).angle s)) := by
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
  have loPos (i) : 0 < lo i := by
    by_contra! h
    have hz : lo i = 0 := le_antisymm h (show 0 ≤ lo i from (lo i).2.1)
    have he := hPlo i
    rw [hz,(P i).start_height,hbot] at he
    linarith
  have hiPos (i) : 0 < hi i := by
    by_contra! h
    have hz : hi i = 0 := le_antisymm h (show 0 ≤ hi i from (hi i).2.1)
    have he := hPhi i
    rw [hz,(P i).reverse.start_height,htop] at he
    linarith
  refine ⟨b,t,hsep,XP,XQ,fun i => ⟨rfl,hAngleLo i⟩,?_,?_,?_,?_,?_⟩
  · change ∀ i, reverseCylinderTime (hi i) = reverseCylinderTime (hi (π.symm (π i))) ∧
      (P i).angle (reverseCylinderTime (hi i)) = (Q (π i)).angle (reverseCylinderTime (hi (π.symm (π i))))
    intro i
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl,hAngleHi i⟩
  · intro i
    exact ⟨loPos i, by simpa using reverseCylinderTime_strictAnti (hiPos i)⟩
  · intro i
    exact ⟨loPos i, by simpa using reverseCylinderTime_strictAnti (hiPos (π.symm i))⟩
  · exact fun i s hs => (hLow i s hs).1
  · exact fun i s hs => (upper i s hs).1

#print axioms Q23.Repair.AnnularSlit.exists_common_double_trim_strict
end
end Q23.Repair.AnnularSlit
