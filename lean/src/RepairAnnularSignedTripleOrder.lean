import RepairAnnularSignedTripleTrim
import RepairAnnularSignedFiniteOrder

namespace Q23.Repair.AnnularSlit
noncomputable section

/-- An original pair is separated away from endpoint times, permitting
two paths of the same family to share actual boundary roots. -/
def CylinderPath.InteriorSeparated (P Q : CylinderPath) : Prop :=
  ∀ s t : UnitInterval, 0 < s → s < 1 → 0 < t → t < 1 →
    P.angle s = Q.angle t → P.height s ≠ Q.height t

/-- Witnesses that one second family follows the actual same endpoint
traces as a reference family, with a specified top matching. -/
structure CylinderClockPair {ι : Type*} (P Q : ι → CylinderPath) (π : ι ≃ ι)
    (a z : ι → UnitInterval) (u v : C(Circle, ℝ)) : Prop where
  space : ∀ i, a (π i) ≤ reverseCylinderTime (z i)
  bottom_agree : ∀ i t, t ≤ a i →
    (P i).angle t = (Q i).angle t ∧ (P i).height t = (Q i).height t
  top_agree : ∀ i t, t ≤ z i →
    (P i).reverse.angle t = (Q (π i)).reverse.angle t ∧
      (P i).reverse.height t = (Q (π i)).reverse.height t
  bottom_positive : ∀ i t, a i ≤ t → 0 < (Q i).height t + u ((Q i).angle t)
  top_positive : ∀ i t, z i ≤ t →
    0 < (Q (π i)).reverse.height t + v ((Q (π i)).reverse.angle t)

private def eachCopy {ι : Type*} (π ρ : ι ≃ ι) : Bool × ι ≃ Bool × ι where
  toFun x := (x.1,(if x.1 then ρ else π) x.2)
  invFun x := (x.1,(if x.1 then ρ.symm else π.symm) x.2)
  left_inv := by rintro ⟨b,i⟩; cases b <;> simp
  right_inv := by rintro ⟨b,i⟩; cases b <;> simp

private theorem normalize_interior_separated {P Q : CylinderPath} {b t : C(Circle, ℝ)}
    (X : CylinderTrim P b t) (Y : CylinderTrim Q b t) (hsep : ∀ θ, b θ < t θ)
    (hXP : 0 < X.lo ∧ X.hi < 1) (hYQ : 0 < Y.lo ∧ Y.hi < 1)
    (hs : P.InteriorSeparated Q) : (X.normalize hsep).Separated (Y.normalize hsep) := by
  apply X.normalize_separated Y hsep
  intro i j h1 h2 h3 h4
  exact hs i j (hXP.1.trans_le h1) (h2.trans_lt hXP.2)
    (hYQ.1.trans_le h3) (h4.trans_lt hYQ.2)

/-- Simultaneously resolve tied roots for three families, preserving the
two potentially distinct terminal permutations. Only same-family interior
separation is required; the families may have a common drawing. -/
theorem exists_common_triple_normalization {ι : Type*} [Fintype ι] [Nonempty ι]
    (P Q W : ι → CylinderPath) (π ρ : ι ≃ ι)
    (a z : ι → UnitInterval) (u v : C(Circle, ℝ))
    (hu : ∀ θ, 0 ≤ u θ) (hv : ∀ θ, 0 ≤ v θ)
    (hSpace : ∀ i, a i ≤ reverseCylinderTime (z i))
    (hbot : ∀ i, u ((P i).angle 0) = 0)
    (htop : ∀ i, v ((P i).reverse.angle 0) = 0)
    (hbp : ∀ i t, a i ≤ t → 0 < (P i).height t + u ((P i).angle t))
    (htp : ∀ i t, z i ≤ t → 0 < (P i).reverse.height t + v ((P i).reverse.angle t))
    (hq : CylinderClockPair P Q π a z u v) (hw : CylinderClockPair P W ρ a z u v)
    (hP : ∀ i j, i ≠ j → (P i).InteriorSeparated (P j))
    (hQ : ∀ i j, i ≠ j → (Q i).InteriorSeparated (Q j))
    (hW : ∀ i j, i ≠ j → (W i).InteriorSeparated (W j)) :
    ∃ (b t : C(Circle, ℝ)) (hsep : ∀ θ, b θ < t θ)
      (XP : ∀ i, CylinderTrim (P i) b t) (XQ : ∀ i, CylinderTrim (Q i) b t)
      (XW : ∀ i, CylinderTrim (W i) b t),
      (∀ i j, i ≠ j → ((XP i).normalize hsep).Separated ((XP j).normalize hsep)) ∧
      (∀ i j, i ≠ j → ((XQ i).normalize hsep).Separated ((XQ j).normalize hsep)) ∧
      (∀ i j, i ≠ j → ((XW i).normalize hsep).Separated ((XW j).normalize hsep)) ∧
      (∀ i, ((XP i).normalize hsep).angle 0 = ((XQ i).normalize hsep).angle 0) ∧
      (∀ i, ((XP i).normalize hsep).angle 0 = ((XW i).normalize hsep).angle 0) ∧
      (∀ i, ((XP i).normalize hsep).angle 1 = ((XQ (π i)).normalize hsep).angle 1) ∧
      (∀ i, ((XP i).normalize hsep).angle 1 = ((XW (ρ i)).normalize hsep).angle 1) := by
  let A (x : Bool × ι) := P x.2
  let B (x : Bool × ι) := if x.1 then W x.2 else Q x.2
  let e := eachCopy π ρ
  have hsB (x : Bool × ι) : a (e x).2 ≤ reverseCylinderTime (z x.2) := by
    rcases x with ⟨b,i⟩
    cases b
    · exact hq.space i
    · exact hw.space i
  have hab (x : Bool × ι) (t : UnitInterval) (ht : t ≤ a x.2) :
      (A x).angle t = (B x).angle t ∧ (A x).height t = (B x).height t := by
    rcases x with ⟨b,i⟩
    cases b
    · simpa [A,B] using hq.bottom_agree i t ht
    · simpa [A,B] using hw.bottom_agree i t ht
  have hat (x : Bool × ι) (t : UnitInterval) (ht : t ≤ z x.2) :
      (A x).reverse.angle t = (B (e x)).reverse.angle t ∧
        (A x).reverse.height t = (B (e x)).reverse.height t := by
    rcases x with ⟨b,i⟩
    cases b
    · simpa [A,B,e,eachCopy] using hq.top_agree i t ht
    · simpa [A,B,e,eachCopy] using hw.top_agree i t ht
  have hbb (x : Bool × ι) (t : UnitInterval) (ht : a x.2 ≤ t) :
      0 < (B x).height t + u ((B x).angle t) := by
    rcases x with ⟨b,i⟩
    cases b
    · simpa [B] using hq.bottom_positive i t ht
    · simpa [B] using hw.bottom_positive i t ht
  have hbt (x : Bool × ι) (t : UnitInterval) (ht : z x.2 ≤ t) :
      0 < (B (e x)).reverse.height t + v ((B (e x)).reverse.angle t) := by
    rcases x with ⟨b,i⟩
    cases b
    · simpa [B,e,eachCopy] using hq.top_positive i t ht
    · simpa [B,e,eachCopy] using hw.top_positive i t ht
  obtain ⟨b,t,hsep,XA,XB,hlo,hhi,hAint,hBint,hLow,hHigh⟩ :=
    exists_common_double_trim_strict A B e (a ∘ Prod.snd) (z ∘ Prod.snd) u v hu hv
      (fun x => hSpace x.2) hsB (fun x => hbot x.2) (fun x => htop x.2) hab hat
      (fun x => hbp x.2) hbb (fun x => htp x.2) hbt
  have loAgree (i : ι) : (XA (false,i)).lo = (XA (true,i)).lo := by
    rcases lt_trichotomy (XA (false,i)).lo (XA (true,i)).lo with h | h | h
    · exact False.elim ((ne_of_lt (hLow (false,i) _ h)) (XA (true,i)).bottom.symm)
    · exact h
    · exact False.elim ((ne_of_lt (hLow (true,i) _ h)) (XA (false,i)).bottom.symm)
  have hiAgree (i : ι) : (XA (false,i)).hi = (XA (true,i)).hi := by
    rcases lt_trichotomy (XA (false,i)).hi (XA (true,i)).hi with h | h | h
    · exact False.elim ((ne_of_lt (hHigh (true,i) _ h)) (XA (false,i)).top)
    · exact h
    · exact False.elim ((ne_of_lt (hHigh (false,i) _ h)) (XA (true,i)).top)
  let XP (i : ι) : CylinderTrim (P i) b t := XA (false,i)
  let XQ (i : ι) : CylinderTrim (Q i) b t := XB (false,i)
  let XW (i : ι) : CylinderTrim (W i) b t := XB (true,i)
  refine ⟨b,t,hsep,XP,XQ,XW,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i j h => normalize_interior_separated _ _ hsep
      (hAint (false,i)) (hAint (false,j)) (hP i j h)
  · exact fun i j h => normalize_interior_separated _ _ hsep
      (hBint (false,i)) (hBint (false,j)) (hQ i j h)
  · exact fun i j h => normalize_interior_separated _ _ hsep
      (hBint (true,i)) (hBint (true,j)) (hW i j h)
  · intro i
    rw [CylinderTrim.normalize_start,CylinderTrim.normalize_start]
    exact (hlo (false,i)).2
  · intro i
    rw [CylinderTrim.normalize_start,CylinderTrim.normalize_start]
    change (P i).angle (XA (false,i)).lo = _
    rw [loAgree]
    exact (hlo (true,i)).2
  · intro i
    rw [CylinderTrim.normalize_finish,CylinderTrim.normalize_finish]
    exact (hhi (false,i)).2
  · intro i
    rw [CylinderTrim.normalize_finish,CylinderTrim.normalize_finish]
    change (P i).angle (XA (false,i)).hi = _
    rw [hiAgree]
    exact (hhi (true,i)).2

/-- Pairwise matching permutations for three synchronized signed families
are translations in the very same resolved terminal coordinate, and commute. -/
theorem CylinderPath.fin_terminal_permutations_commute {n : ℕ}
    (P Q W : Fin (n+1) → CylinderPath) (π ρ : Equiv.Perm (Fin (n+1)))
    (a z : Fin (n+1) → UnitInterval) (u v : C(Circle, ℝ))
    (hu : ∀ θ, 0 ≤ u θ) (hv : ∀ θ, 0 ≤ v θ)
    (hSpace : ∀ i, a i ≤ reverseCylinderTime (z i))
    (hbot : ∀ i, u ((P i).angle 0) = 0)
    (htop : ∀ i, v ((P i).reverse.angle 0) = 0)
    (hbp : ∀ i t, a i ≤ t → 0 < (P i).height t + u ((P i).angle t))
    (htp : ∀ i t, z i ≤ t → 0 < (P i).reverse.height t + v ((P i).reverse.angle t))
    (hq : CylinderClockPair P Q π a z u v) (hw : CylinderClockPair P W ρ a z u v)
    (hP : ∀ i j, i ≠ j → (P i).InteriorSeparated (P j))
    (hQ : ∀ i j, i ≠ j → (Q i).InteriorSeparated (Q j))
    (hW : ∀ i j, i ≠ j → (W i).InteriorSeparated (W j)) :
    ∀ i, π (ρ i) = ρ (π i) := by
  obtain ⟨b,t,hsep,XP,XQ,XW,hSP,hSQ,hSW,hLQ,hLW,hRQ,hRW⟩ :=
    exists_common_triple_normalization P Q W π ρ a z u v hu hv hSpace hbot htop hbp htp hq hw hP hQ hW
  let P' (i : Fin (n+1)) := (XP i).normalize hsep
  let Q' (i : Fin (n+1)) := (XQ i).normalize hsep
  let W' (i : Fin (n+1)) := (XW i).normalize hsep
  let τ := cylinderAngleSort (fun i => (P' i).angle 1)
  obtain ⟨d,hd⟩ := CylinderPath.fin_terminal_permutation_rotation P' Q' π hSP hSQ hLQ hRQ
  obtain ⟨e,he⟩ := CylinderPath.fin_terminal_permutation_rotation P' W' ρ hSP hSW hLW hRW
  change ∀ i, τ.symm (π i) = τ.symm i + d at hd
  change ∀ i, τ.symm (ρ i) = τ.symm i + e at he
  intro i
  apply τ.symm.injective
  rw [hd,he,he,hd]
  ac_rfl

#print axioms Q23.Repair.AnnularSlit.exists_common_triple_normalization
#print axioms Q23.Repair.AnnularSlit.CylinderPath.fin_terminal_permutations_commute
end
end Q23.Repair.AnnularSlit
