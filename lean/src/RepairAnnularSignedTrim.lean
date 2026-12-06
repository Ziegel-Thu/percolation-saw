import RepairAnnularSignedSharedRoot

namespace Q23.Repair.AnnularSlit
noncomputable section

/-- Affine orientation-preserving parametrization of a closed subinterval. -/
def cylinderTime (l r : UnitInterval) (h : l ≤ r) (t : UnitInterval) : UnitInterval :=
  ⟨l.val + t.val * (r.val-l.val), by
    have hz : 0 ≤ r.val-l.val := sub_nonneg.mpr h
    have ht := t.2
    constructor
    · exact add_nonneg l.2.1 (mul_nonneg ht.1 hz)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hz,r.2.2]⟩

theorem cylinderTime_continuous (l r : UnitInterval) (h : l ≤ r) :
    Continuous (cylinderTime l r h) :=
  Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _

@[simp] theorem cylinderTime_zero (l r : UnitInterval) (h : l ≤ r) :
    cylinderTime l r h 0 = l := by
  apply Subtype.ext
  simp [cylinderTime]

@[simp] theorem cylinderTime_one (l r : UnitInterval) (h : l ≤ r) :
    cylinderTime l r h 1 = r := by
  apply Subtype.ext
  simp [cylinderTime]

theorem cylinderTime_bounds (l r : UnitInterval) (h : l ≤ r) (t : UnitInterval) :
    l ≤ cylinderTime l r h t ∧ cylinderTime l r h t ≤ r := by
  have ht := t.2
  have hz : 0 ≤ r.val-l.val := sub_nonneg.mpr h
  change l.val ≤ l.val+t.val*(r.val-l.val) ∧ l.val+t.val*(r.val-l.val) ≤ r.val
  exact ⟨by nlinarith [mul_nonneg ht.1 hz],by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hz]⟩

/-- A real subconnector between two possibly nonconstant common rims,
each a graph over the same angular coordinate. -/
structure CylinderTrim (P : CylinderPath) (b t : C(Circle, ℝ)) where
  lo : UnitInterval
  hi : UnitInterval
  lo_le_hi : lo ≤ hi
  bottom : P.height lo = b (P.angle lo)
  top : P.height hi = t (P.angle hi)
  within : ∀ u, lo ≤ u → u ≤ hi → b (P.angle u) ≤ P.height u ∧ P.height u ≤ t (P.angle u)

namespace CylinderTrim

variable {P Q : CylinderPath} {b t : C(Circle, ℝ)}

def normalize (X : CylinderTrim P b t) (hg : ∀ z, b z < t z) : CylinderPath := by
  let time := cylinderTime X.lo X.hi X.lo_le_hi
  let a := P.angle.comp ⟨time,cylinderTime_continuous _ _ _⟩
  let v := P.height.comp ⟨time,cylinderTime_continuous _ _ _⟩
  let low := b.comp a
  let high := t.comp a
  let f : C(UnitInterval, ℝ) :=
    ⟨fun u => (v u-low u)/(high u-low u),
      (v.continuous.sub low.continuous).div (high.continuous.sub low.continuous)
        (fun u => sub_ne_zero.mpr (ne_of_gt (hg (a u))))⟩
  refine ⟨a,f,?_,?_,?_⟩
  · change (P.height (time 0) - b (P.angle (time 0))) /
        (t (P.angle (time 0)) - b (P.angle (time 0))) = 0
    rw [show time 0 = X.lo from cylinderTime_zero _ _ _,X.bottom,sub_self,zero_div]
  · change (P.height (time 1) - b (P.angle (time 1))) /
        (t (P.angle (time 1)) - b (P.angle (time 1))) = 1
    rw [show time 1 = X.hi from cylinderTime_one _ _ _,X.top,div_self (sub_ne_zero.mpr (ne_of_gt (hg _)))]
  · intro u
    have h := cylinderTime_bounds X.lo X.hi X.lo_le_hi u
    have hw := X.within (time u) h.1 h.2
    have hp : 0 < high u-low u := sub_pos.mpr (hg (a u))
    exact ⟨div_nonneg (sub_nonneg.mpr hw.1) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right hw.2 _)⟩

theorem normalize_start (X : CylinderTrim P b t) (hg : ∀ z, b z < t z) :
    (X.normalize hg).angle 0 = P.angle X.lo := by
  change P.angle (cylinderTime X.lo X.hi X.lo_le_hi 0) = _
  rw [cylinderTime_zero]

theorem normalize_finish (X : CylinderTrim P b t) (hg : ∀ z, b z < t z) :
    (X.normalize hg).angle 1 = P.angle X.hi := by
  change P.angle (cylinderTime X.lo X.hi X.lo_le_hi 1) = _
  rw [cylinderTime_one]

theorem normalize_separated (X : CylinderTrim P b t) (Y : CylinderTrim Q b t)
    (hg : ∀ z, b z < t z)
    (hSep : ∀ u v, X.lo ≤ u → u ≤ X.hi → Y.lo ≤ v → v ≤ Y.hi →
      P.angle u = Q.angle v → P.height u ≠ Q.height v) :
    (X.normalize hg).Separated (Y.normalize hg) := by
  intro u v hA hH
  let u' := cylinderTime X.lo X.hi X.lo_le_hi u
  let v' := cylinderTime Y.lo Y.hi Y.lo_le_hi v
  change P.angle u' = Q.angle v' at hA
  change (P.height u' - b (P.angle u'))/(t (P.angle u')-b (P.angle u')) =
    (Q.height v' - b (Q.angle v'))/(t (Q.angle v')-b (Q.angle v')) at hH
  rw [hA] at hH
  have hNe : t (Q.angle v') - b (Q.angle v') ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hg _))
  have he := (div_left_inj' hNe).mp hH
  have hu := cylinderTime_bounds X.lo X.hi X.lo_le_hi u
  have hv := cylinderTime_bounds Y.lo Y.hi Y.lo_le_hi v
  exact hSep u' v' hu.1 hu.2 hv.1 hv.2 hA (sub_left_inj.mp he)

end CylinderTrim
end
end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.CylinderTrim.normalize_separated
