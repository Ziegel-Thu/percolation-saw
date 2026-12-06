import RepairHarrisCommonExitDiskCrossing
import RepairAnnularSignedCylinder

open Set
namespace Q23.RepairPercolation.Harris
noncomputable section

/-- Clockwise physical angle, using a diagonal branch cut between
the fourth and first exit sectors. -/
def sectorComplex (p : ExitPlane) : ℂ := ⟨p.1+p.2,p.1-p.2⟩

def physicalClockAngle (p : ExitPlane) : ℝ := Complex.arg (sectorComplex p) - Real.pi/4

theorem physicalClockAngle_recovers {r : ℝ} (hr : 0 < r) {p : ExitPlane}
    (hp : p.1^2+p.2^2 = r^2) : clockwisePoint r (physicalClockAngle p) = p := by
  let Z := sectorComplex p
  have hn : ‖Z‖ = Real.sqrt 2*r := by
    have h := Complex.normSq_eq_norm_sq Z
    change (p.1+p.2)*(p.1+p.2)+(p.1-p.2)*(p.1-p.2) = _ at h
    have s2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : ‖Z‖^2 = (Real.sqrt 2*r)^2 := by
      rw [mul_pow,s2]
      nlinarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right
      (by have hpos : 0 < Real.sqrt 2*r := mul_pos (Real.sqrt_pos.2 (by norm_num)) hr
          linarith [norm_nonneg Z])
  have hnz : Z ≠ 0 := by
    intro h
    rw [h,norm_zero] at hn
    exact (show 0 < Real.sqrt 2*r from mul_pos (Real.sqrt_pos.2 (by norm_num)) hr).ne' hn.symm
  change (r * Real.cos (Z.arg-Real.pi/4), -(r * Real.sin (Z.arg-Real.pi/4))) = p
  apply Prod.ext
  · change r * Real.cos (Z.arg-Real.pi/4) = p.1
    rw [Real.cos_sub,Complex.cos_arg hnz,Complex.sin_arg,Real.cos_pi_div_four,
      Real.sin_pi_div_four,hn]
    change r * ((p.1+p.2)/(Real.sqrt 2*r)*(Real.sqrt 2/2)+
      (p.1-p.2)/(Real.sqrt 2*r)*(Real.sqrt 2/2)) = p.1
    field_simp [hr.ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne']
    <;> ring
  · change -(r * Real.sin (Z.arg-Real.pi/4)) = p.2
    rw [Real.sin_sub,Complex.cos_arg hnz,Complex.sin_arg,Real.cos_pi_div_four,
      Real.sin_pi_div_four,hn]
    change -(r * ((p.1-p.2)/(Real.sqrt 2*r)*(Real.sqrt 2/2)-
      (p.1+p.2)/(Real.sqrt 2*r)*(Real.sqrt 2/2))) = p.2
    field_simp [hr.ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne']
    <;> ring

theorem actual_exit_angles_strict (n : ℕ) (p : Fin 4 → ExitPlane)
    (H : ∀ i, p i ∈ exitArc n i) :
    StrictMono (fun i => physicalClockAngle (p i)) ∧
      physicalClockAngle (p 3) < physicalClockAngle (p 0)+2*Real.pi := by
  let A (i : Fin 4) := sectorComplex (p i)
  have w : (p 0).1 < -|(p 0).2| := (H 0).2
  have n' : |(p 1).1| < (p 1).2 := (H 1).2
  have e : |(p 2).2| < (p 2).1 := (H 2).2
  have s : (p 3).2 < -|(p 3).1| := (H 3).2
  have wa : (A 0).arg < -(Real.pi/2) := by
    apply lt_of_not_ge
    intro h
    obtain h | h := Complex.neg_pi_div_two_le_arg_iff.mp h
    · change 0 ≤ (p 0).1+(p 0).2 at h
      linarith [le_abs_self (p 0).2]
    · change 0 ≤ (p 0).1-(p 0).2 at h
      linarith [neg_abs_le (p 0).2]
  have nb : -(Real.pi/2) < (A 1).arg ∧ (A 1).arg < 0 := by
    refine ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl ?_), Complex.arg_neg_iff.mpr ?_⟩
    · change 0 < (p 1).1+(p 1).2
      linarith [neg_abs_le (p 1).1]
    · change (p 1).1-(p 1).2 < 0
      linarith [le_abs_self (p 1).1]
  have ec : 0 < (A 2).arg ∧ (A 2).arg < Real.pi/2 := by
    have i : 0 < (A 2).im := by
      change 0 < (p 2).1-(p 2).2
      linarith [le_abs_self (p 2).2]
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr i.le)
      (fun h => i.ne' (Complex.arg_eq_zero_iff.mp h.symm).2),Complex.arg_lt_pi_div_two_iff.mpr (Or.inl ?_)⟩
    change 0 < (p 2).1+(p 2).2
    linarith [neg_abs_le (p 2).2]
  have sd : Real.pi/2 < (A 3).arg := by
    apply lt_of_not_ge
    intro h
    obtain h | h := Complex.arg_le_pi_div_two_iff.mp h
    · change 0 ≤ (p 3).1+(p 3).2 at h
      linarith [le_abs_self (p 3).1]
    · change (p 3).1-(p 3).2 < 0 at h
      linarith [neg_abs_le (p 3).1]
  have h01 : physicalClockAngle (p 0) < physicalClockAngle (p 1) :=
    sub_lt_sub_right (wa.trans nb.1) _
  have h12 : physicalClockAngle (p 1) < physicalClockAngle (p 2) :=
    sub_lt_sub_right (nb.2.trans ec.1) _
  have h23 : physicalClockAngle (p 2) < physicalClockAngle (p 3) :=
    sub_lt_sub_right (ec.2.trans sd) _
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> linarith
  · have h := Complex.arg_lt_arg_add_two_pi (A 3) (A 0)
    change (A 3).arg - Real.pi/4 < (A 0).arg - Real.pi/4 + 2*Real.pi
    linarith

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.physicalClockAngle_recovers
#print axioms Q23.RepairPercolation.Harris.actual_exit_angles_strict
