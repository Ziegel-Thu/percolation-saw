import Q23CommonExitWithAnnularOrder

open Set Metric
namespace Q23.RepairPercolation.Harris
noncomputable section

/-- Inversion uses the physical Euclidean radius in these coordinate
pairs, not the product metric of the Lean Cartesian product. -/
def radialInvert (r : ℝ) (p : ExitPlane) : ExitPlane :=
  (r^2 / clockEnergy p) • p

theorem radialInvert_continuousOn (r : ℝ) :
    ContinuousOn (radialInvert r) {p | clockEnergy p ≠ 0} := by
  unfold radialInvert
  exact (continuousOn_const.div clockEnergy_continuous.continuousOn
    (fun _ h => h)).smul continuousOn_id

theorem clockEnergy_radialInvert {r : ℝ} {p : ExitPlane}
    (h : clockEnergy p ≠ 0) :
    clockEnergy (radialInvert r p) = r^4/clockEnergy p := by
  change (r^2/clockEnergy p*p.1)^2+(r^2/clockEnergy p*p.2)^2 = _
  have e : (clockEnergy p)^2 ≠ 0 := pow_ne_zero _ h
  field_simp
  unfold clockEnergy
  ring

theorem radialInvert_fixed {r : ℝ} (hr : 0 < r) {p : ExitPlane}
    (h : clockEnergy p = r^2) : radialInvert r p = p := by
  simp [radialInvert,h,hr.ne']

theorem radialInvert_involutive_on_positive {r : ℝ} (hr : 0 < r) {p : ExitPlane}
    (h : clockEnergy p ≠ 0) : radialInvert r (radialInvert r p) = p := by
  unfold radialInvert at *
  change (r^2/clockEnergy (radialInvert r p)) • ((r^2/clockEnergy p) • p) = p
  rw [clockEnergy_radialInvert h,smul_smul]
  have he : r^2/(r^4/clockEnergy p)*(r^2/clockEnergy p) = 1 := by
    field_simp
    <;> ring
  rw [he,one_smul]

theorem radialInvert_energy_le_of_exterior {r : ℝ} (hr : 0 < r) {p : ExitPlane}
    (h : r^2 ≤ clockEnergy p) : clockEnergy (radialInvert r p) ≤ r^2 := by
  have he : 0 < clockEnergy p := (sq_pos_of_pos hr).trans_le h
  rw [clockEnergy_radialInvert he.ne',div_le_iff₀ he]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]

theorem radialInvert_strict_inequality {r L : ℝ} (hr : 0 < r) (hL : 0 < L) {p : ExitPlane}
    (h : 0 < clockEnergy p) :
    (clockEnergy (radialInvert r p) < (r^2/L)^2 ↔ L^2 < clockEnergy p) ∧
    ((r^2/L)^2 < clockEnergy (radialInvert r p) ↔ clockEnergy p < L^2) := by
  rw [clockEnergy_radialInvert h.ne',div_pow]
  have u : 0 < (r^2)^2 := sq_pos_of_pos (sq_pos_of_pos hr)
  have v : 0 < L^2 := sq_pos_of_pos hL
  have e : r^4 = (r^2)^2 := by ring
  rw [e]
  constructor
  · rw [div_lt_div_iff₀ h v]
    exact mul_lt_mul_iff_right₀ u
  · rw [div_lt_div_iff₀ v h]
    exact mul_lt_mul_iff_right₀ u

def invertExteriorPath {r : ℝ} (hr : 0 < r) {a b : ExitPlane} (p : Path a b)
    (h : ∀ t, r^2 ≤ clockEnergy (p t)) :
    Path (radialInvert r a) (radialInvert r b) :=
  p.map' ((radialInvert_continuousOn r).mono (by
    rintro _ ⟨t,rfl⟩
    exact ((sq_pos_of_pos hr).trans_le (h t)).ne'))

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.radialInvert_involutive_on_positive
#print axioms Q23.RepairPercolation.Harris.radialInvert_strict_inequality
