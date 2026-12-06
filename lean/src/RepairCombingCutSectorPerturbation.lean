import RepairCombingCutCyclicDirectionOrder

open Set Metric Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

private theorem positive_affine_near_zero {m b : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → 0 < m+t*b := by
  have hc : ContinuousAt (fun t : ℝ => m + t*b) 0 := by fun_prop
  obtain ⟨ε,hε,hh⟩ := Metric.continuousAt_iff.mp hc m hm
  refine ⟨ε,hε,?_⟩
  intro t ht ht'
  have hc' := hh (show dist t 0 < ε from by rwa [Real.dist_eq,sub_zero,abs_of_pos ht])
  have hc'' : |m+t*b-m| < m := by simpa [Real.dist_eq] using hc'
  linarith [(abs_lt.mp hc'').1]

/-- A transverse perturbation from the counterclockwise side of the
left radial edge enters the actual consecutive angular sector. -/
theorem near_sector_left {a b v : GeoPlane} (ha : IsDirection a) (hb : IsDirection b)
    (hne : a ≠ b) {s : ℝ} (hs : 0 < s) (hv : 0 < det a v) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → s • a + t • v ∈ arcCCW a b := by
  by_cases h : det a b = 0
  · have he := eq_neg_of_det_eq_zero ha hb hne h
    refine ⟨1,one_pos,?_⟩
    intro t ht _
    rw [he,arcCCW_neg]
    change 0 < det a (s • a+t • v)
    simpa [det_add_right,det_self] using mul_pos ht hv
  · rcases lt_or_gt_of_ne h with hn|hp
    · refine ⟨1,one_pos,?_⟩
      intro t ht _
      apply Or.inr ∘ Or.inr
      exact ⟨by rw [det_comm b a]; linarith,
        by simpa [det_add_right,det_self] using mul_pos ht hv⟩
    · obtain ⟨ε,hε,hp'⟩ := positive_affine_near_zero (b := det v b) (mul_pos hs hp)
      refine ⟨ε,hε,?_⟩
      intro t ht hh
      exact Or.inl ⟨by simpa [det_add_right,det_self] using mul_pos ht hv,
          by simpa only [det_add_left,det_smul_left] using hp' t ht hh⟩

/-- The same local sector is entered from the clockwise side of the
right radial edge. -/
theorem near_sector_right {a b v : GeoPlane} (ha : IsDirection a) (hb : IsDirection b)
    (hne : a ≠ b) {s : ℝ} (hs : 0 < s) (hv : det b v < 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → s • b + t • v ∈ arcCCW a b := by
  have hv' : 0 < det v b := by rw [det_comm v b]; linarith
  by_cases h : det a b = 0
  · have he := eq_neg_of_det_eq_zero ha hb hne h
    have hneg : det b v = -det a v := by
      rw [he,← neg_one_smul ℝ a,det_smul_left]
      ring
    have hsign : 0 < det a v := by rw [hneg] at hv; linarith
    refine ⟨1,one_pos,?_⟩
    intro t ht _
    have heq : arcCCW a b = {z | 0 < det a z} := by rw [he,arcCCW_neg]
    rw [heq]
    change 0 < det a (s • b+t • v)
    simpa [det_add_right,h] using mul_pos ht hsign
  · rcases lt_or_gt_of_ne h with hn|hp
    · refine ⟨1,one_pos,?_⟩
      intro t ht _
      exact Or.inr (Or.inl ⟨by simpa [det_add_left,det_self] using mul_pos ht hv',
        by rw [det_comm b a]; linarith⟩)
    · obtain ⟨ε,hε,hp'⟩ := positive_affine_near_zero (b := det a v) (mul_pos hs hp)
      refine ⟨ε,hε,?_⟩
      intro t ht hh
      exact Or.inl ⟨by simpa only [det_add_right,det_smul_right] using hp' t ht hh,
          by simpa [det_add_left,det_self] using mul_pos ht hv'⟩

end Q23.Repair
#print axioms Q23.Repair.near_sector_left
#print axioms Q23.Repair.near_sector_right
