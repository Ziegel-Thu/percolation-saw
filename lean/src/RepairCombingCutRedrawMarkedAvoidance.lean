import RepairCombingCutRelativeRedraw
import Mathlib.Topology.UniformSpace.HeineCantor

open Set Metric Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- A common subdivision length for finitely many original continuous
edge parametrizations. Each parameter block can be sent to a small
open neighborhood before the controlled polygonal redrawing. -/
theorem fixed_subdivision_small_trajectory {J : Type*} [Finite J]
    (arc : J → ↥(Set.Icc (0:ℝ) 1) → GeoPlane) (h : ∀ j, Continuous (arc j))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ j s t, dist s t ≤ 1/(n:ℝ) →
      dist (arc j s) (arc j t) < ε := by
  classical
  letI : CompactSpace ↥(Set.Icc (0:ℝ) 1) := isCompact_iff_compactSpace.mp (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨δ,hδ,hd⟩ : ∃ δ > 0, ∀ j ∈ (univ : Set J), ∀ s t : ↥(Set.Icc (0:ℝ) 1),
      dist s t < δ → dist (arc j s) (arc j t) < ε := by
    refine exists_pos_forall_of_finite (Set.toFinite (univ : Set J))
      (P := fun j δ => ∀ s t : ↥(Set.Icc (0:ℝ) 1), dist s t < δ → dist (arc j s) (arc j t) < ε) ?_ ?_
    · intro j δ' δ _ hle hh s t ht
      exact hh s t (ht.trans_le hle)
    · intro j _
      exact Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (h j)) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1:ℝ) (1/δ))
  have hn₁ : (0:ℝ) < n := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hn)
  refine ⟨n,by exact_mod_cast hn₁,?_⟩
  intro j s t hst
  apply hd j (mem_univ j) s t
  apply hst.trans_lt
  have h' := (le_max_right 1 (1/δ)).trans_lt hn
  exact (div_lt_iff₀ hn₁).2 (by
    have hh := (div_lt_iff₀ hδ).1 h'
    nlinarith)

/-- Uniform parametrized nearness supplies a point-avoiding straight
homotopy for every protected mark. This does not assume (or claim) that
the interpolation is a plane embedding at intermediate times. -/
theorem straight_redraw_homotopy_avoids {X : Type*} [TopologicalSpace X]
    (old new : X → GeoPlane) (ho : Continuous old) (hn : Continuous new)
    (marks : Set GeoPlane) (ε : ℝ)
    (hclear : ∀ x z, z ∈ marks → ε ≤ dist (old x) z)
    (hclose : ∀ x, dist (old x) (new x) < ε) :
    ∃ h : ↥(Set.Icc (0:ℝ) 1) × X → GeoPlane,
      Continuous h ∧ (∀ x, h (0,x) = old x) ∧ (∀ x, h (1,x) = new x) ∧
      ∀ y, h y ∉ marks := by
  let h (q : ↥(Set.Icc (0:ℝ) 1) × X) : GeoPlane :=
    old q.2 + q.1.val • (new q.2 - old q.2)
  have hh : Continuous h :=
    (ho.comp continuous_snd).add (continuous_subtype_val.comp continuous_fst |>.smul
      ((hn.comp continuous_snd).sub (ho.comp continuous_snd)))
  refine ⟨h,hh,fun x => by simp [h],fun x => by simp [h],?_⟩
  rintro ⟨t,x⟩ hm
  have ht0 : 0 ≤ t.val := t.property.1
  have ht1 : t.val ≤ 1 := t.property.2
  have hdist : dist (old x) (h (t,x)) = t.val * dist (old x) (new x) := by
    rw [_root_.dist_comm,dist_eq_norm]
    change ‖old x + t.val • (new x-old x) - old x‖ = _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,
      ← dist_eq_norm,_root_.dist_comm (new x)]
  have rest := hclear x (h (t,x)) hm
  rw [hdist] at rest
  have hmul := mul_le_mul_of_nonneg_right ht1 (dist_nonneg (x := old x) (y := new x))
  rw [one_mul] at hmul
  exact (not_lt_of_ge (rest.trans hmul)) (hclose x)

end Q23.Repair
#print axioms Q23.Repair.fixed_subdivision_small_trajectory
#print axioms Q23.Repair.straight_redraw_homotopy_avoids
