import RepairBandParameters

namespace Q23.Repair

/-- Corollary 4.2's deterministic extraction from the single common supply
statement: sequential inner radii give truly disjoint CLOSED domains. This
lemma has no probability or asymptotic hypotheses hidden in its proof. -/
theorem threeBands_of_uniform_supply_at (ω : Environment) (A C B₀ : ℝ) (n : ℕ)
    (hH : threeBandInnerRadius (bandExtraRadius C n) 2 ≤ n)
    (hR : 3 * bandExtraRadius C n + 9 ≤ repairRadius A n)
    (hm : 2 ≤ bandCircleCount n) (hq : 2 ≤ bandRailCount n)
    (hcounts : ((bandCircleCount n + bandRailCount n : ℕ) : ℝ) ≤
      B₀ * Real.log ((n : ℝ) + 2))
    (hsupply : UniformBandSupplyAt ω C B₀ n)
    (x : Vertex) (hx : x ∈ box (0, 0) (2 * (n : ℝ))) : ThreeBandsAt ω A n x := by
  classical
  let T := bandExtraRadius C n
  let H (i : Fin 3) := threeBandInnerRadius T i.val
  have hHle (i : Fin 3) : H i ≤ n := by
    dsimp [H, threeBandInnerRadius] at *
    have hi : i.val ≤ 2 := by omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right (T + 3) hi) 2).trans hH
  have hex (i : Fin 3) : ∃ B : PhysicalBand (bandCircleCount n) (bandRailCount n),
      B.isOpen ω ∧ geometricBox (latticePoint x) (H i : ℝ) ⊆ B.annulus.hole ∧
        B.annulus.outer.closedDisk ⊆ geometricBox (latticePoint x) ((H i : ℝ) + T) := by
    exact hsupply x hx (H i : ℝ) (Nat.cast_nonneg _) (by exact_mod_cast hHle i)
      _ _ hm hq hcounts
  choose B hB using hex
  have hmono {r s : ℝ} (hrs : r ≤ s) :
      geometricBox (latticePoint x) r ⊆ geometricBox (latticePoint x) s := by
    intro p hp
    exact ⟨hp.1.trans hrs, hp.2.trans hrs⟩
  have hinner (i : Fin 3) : 2 ≤ H i := by dsimp [H, threeBandInnerRadius]; omega
  have houter (i : Fin 3) : H i + T + 1 ≤ repairRadius A n := by
    have hi : i.val ≤ 2 := by omega
    have hmul := Nat.mul_le_mul_right (T + 3) hi
    dsimp [H, threeBandInnerRadius]
    dsimp [T] at *
    omega
  have hsep (i j : Fin 3) (hij : i.val < j.val) : H i + T ≤ H j := by
    have hmul := Nat.mul_le_mul_right (T + 3) (Nat.succ_le_of_lt hij)
    dsimp [H, threeBandInnerRadius]
    nlinarith
  refine ⟨B, ?_, ?_⟩
  · intro i
    refine ⟨(hB i).1, (hmono (by exact_mod_cast hinner i)).trans (hB i).2.1,
      (hB i).2.2.trans (hmono ?_)⟩
    have hr : ((H i + T + 1 : ℕ) : ℝ) ≤ (repairRadius A n : ℝ) := by
      exact_mod_cast houter i
    push_cast at hr
    linarith
  · have hdisjoint (i j : Fin 3) (hij : i.val < j.val) :
        (B i).annulus.domainsDisjoint (B j).annulus := by
      apply Set.disjoint_left.mpr
      intro p hpi hpj
      have hpbox := (hB i).2.2 hpi.1
      have hr : (H i : ℝ) + T ≤ (H j : ℝ) := by exact_mod_cast hsep i j hij
      exact hpj.2 ((hB j).2.1 (hmono hr hpbox))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisjoint i j (Fin.lt_iff_val_lt_val.mp h)
    · exact (hdisjoint j i (Fin.lt_iff_val_lt_val.mp h)).symm

end Q23.Repair

#print axioms Q23.Repair.threeBands_of_uniform_supply_at
