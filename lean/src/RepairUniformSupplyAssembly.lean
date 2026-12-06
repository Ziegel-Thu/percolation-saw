import RepairUniformSupplyWindow
import RepairLocalSupplyEvents

open Filter

namespace Q23.Repair

/-- The finite deterministic coarse-patch obligation of manuscript §4.1.
It has neither a probability law nor an asymptotic number-of-objects input;
all physical witnesses must be assembled from local circles and crossings
on the indicated, single translated coarse patch. -/
def UniformSupplyPatchLift : Prop :=
  ∃ L₀ : ℕ, ∀ (L : ℕ), L₀ ≤ L → 1 ≤ L → 4 ∣ L →
    ∀ (ω : Environment) (x : Vertex) (H : ℝ), 0 ≤ H →
      ∀ (m q : ℕ), 2 ≤ m → 2 ≤ q →
        (∀ u : Vertex, u ∈ box (0, 0) (uniformSupplyOuter L m q H) →
          ω ∈ LocalOpenCircle (uniformSupplySite L x u) L ∧
            ∀ dir : Fin 2, ω ∈ LocalLongCrossing (uniformSupplySite L x u) L dir) →
        ∃ B : PhysicalBand m q, B.isOpen ω ∧
          geometricBox (latticePoint x) H ⊆ B.annulus.hole ∧
          B.annulus.outer.closedDisk ⊆ geometricBox (latticePoint x) (uniformSupplyRadius L m q H)

/-- Exact conclusion of the parent theorem, with the deterministic
finite-patch lift made an explicit child obligation. -/
theorem uniform_supply_of_commonLocalGood_of_patch_lift
    (a B₀ : ℝ) (ha : 0 < a) (hB₀ : 0 < B₀) (lift : UniformSupplyPatchLift) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ω : Environment,
      ω ∈ CommonLocalGood a n → UniformBandSupplyAt ω C B₀ n := by
  obtain ⟨L₀, lift⟩ := lift
  let L := localSupplyScale a
  have hlogpos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) := by
    apply Real.log_pos
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL₁ (n : ℕ) : 1 ≤ L n := by
    have hceil : 1 ≤ ⌈a * Real.log ((n : ℝ) + 2) / 4⌉₊ := by
      apply Nat.ceil_pos.mpr
      exact div_pos (mul_pos ha (hlogpos n)) (by norm_num)
    change 1 ≤ 4 * _
    omega
  have hscale (n : ℕ) : (L n : ℝ) ≤ a * Real.log ((n : ℝ) + 2) + 4 := by
    have hp := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg ha.le (hlogpos n).le) (by norm_num : (0:ℝ) ≤ 4))
    simp only [L, localSupplyScale, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨C, hC, hwidth⟩ := uniformSupply_eventually_window a B₀ ha hB₀ L hL₁ hscale
  refine ⟨C, hC, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ)
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  filter_upwards [hwidth, hlog.eventually_ge_atTop ((L₀ : ℝ) / a)]
    with n hwin hlarge ω hgood x hx H hH hHn m q hm hq hcount
  have hmin : L₀ ≤ L n := by
    have hc := Nat.le_ceil (a * Real.log ((n : ℝ) + 2) / 4)
    have hh : (L₀ : ℝ) ≤ a * Real.log ((n : ℝ) + 2) := by
      simpa only [mul_comm, Function.comp_apply] using (div_le_iff₀ ha).mp hlarge
    have hLr : (L₀ : ℝ) ≤ L n := by
      simp only [L, localSupplyScale, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast hLr
  have hdiv : 4 ∣ L n := ⟨_,rfl⟩
  obtain ⟨hbox, hbudget⟩ := hwin H hH hHn m q hm hq hcount
  have hpatch (u : Vertex) (hu : u ∈ box (0, 0) (uniformSupplyOuter (L n) m q H)) :
      ω ∈ LocalOpenCircle (uniformSupplySite (L n) x u) (L n) ∧
        ∀ dir : Fin 2, ω ∈ LocalLongCrossing (uniformSupplySite (L n) x u) (L n) dir := by
    have hb := uniformSupply_center_box (L n) m q n H x u hx hu hbudget
    apply hgood
    unfold box at hb ⊢
    exact ⟨hb.1.trans (by linarith [Nat.cast_nonneg (α := ℝ) n]), hb.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  obtain ⟨B,hBo,hBi,hBe⟩ := lift (L n) hmin (hL₁ n) hdiv ω x H hH m q hm hq hpatch
  refine ⟨B,hBo,hBi,?_⟩
  intro p hp
  obtain ⟨hh₁,hh₂⟩ := hBe hp
  exact ⟨hh₁.trans hbox, hh₂.trans hbox⟩

end Q23.Repair

#print axioms Q23.Repair.uniform_supply_of_commonLocalGood_of_patch_lift
