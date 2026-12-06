import RepairData
import HardCounting

open scoped Classical

namespace Q23.Repair

/-- Finite key-set stratification, adapted from the inspected legacy theorem
Q23.supplyP2_card_le_choose_mul (source hash recorded in the repair outbox).
This lemma uses only mathlib and is not a geometric assumption. -/
theorem card_le_choose_mul {α β : Type*} [DecidableEq β]
    (F : Finset α) (U : Finset β) (key : α → Finset β) (k B : ℕ)
    (hkey : ∀ a ∈ F, key a ⊆ U ∧ (key a).card = k)
    (hfiber : ∀ K ∈ U.powersetCard k, (F.filter (fun a => key a = K)).card ≤ B) :
    F.card ≤ Nat.choose U.card k * B := by
  classical
  have hmaps : ∀ a ∈ F, key a ∈ U.powersetCard k := by
    intro a ha
    exact Finset.mem_powersetCard.mpr (hkey a ha)
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps B hfiber
  simpa only [Finset.card_powersetCard, Nat.mul_comm] using h

/-- For fixed K, the recorded input subset inside its editable union determines
the entire input edge set; fixed-root SAW injectivity is supplied explicitly. -/
theorem fixedKey_card_le_two_pow (ω : Environment) (n : ℕ) (v : Vertex)
    (Φ : SAW v n → RepairWalk v) (η : RepairWalk v) (K U : Finset Edge)
    (hinj : Function.Injective (@walkEdges v n))
    (hsupport : ∀ γ : SAW v n, defectEdges ω γ = K → Φ γ = η →
      ∀ e ∈ repairWalkDiff γ η, e ∈ U) :
    (Finset.univ.filter (fun γ : SAW v n => defectEdges ω γ = K ∧ Φ γ = η)).card ≤
      2 ^ U.card := by
  classical
  let F := Finset.univ.filter (fun γ : SAW v n => defectEdges ω γ = K ∧ Φ γ = η)
  have houtside (γ : SAW v n) (hγ : γ ∈ F) (e : Edge) (he : e ∉ U) :
      e ∈ walkEdges γ ↔ e ∈ walkEdges η.2 := by
    have hγ' := (Finset.mem_filter.mp hγ).2
    constructor
    · intro hmem
      by_contra hnot
      exact he (hsupport γ hγ'.1 hγ'.2 e
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)))
    · intro hmem
      by_contra hnot
      exact he (hsupport γ hγ'.1 hγ'.2 e
        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)))
  have hcard : F.card ≤ U.powerset.card := by
    apply Finset.card_le_card_of_injOn (fun γ => walkEdges γ ∩ U)
    · intro γ _
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro γ hγ δ hδ hsame
      apply hinj
      ext e
      by_cases he : e ∈ U
      · have := Finset.ext_iff.mp hsame e
        simpa only [Finset.mem_inter, he, and_true] using this
      · exact (houtside γ hγ e he).trans (houtside δ hδ e he).symm
  simpa only [Finset.card_powerset] using hcard

/-- The entire encoding argument, conditional ONLY on the public fixed-root
SAW edge-set uniqueness lemma being supplied by the hard stream. -/
theorem fiber_bound_of_support_of_injective (ω : Environment) (A : ℝ) (D n M : ℕ)
    (v : Vertex) (hinj : Function.Injective (@walkEdges v n))
    (hbudget : EdgeBudget A D n M v) (Φ : SAW v n → RepairWalk v)
    (hsupport : ∀ γ, ∀ e ∈ repairWalkDiff γ (Φ γ),
      e ∈ repairSupport A n (defectEdges ω γ)) (k : ℕ) (η : RepairWalk v) :
    (repairFiber ω n v k Φ η).card ≤ (D * n ^ 2).choose k * 2 ^ (k * M) := by
  classical
  obtain ⟨F, hFcard, hF, hU⟩ := hbudget
  have hkey : ∀ γ ∈ repairFiber ω n v k Φ η,
      defectEdges ω γ ⊆ F ∧ (defectEdges ω γ).card = k := by
    intro γ hγ
    exact ⟨(Finset.filter_subset _ _).trans (hF γ), (Finset.mem_filter.mp hγ).2.1⟩
  have hfiber : ∀ K ∈ F.powersetCard k,
      ((repairFiber ω n v k Φ η).filter (fun γ => defectEdges ω γ = K)).card ≤
        2 ^ (k * M) := by
    intro K hK
    obtain ⟨hKF, hKcard⟩ := Finset.mem_powersetCard.mp hK
    obtain ⟨U, hUmem, hUcard⟩ := hU K hKF
    have hsub : (repairFiber ω n v k Φ η).filter (fun γ => defectEdges ω γ = K) ⊆
        Finset.univ.filter (fun γ : SAW v n => defectEdges ω γ = K ∧ Φ γ = η) := by
      intro γ hγ
      have hγ' := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ'.2,
        (Finset.mem_filter.mp hγ'.1).2.2⟩
    have hfixed := fixedKey_card_le_two_pow ω n v Φ η K U hinj (by
      intro γ hγK hγη e he
      apply (hUmem e).mpr
      rw [← hγK]
      exact hsupport γ e (by simpa only [hγη] using he))
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ 2 ^ U.card := hfixed
      _ ≤ 2 ^ (k * M) := by
        apply Nat.pow_le_pow_right (by omega)
        simpa only [hKcard] using hUcard
  calc
    _ ≤ F.card.choose k * 2 ^ (k * M) :=
      card_le_choose_mul _ F (defectEdges ω) k (2 ^ (k * M)) hkey hfiber
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_choose k hFcard)

/-- §4.4: record K and the original edge subset inside the fixed editable union.
This is the precise binomial estimate (1.3), before logarithmic absorption. -/
theorem fiber_bound_of_support (ω : Environment) (A : ℝ) (D n M : ℕ) (v : Vertex)
    (hbudget : EdgeBudget A D n M v) (Φ : SAW v n → RepairWalk v)
    (hsupport : ∀ γ, ∀ e ∈ repairWalkDiff γ (Φ γ),
      e ∈ repairSupport A n (defectEdges ω γ)) (k : ℕ) (η : RepairWalk v) :
    (repairFiber ω n v k Φ η).card ≤ (D * n ^ 2).choose k * 2 ^ (k * M) := by
  exact fiber_bound_of_support_of_injective ω A D n M v
    (Q23.walkEdges_injective v n) hbudget Φ hsupport k η

end Q23.Repair

#print axioms Q23.Repair.card_le_choose_mul
#print axioms Q23.Repair.fixedKey_card_le_two_pow
#print axioms Q23.Repair.fiber_bound_of_support_of_injective
#print axioms Q23.Repair.fiber_bound_of_support
