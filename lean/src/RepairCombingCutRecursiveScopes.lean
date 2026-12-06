import RepairCombingCutActualCutSplit
import RepairCombingCutTwoRootBFS

open Set SimpleGraph
namespace Q23.Repair
universe u
variable {V : Type u} {H : SimpleGraph V}

namespace GateSide
variable (S : GateSide H)

theorem projected_twoRootDistance_le (hc : H.Connected) (x a b : V) :
    twoRootDistance (H.induce S.side) (S.project a) (S.project b) (S.project x) ≤
      twoRootDistance H a b x :=
  min_le_min (S.projected_dist_le hc x a) (S.projected_dist_le hc x b)

theorem induced_radius (hc : H.Connected) (a b : V) (D : ℕ)
    (h : ∀ x, twoRootDistance H a b x ≤ D) :
    ∀ x : S.side, twoRootDistance (H.induce S.side) (S.project a) (S.project b) x ≤ D := by
  intro x
  have hp := (S.projected_twoRootDistance_le hc x.val a b).trans (h x)
  exact (show S.project x.val = x from S.project_inside x.property) ▸ hp

/-- In particular, an adhesion vertex next to a cap remains next to its
new root or is itself a root. The contraction does not invalidate the
downward-closure condition used by the bags theorem. -/
theorem induced_near_caps (hc : H.Connected) (a b : V) (A : Set V)
    (h : ∀ x ∈ A, twoRootDistance H a b x ≤ 1) :
    ∀ x : S.side, x.val ∈ A →
      twoRootDistance (H.induce S.side) (S.project a) (S.project b) x ≤ 1 := by
  intro x hx
  have hp := (S.projected_twoRootDistance_le hc x.val a b).trans (h x.val hx)
  exact (show S.project x.val = x from S.project_inside x.property) ▸ hp

end GateSide

/-- Both external caps can project to one gate. Adding a second
root never worsens the inherited two-root metric (or the adhesion
radius). The same statement covers adding an arbitrary second root
for a genuinely one-ended scope. -/
theorem distinct_caps_without_radius_loss (a b : V) (another : ∃ c : V, c ≠ a) :
    ∃ q : V, a ≠ q ∧ ∀ x, twoRootDistance H a q x ≤ twoRootDistance H a b x := by
  classical
  by_cases h : a = b
  · subst b
    obtain ⟨c,hc⟩ := another
    refine ⟨c,hc.symm,fun x => ?_⟩
    unfold twoRootDistance
    rw [min_self]
    exact min_le_left _ _
  · exact ⟨b,h,fun _ => le_rfl⟩

/-- Finite recursive induced pieces. Every leaf is genuinely connected,
has its inherited pair of roots and radius, and has no cut vertex.
A leaf with fewer than three vertices is intentionally allowed. -/
inductive InducedCutPlan (D : ℕ) :
    {V : Type u} → (H : SimpleGraph V) → V → V → Type (u+1)
  | leaf {V : Type u} {H : SimpleGraph V} {a b : V}
      (conn : H.Connected) (radius : ∀ x, twoRootDistance H a b x ≤ D)
      (noCut : ∀ c, (H.induce ({c}ᶜ : Set V)).Preconnected) :
      InducedCutPlan D H a b
  | split {V : Type u} {H : SimpleGraph V} {a b c : V}
      (S : ActualCutSplit H c)
      (left : InducedCutPlan D (H.induce S.left.side) (S.left.project a) (S.left.project b))
      (right : InducedCutPlan D (H.induce S.right.side) (S.right.project a) (S.right.project b)) :
      InducedCutPlan D H a b

private theorem exists_induced_cut_plan_aux (D n : ℕ) :
    ∀ (V : Type u) [Finite V] (H : SimpleGraph V) (a b : V),
      Nat.card V = n → H.Connected → (∀ x, twoRootDistance H a b x ≤ D) →
      Nonempty (InducedCutPlan D H a b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ H a b card conn radius
    classical
    by_cases good : ∀ c : V, (H.induce ({c}ᶜ : Set V)).Preconnected
    · exact ⟨.leaf conn radius good⟩
    · have bad : ∃ c : V, ¬ (H.induce ({c}ᶜ : Set V)).Preconnected := not_forall.mp good
      obtain ⟨c,hc⟩ := bad
      obtain ⟨S⟩ := actual_cut_split_of_deleted_not_preconnected c hc
      have hl : Nat.card S.left.side < n := S.smaller.1.trans_eq card
      have hr : Nat.card S.right.side < n := S.smaller.2.trans_eq card
      obtain ⟨left⟩ := ih _ hl _ (H.induce S.left.side) (S.left.project a) (S.left.project b)
        rfl (S.left.induced_connected conn) (S.left.induced_radius conn a b D radius)
      obtain ⟨right⟩ := ih _ hr _ (H.induce S.right.side) (S.right.project a) (S.right.project b)
        rfl (S.right.induced_connected conn) (S.right.induced_radius conn a b D radius)
      exact ⟨.split S left right⟩

theorem exists_induced_cut_plan [Finite V] (a b : V) (D : ℕ)
    (conn : H.Connected) (radius : ∀ x, twoRootDistance H a b x ≤ D) :
    Nonempty (InducedCutPlan D H a b) :=
  exists_induced_cut_plan_aux D (Nat.card V) V H a b rfl conn radius

end Q23.Repair
#print axioms Q23.Repair.GateSide.induced_near_caps
#print axioms Q23.Repair.exists_induced_cut_plan

#print axioms Q23.Repair.distinct_caps_without_radius_loss
