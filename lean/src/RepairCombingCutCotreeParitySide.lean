import RepairCombingCutCotreeOrder
import Mathlib.Data.ZMod.Basic

open Function
namespace Q23.Repair
namespace ParentDepth

variable {F : Type*} (D : ParentDepth F)

theorem below_parent_iff_or {u v : F} :
    D.below u v ↔ u = v ∨ D.below u (D.p v) := by
  classical
  refine ⟨?_,?_⟩
  · intro h
    by_cases hn : u = v
    · exact Or.inl hn
    · exact Or.inr (D.below_parent h hn)
  · rintro (rfl|h)
    · exact D.below_refl _
    · exact D.below_trans h (D.parent_below _)

open Classical in
/-- An honest parent-edge parity label which flips at exactly one
nonroot child has precisely the descendant/non-descendant partition
of that child. No assertion about analogical labels on other cuts is
needed. -/
theorem rayParities_eq_descendant_side
    (j : F) (hj : j ≠ D.root)
    (ray : F → ZMod 2)
    (step : ∀ x, x ≠ D.root → ray x + ray (D.p x) = if x = j then 1 else 0)
    (x : F) :
    ray x = ray D.root + (if D.below j x then 1 else 0) := by
  classical
  have hn : ¬D.below j D.root := by
    intro h
    have := D.below_depth h
    rw [D.d_root] at this
    exact hj (D.zero_root _ (Nat.eq_zero_of_le_zero this))
  have aux : ∀ n x, D.d x = n → ray x = ray D.root + (if D.below j x then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [D.zero_root _ hx,if_neg hn,add_zero]
    | succ n ih =>
      intro x hx
      have hne : x ≠ D.root := by intro h; rw [h,D.d_root] at hx; contradiction
      have hpx : D.d (D.p x) = n := by rw [D.step,hx]; omega
      have hh := step x hne
      have hpx' := ih _ hpx
      have hr : ray x = (if x = j then 1 else 0) + ray (D.p x) := by
        have he := congrArg (· - ray (D.p x)) hh
        rw [add_sub_cancel_right,sub_eq_add_neg,ZMod.neg_eq_self_mod_two] at he
        exact he
      rw [hr,hpx']
      by_cases he : x = j
      · subst x
        have hn' : ¬D.below j (D.p j) := by
          intro h
          have hd := D.below_depth h
          rw [D.step,hx] at hd
          omega
        simp [hn',D.below_refl,add_comm]
      · have h' : D.below j x ↔ D.below j (D.p x) :=
          ⟨fun h => D.below_parent h (Ne.symm he), fun h => D.below_trans h (D.parent_below x)⟩
        simp [he,h']
  exact aux _ _ rfl

end ParentDepth
end Q23.Repair
#print axioms Q23.Repair.ParentDepth.rayParities_eq_descendant_side
