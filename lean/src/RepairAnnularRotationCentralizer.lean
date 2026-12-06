import RepairAnnularRotation

namespace Q23.Repair.AnnularSlit

open Function

/-- Pairings compatible with a common signed cyclic order commute, since
in that coordinate they are additions by constants. -/
theorem fin_rotations_commute {r : ℕ} [NeZero r] (a b : Fin r) :
    Function.Commute (fun i : Fin r => a+i) (fun i : Fin r => b+i) := by
  intro i
  simp only
  ac_rfl

/-- An arbitrary pairing commuting with one full-turn successor is itself
a rotation in that enumeration. A signed order can therefore be compared
via commutation without comparing two geometric angle charts directly. -/
theorem fin_commutes_successor_is_rotation {n : ℕ} (p : Fin (n+1) → Fin (n+1))
    (hp : ∀ i, p (i+1) = p i+1) :
    ∀ i, p i = p 0+i := by
  intro i
  have h (k : ℕ) (hk : k < n+1) : p ⟨k,hk⟩ = p 0 + ⟨k,hk⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n+1 := by omega
      have he : (⟨k,hk'⟩ : Fin (n+1)) + 1 = ⟨k+1,hk⟩ := by
        apply Fin.ext
        rw [Fin.val_add]
        by_cases h : n = 0
        · omega
        · have h1 : (1 : Fin (n+1)).val = 1 := by
            change 1 % (n+1) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1]
          exact Nat.mod_eq_of_lt hk
      rw [← he,hp,ih hk',add_assoc]
  exact h i.val i.isLt

end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.fin_commutes_successor_is_rotation
