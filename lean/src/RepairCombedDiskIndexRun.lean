import RepairCombedDiskBonds

namespace Q23.Repair

/-- An injective interval of consecutive lattice-walk indices, in either
orientation. It is enough to know each consecutive pair differs by one. -/
theorem combed_exact_index_run {n : ℕ} (f : Fin (n+1) → ℤ)
    (hf : Function.Injective f)
    (hs : ∀ i : Fin n, f i.succ = f i.castSucc + 1 ∨
      f i.succ = f i.castSucc - 1) :
    (∀ i : Fin (n+1), f i = f 0 + (i.val : ℤ)) ∨
    (∀ i : Fin (n+1), f i = f 0 - (i.val : ℤ)) := by
  by_cases hn : n = 0
  · subst n
    left
    intro i
    have he : i = 0 := Fin.eq_zero i
    subst i
    simp
  let i₀ : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  have hstep {i : ℕ} (hi : i+1 < n) :
      f ⟨i+2,by omega⟩ - f ⟨i+1,by omega⟩ =
        f ⟨i+1,by omega⟩ - f ⟨i,by omega⟩ := by
    have h₁ := hs ⟨i,by omega⟩
    have h₂ := hs ⟨i+1,hi⟩
    change f ⟨i+1,by omega⟩ = f ⟨i,by omega⟩ + 1 ∨
      f ⟨i+1,by omega⟩ = f ⟨i,by omega⟩ - 1 at h₁
    change f ⟨i+2,by omega⟩ = f ⟨i+1,by omega⟩ + 1 ∨
      f ⟨i+2,by omega⟩ = f ⟨i+1,by omega⟩ - 1 at h₂
    have hne : f ⟨i+2,by omega⟩ ≠ f ⟨i,by omega⟩ := by
      intro h
      have hp := congrArg Fin.val (hf h)
      change i+2 = i at hp
      omega
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> omega
  have hconst : ∀ (k : ℕ) (hk : k<n),
      f ⟨k+1,by omega⟩ - f ⟨k,by omega⟩ = f i₀.succ - f i₀.castSucc := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      exact (hstep hk).trans (ih (by omega))
  have hrun : ∀ (k : ℕ) (hk : k≤n),
      f ⟨k,by omega⟩ = f 0 + (k : ℤ) * (f i₀.succ - f i₀.castSucc) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h₁ := hconst k (by omega)
      have h₂ := ih (by omega)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  rcases hs i₀ with hh|hh
  · left
    intro i
    have hh' : f i₀.succ - f i₀.castSucc = 1 := by omega
    simpa only [hh',mul_one] using hrun i.val (by omega)
  · right
    intro i
    have hh' : f i₀.succ - f i₀.castSucc = -1 := by omega
    simpa only [hh',mul_neg, mul_one,sub_eq_add_neg] using hrun i.val (by omega)

end Q23.Repair
#print axioms Q23.Repair.combed_exact_index_run
