import RepairCycleCutIndex

namespace Q23.Repair

structure SixCutOrder {G : FiniteMultigraph} (S : GraphCycle G) where
  position : Fin 6 → Fin S.length
  increasing : StrictMono position

structure SixCutArcs {G : FiniteMultigraph} (S : GraphCycle G) (O : SixCutOrder S) where
  path : Fin 6 → GraphPath G
  length_eq : ∀ i, (path i).length =
    cycleForwardDistance S.length (O.position i) (O.position (sixCutNext i))
  positive : ∀ i, 0 < (path i).length
  start_eq : ∀ i, (path i).start = S.vertex (O.position i)
  finish_eq : ∀ i, (path i).finish = S.vertex (O.position (sixCutNext i))
  vertex_exact : ∀ i, (path i).vertexSet =
    {v | ∃ j : Fin S.length, v = S.vertex j ∧
      cycleForwardDistance S.length (O.position i) j ≤
        cycleForwardDistance S.length (O.position i) (O.position (sixCutNext i))}
  edge_exact : ∀ i, (path i).edgeSet =
    {e | ∃ j : Fin S.length, e = S.edge j ∧
      cycleForwardDistance S.length (O.position i) j <
        cycleForwardDistance S.length (O.position i) (O.position (sixCutNext i))}

/-- The forward modular distance, expanded without modular arithmetic. -/
private theorem forwardDistance_eq (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b =
      if a.val ≤ b.val then b.val - a.val else b.val + L - a.val := by
  simp only [cycleForwardDistance]
  split_ifs with h
  · have heq : b.val + L - a.val = L + (b.val - a.val) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  · rw [Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)]

/-- An ordinary, non-wrapping half-open forward interval. -/
private theorem forwardDistance_lt_of_lt (L : ℕ) (a b j : Fin L)
    (hab : a.val < b.val) :
    cycleForwardDistance L a j < cycleForwardDistance L a b ↔
      a.val ≤ j.val ∧ j.val < b.val := by
  rw [forwardDistance_eq, forwardDistance_eq]
  simp only [if_pos (show a.val ≤ b.val by omega)]
  split_ifs <;> have := a.isLt <;> have := b.isLt <;> have := j.isLt <;> omega

/-- A wrapping forward interval consists of the tail and the initial segment. -/
private theorem forwardDistance_lt_of_gt (L : ℕ) (a b j : Fin L)
    (hab : b.val < a.val) :
    cycleForwardDistance L a j < cycleForwardDistance L a b ↔
      a.val ≤ j.val ∨ j.val < b.val := by
  rw [forwardDistance_eq, forwardDistance_eq]
  simp only [if_neg (show ¬ a.val ≤ b.val by omega)]
  split_ifs <;> have := a.isLt <;> have := b.isLt <;> have := j.isLt <;> omega

/-- Six strictly sorted markers cover every original edge index exactly once. -/
theorem sixCut_halfopen_partition (L : ℕ) (position : Fin 6 → Fin L)
    (hpos : StrictMono position) (j : Fin L) :
    ∃! i : Fin 6, cycleForwardDistance L (position i) j <
      cycleForwardDistance L (position i) (position (sixCutNext i)) := by
  have h01 : (position 0).val < (position 1).val := hpos (by decide : (0 : Fin 6) < 1)
  have h12 : (position 1).val < (position 2).val := hpos (by decide : (1 : Fin 6) < 2)
  have h23 : (position 2).val < (position 3).val := hpos (by decide : (2 : Fin 6) < 3)
  have h34 : (position 3).val < (position 4).val := hpos (by decide : (3 : Fin 6) < 4)
  have h45 : (position 4).val < (position 5).val := hpos (by decide : (4 : Fin 6) < 5)
  have h05 : (position 0).val < (position 5).val := by omega
  have arc0 : cycleForwardDistance L (position 0) j <
      cycleForwardDistance L (position 0) (position (sixCutNext 0)) ↔
      (position 0).val ≤ j.val ∧ j.val < (position 1).val := by
    simpa [sixCutNext, cycleNext] using forwardDistance_lt_of_lt L (position 0) (position 1) j h01
  have arc1 : cycleForwardDistance L (position 1) j <
      cycleForwardDistance L (position 1) (position (sixCutNext 1)) ↔
      (position 1).val ≤ j.val ∧ j.val < (position 2).val := by
    simpa [sixCutNext, cycleNext] using forwardDistance_lt_of_lt L (position 1) (position 2) j h12
  have arc2 : cycleForwardDistance L (position 2) j <
      cycleForwardDistance L (position 2) (position (sixCutNext 2)) ↔
      (position 2).val ≤ j.val ∧ j.val < (position 3).val := by
    simpa [sixCutNext, cycleNext] using forwardDistance_lt_of_lt L (position 2) (position 3) j h23
  have arc3 : cycleForwardDistance L (position 3) j <
      cycleForwardDistance L (position 3) (position (sixCutNext 3)) ↔
      (position 3).val ≤ j.val ∧ j.val < (position 4).val := by
    simpa [sixCutNext, cycleNext] using forwardDistance_lt_of_lt L (position 3) (position 4) j h34
  have arc4 : cycleForwardDistance L (position 4) j <
      cycleForwardDistance L (position 4) (position (sixCutNext 4)) ↔
      (position 4).val ≤ j.val ∧ j.val < (position 5).val := by
    simpa [sixCutNext, cycleNext] using forwardDistance_lt_of_lt L (position 4) (position 5) j h45
  have arc5 : cycleForwardDistance L (position 5) j <
      cycleForwardDistance L (position 5) (position (sixCutNext 5)) ↔
      (position 5).val ≤ j.val ∨ j.val < (position 0).val := by
    simpa [sixCutNext, cycleNext] using forwardDistance_lt_of_gt L (position 5) (position 0) j h05
  have hcover : ∃ i : Fin 6, cycleForwardDistance L (position i) j <
      cycleForwardDistance L (position i) (position (sixCutNext i)) := by
    by_cases h0 : j.val < (position 0).val
    · exact ⟨5, arc5.mpr (Or.inr h0)⟩
    by_cases h1 : j.val < (position 1).val
    · exact ⟨0, arc0.mpr ⟨by omega, h1⟩⟩
    by_cases h2 : j.val < (position 2).val
    · exact ⟨1, arc1.mpr ⟨by omega, h2⟩⟩
    by_cases h3 : j.val < (position 3).val
    · exact ⟨2, arc2.mpr ⟨by omega, h3⟩⟩
    by_cases h4 : j.val < (position 4).val
    · exact ⟨3, arc3.mpr ⟨by omega, h4⟩⟩
    by_cases h5 : j.val < (position 5).val
    · exact ⟨4, arc4.mpr ⟨by omega, h5⟩⟩
    exact ⟨5, arc5.mpr (Or.inl (by omega))⟩
  have classify (k : Fin 6) (hk : cycleForwardDistance L (position k) j <
      cycleForwardDistance L (position k) (position (sixCutNext k))) :
      (k = 0 ∧ (position 0).val ≤ j.val ∧ j.val < (position 1).val) ∨
      (k = 1 ∧ (position 1).val ≤ j.val ∧ j.val < (position 2).val) ∨
      (k = 2 ∧ (position 2).val ≤ j.val ∧ j.val < (position 3).val) ∨
      (k = 3 ∧ (position 3).val ≤ j.val ∧ j.val < (position 4).val) ∨
      (k = 4 ∧ (position 4).val ≤ j.val ∧ j.val < (position 5).val) ∨
      (k = 5 ∧ ((position 5).val ≤ j.val ∨ j.val < (position 0).val)) := by
    fin_cases k
    · exact Or.inl ⟨rfl, arc0.mp hk⟩
    · exact Or.inr (Or.inl ⟨rfl, arc1.mp hk⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, arc2.mp hk⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, arc3.mp hk⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, arc4.mp hk⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, arc5.mp hk⟩))))
  obtain ⟨i, hi⟩ := hcover
  refine ⟨i, hi, ?_⟩
  intro k hk
  have hi' := classify i hi
  have hk' := classify k hk
  rcases hi' with ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ <;>
    rcases hk' with ⟨rfl, hk'⟩ | ⟨rfl, hk'⟩ | ⟨rfl, hk'⟩ | ⟨rfl, hk'⟩ | ⟨rfl, hk'⟩ | ⟨rfl, hk'⟩
  all_goals try rfl
  all_goals exfalso
  all_goals clear hi hk classify arc0 arc1 arc2 arc3 arc4 arc5 hpos
  all_goals omega


end Q23.Repair
#print axioms Q23.Repair.sixCut_halfopen_partition
