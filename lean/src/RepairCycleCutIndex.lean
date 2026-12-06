import RepairPlane

namespace Q23.Repair

def cycleForwardDistance (L : ℕ) (a b : Fin L) : ℕ := (b.val + L - a.val) % L

def sixCutNext (i : Fin 6) : Fin 6 := cycleNext 6 (by decide) i

/-- A concrete forward interval of the original cycle indices. The equality
with `(a+t)%L` prevents replacement by an abstract unrelated path. -/
structure CycleArcIndex (L : ℕ) (a b : Fin L) where
  distance_pos : 0 < cycleForwardDistance L a b
  distance_lt : cycleForwardDistance L a b < L
  index : Fin (cycleForwardDistance L a b + 1) → Fin L
  index_val : ∀ i, (index i).val = (a.val + i.val) % L
  injective : Function.Injective index
  first : index 0 = a
  last : index (Fin.last (cycleForwardDistance L a b)) = b
  step : ∀ i : Fin (cycleForwardDistance L a b),
    index i.succ = cycleNext L (by omega) (index i.castSucc)
  vertex_range : ∀ j : Fin L,
    (∃ i, index i = j) ↔ cycleForwardDistance L a j ≤ cycleForwardDistance L a b
  edge_range : ∀ j : Fin L,
    (∃ i : Fin (cycleForwardDistance L a b), index i.castSucc = j) ↔
      cycleForwardDistance L a j < cycleForwardDistance L a b

-- The stated distance is exactly subtraction in the cyclic group `Fin L`.
private lemma cycleForwardDistance_eq_sub (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b = (b - a).val := by
  rw [cycleForwardDistance, Fin.val_sub]
  congr 1
  have ha := a.isLt
  omega

/-- Pure modular-arithmetic leaf, valid also for L=2 and distinct parallel edges. -/
theorem cycleArcIndex_exists (L : ℕ) (a b : Fin L) (hab : a ≠ b) :
    Nonempty (CycleArcIndex L a b) := by
  have hL : 0 < L := by have := a.isLt; omega
  letI : NeZero L := ⟨by omega⟩
  let d := cycleForwardDistance L a b
  have hdlt : d < L := by
    dsimp [d, cycleForwardDistance]
    exact Nat.mod_lt _ hL
  have hdpos : 0 < d := by
    have hn : d ≠ 0 := by
      intro hz
      have hsub : b - a = 0 := by
        apply Fin.ext
        simpa [d, cycleForwardDistance_eq_sub] using hz
      exact hab (sub_eq_zero.mp hsub).symm
    omega
  let f : Fin (d + 1) → Fin L := fun i =>
    a + ⟨i.val, by have := i.isLt; omega⟩
  have fval (i : Fin (d + 1)) : (f i).val = (a.val + i.val) % L := by
    simp only [f, Fin.val_add]
  have fdist (i : Fin (d + 1)) : cycleForwardDistance L a (f i) = i.val := by
    rw [cycleForwardDistance_eq_sub]
    simp [f]
  have finv (j : Fin L) (i : Fin (d + 1))
      (hi : i.val = cycleForwardDistance L a j) : f i = j := by
    have heq : (⟨i.val, by have := i.isLt; omega⟩ : Fin L) = j - a := by
      apply Fin.ext
      simpa [cycleForwardDistance_eq_sub] using hi
    dsimp [f]
    rw [heq]
    simp
  refine ⟨{
    distance_pos := hdpos
    distance_lt := hdlt
    index := f
    index_val := fval
    injective := ?_
    first := ?_
    last := ?_
    step := ?_
    vertex_range := ?_
    edge_range := ?_ }⟩
  · intro i j hij
    apply Fin.ext
    have h := congrArg (cycleForwardDistance L a) hij
    simpa only [fdist] using h
  · apply finv
    simp [cycleForwardDistance_eq_sub]
  · apply finv
    rfl
  · intro i
    apply Fin.ext
    simp only [fval, cycleNext, Fin.val_mk, Fin.val_succ, Fin.val_castSucc]
    simp only [Nat.mod_add_mod, Nat.add_assoc]
  · intro j
    constructor
    · rintro ⟨i, rfl⟩
      rw [fdist]
      have := i.isLt
      omega
    · intro hj
      let i : Fin (d + 1) := ⟨cycleForwardDistance L a j, by omega⟩
      exact ⟨i, finv j i rfl⟩
  · intro j
    constructor
    · rintro ⟨i, rfl⟩
      rw [fdist]
      exact i.isLt
    · intro hj
      let i : Fin d := ⟨cycleForwardDistance L a j, hj⟩
      exact ⟨i, finv j i.castSucc rfl⟩


end Q23.Repair
#print axioms Q23.Repair.cycleArcIndex_exists
