import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort

namespace Q23.Repair.AnnularSlit
noncomputable section

private theorem exp_inj_full_turn {x y l : ℝ} (hxl : l ≤ x) (hxu : x < l+2*Real.pi)
    (hyl : l ≤ y) (hyu : y < l+2*Real.pi) (h : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  have hp := Real.pi_pos
  have hzero : m = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have hM := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*Real.pi by positivity)
      linarith
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hh
      have hM := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*Real.pi by positivity)
      linarith
  rwa [hzero,Int.cast_zero,zero_mul,add_zero] at hm

private def rotation {n : ℕ} (k : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  ⟨(· + k),(· - k),fun i => add_sub_cancel_right i k, fun i => sub_add_cancel i k⟩

private def liftSorted {n : ℕ} (φ : Fin (n+1) → ℝ) (k i : Fin (n+1)) : ℝ :=
  φ (i+k) + if i.val+k.val < n+1 then 0 else 2*Real.pi

private theorem rotation_val_wrap {n : ℕ} (k i : Fin (n+1)) (h : ¬ i.val+k.val < n+1) :
    (i+k).val = i.val+k.val-(n+1) := by
  rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := k.isLt; have := i.isLt; omega)]

private theorem liftSorted_strictMono {n : ℕ} (φ : Fin (n+1) → ℝ)
    (hφ : StrictMono φ) (hb : ∀ i, -Real.pi < φ i ∧ φ i ≤ Real.pi) (k : Fin (n+1)) :
    StrictMono (liftSorted φ k) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  unfold liftSorted
  split_ifs with hi hj hj
  · rw [add_zero,add_zero]
    apply hφ
    change (i+k).val < (j+k).val
    rw [Fin.val_add,Fin.val_add,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
    omega
  · rw [add_zero]
    linarith [(hb (i+k)).2,(hb (j+k)).1]
  · omega
  · apply add_lt_add_left
    apply hφ
    change (i+k).val < (j+k).val
    rw [rotation_val_wrap k i hi,rotation_val_wrap k j hj]
    omega

private theorem liftSorted_bounds {n : ℕ} (φ : Fin (n+1) → ℝ)
    (hφ : StrictMono φ) (hb : ∀ i, -Real.pi < φ i ∧ φ i ≤ Real.pi) (k i : Fin (n+1)) :
    φ k ≤ liftSorted φ k i ∧ liftSorted φ k i < φ k + 2*Real.pi := by
  unfold liftSorted
  split_ifs with h
  · rw [add_zero]
    constructor
    · apply hφ.monotone
      change k.val ≤ (i+k).val
      rw [Fin.val_add,Nat.mod_eq_of_lt h]
      omega
    · linarith [(hb (i+k)).2,(hb k).1]
  · constructor
    · linarith [(hb (i+k)).1,(hb k).2]
    · apply add_lt_add_left
      apply hφ
      change (i+k).val < k.val
      rw [rotation_val_wrap k i h]
      have := i.isLt
      omega

/-- An increasing lifted enumeration over one revolution can only be a
cyclic rotation of the enumeration sorted by the usual branch of argument. -/
theorem fin_perm_rotation_of_signed_lifts {n : ℕ}
    (φ L : Fin (n+1) → ℝ) (f : Equiv.Perm (Fin (n+1)))
    (hφ : StrictMono φ) (hb : ∀ i, -Real.pi < φ i ∧ φ i ≤ Real.pi)
    (hL : StrictMono L) (hturn : ∀ i, L i < L 0 + 2*Real.pi)
    (hExp : ∀ i, Circle.exp (L i) = Circle.exp (φ (f i))) :
    ∀ i, f i = i + f 0 := by
  let k := f 0
  let g := f.trans (rotation k).symm
  have hg (i) : g i + k = f i := sub_add_cancel _ _
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (hExp 0)
  have hval (i) : liftSorted φ k (g i) = L i - m * (2*Real.pi) := by
    have hh := liftSorted_bounds φ hφ hb k (g i)
    have hp := hL.monotone (Fin.zero_le i)
    have hu := hturn i
    apply exp_inj_full_turn hh.1 hh.2 (by change φ (f 0) ≤ _; linarith)
      (by change _ < φ (f 0)+_; linarith)
    have he₁ : Circle.exp (liftSorted φ k (g i)) = Circle.exp (φ (f i)) := by
      unfold liftSorted
      rw [hg]
      split <;> simp only [add_zero,Circle.exp_add_two_pi]
    have he₂ : Circle.exp (L i) = Circle.exp (L i - m * (2*Real.pi)) := by
      exact Circle.exp_eq_exp.mpr ⟨m, by ring⟩
    exact he₁.trans ((hExp i).symm.trans he₂)
  have hgm : StrictMono g := by
    intro i j hij
    apply (liftSorted_strictMono φ hφ hb k).lt_iff_lt.mp
    rw [hval,hval]
    exact sub_lt_sub_right (hL hij) _
  have hgid : ∀ i, g i = i := by
    have H := Tuple.unique_monotone (f := id) (σ := g) (τ := Equiv.refl _)
      hgm.monotone monotone_id
    exact fun i => congr_fun H i
  intro i
  rw [← hg i,hgid]

#print axioms Q23.Repair.AnnularSlit.fin_perm_rotation_of_signed_lifts
end
end Q23.Repair.AnnularSlit
