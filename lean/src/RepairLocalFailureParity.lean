import Defs
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
namespace Q23.Repair

/-- Discrete cancellation around a rectangular grid of plaquettes. Horizontal
flux is independent of row when the signed flux through each cell is zero
and the side edges carry zero flux. -/
theorem rectangle_flux_eq {R : Type*} [AddCommGroup R]
    (W H : ℕ) (h v : ℕ → ℕ → R)
    (hside : ∀ j < H, v 0 j = 0 ∧ v W j = 0)
    (hcell : ∀ i < W, ∀ j < H,
      h i (j + 1) = h i j + (v (i + 1) j - v i j)) :
    (∑ i ∈ Finset.range W, h i H) = ∑ i ∈ Finset.range W, h i 0 := by
  have htelescope (j : ℕ) (n : ℕ) :
      (∑ i ∈ Finset.range n, (v (i + 1) j - v i j)) = v n j - v 0 j := by
    induction n with
    | zero => simp
    | succ n hn => rw [Finset.sum_range_succ, hn]; abel
  have hrow (j : ℕ) (hj : j < H) :
      (∑ i ∈ Finset.range W, h i (j + 1)) = ∑ i ∈ Finset.range W, h i j := by
    calc
      _ = ∑ i ∈ Finset.range W, (h i j + (v (i + 1) j - v i j)) :=
        Finset.sum_congr rfl (fun i hi => hcell i (Finset.mem_range.mp hi) j hj)
      _ = _ := by
        rw [Finset.sum_add_distrib, htelescope, (hside j hj).1, (hside j hj).2]
        simp
  have hall (j : ℕ) (hj : j ≤ H) :
      (∑ i ∈ Finset.range W, h i j) = ∑ i ∈ Finset.range W, h i 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hrow j (by omega)).trans (ih (by omega))
  exact hall H le_rfl

/-- The oriented boundary incidence of an open-reachability set yields a
bottom-to-top grid of cut edges. Here one may use global dual reachability for
the mask, so no finite-path concatenation machinery is needed for cancellation.
The index of a dual face is its strip and row; primal row `j` separates dual
rows `j` and `j+1`. -/
theorem rectangle_cut_reaches_top
    (W H : ℕ) (P D : ℕ → ℕ → Prop)
    (hleft : ∀ j ≤ H, P 0 j) (hright : ∀ j ≤ H, ¬ P W j)
    (hbottom : ∀ i < W, D i 0)
    (horiz : ∀ i < W, ∀ j ≤ H, ¬ (P i j ↔ P (i+1) j) → (D i j ↔ D i (j+1)))
    (vert : ∀ i < W, ∀ j < H, i+1 < W → ¬ (P (i+1) j ↔ P (i+1) (j+1)) →
      (D i (j+1) ↔ D (i+1) (j+1))) :
    ∃ i < W, D i (H+1) := by
  classical
  by_contra! hn
  let p : ℕ → ℕ → ℤ := fun i j => if P i j then 1 else 0
  let d : ℕ → ℕ → ℤ := fun i j => if D i j then 1 else 0
  let h (i j : ℕ) : ℤ := (p (i+1) j - p i j) * d i j
  let v (i j : ℕ) : ℤ := (p i (j+1) - p i j) * d i (j+1)
  have hs (j : ℕ) (hj : j < H) : v 0 j = 0 ∧ v W j = 0 := by
    simp [v, p, hleft j (by omega), hleft (j+1) (by omega),
      hright j (by omega), hright (j+1) (by omega)]
  have hc (i : ℕ) (hi : i < W) (j : ℕ) (hj : j < H) :
      h i (j + 1) = h i j + (v (i + 1) j - v i j) := by
    have hh : h i j = (p (i+1) j - p i j) * d i (j+1) := by
      by_cases hp : P i j ↔ P (i+1) j
      · have he : p i j = p (i+1) j := by simp [p, hp]
        simp [h, he]
      · have he : d i j = d i (j+1) := by simp [d, horiz i hi j (by omega) hp]
        simp [h, he]
    have hv : v (i+1) j = (p (i+1) (j+1) - p (i+1) j) * d i (j+1) := by
      by_cases hp : P (i+1) j ↔ P (i+1) (j+1)
      · have he : p (i+1) j = p (i+1) (j+1) := by simp [p, hp]
        simp [v, he]
      · have hi' : i+1 < W := by
          by_contra! hie
          have he : i+1 = W := by omega
          rw [he] at hp
          exact hp (by simp [hright j (by omega), hright (j+1) (by omega)])
        have he : d i (j+1) = d (i+1) (j+1) := by simp [d, vert i hi j hj hi' hp]
        simp [v, he]
    rw [hh, hv]
    unfold h v
    ring
  have htop : ∀ i < W, h i H = 0 := by
    intro i hi
    by_cases hp : P i H ↔ P (i+1) H
    · have he : p i H = p (i+1) H := by simp [p, hp]
      simp [h, he]
    · have hd : ¬ D i H := (horiz i hi H le_rfl hp).not.mpr (hn i hi)
      simp [h, d, hd]
  have hb (n : ℕ) (hn : n ≤ W) :
      (∑ i ∈ Finset.range n, h i 0) = p n 0 - p 0 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hd := hbottom n (by omega)
      simp only [h, d, if_pos hd, mul_one]
      abel
  have heq := rectangle_flux_eq W H h v hs hc
  have hz : (∑ i ∈ Finset.range W, h i H) = 0 :=
    Finset.sum_eq_zero (fun i hi => htop i (Finset.mem_range.mp hi))
  rw [hz, hb W le_rfl] at heq
  simp [p, hleft 0 (by omega), hright 0 (by omega)] at heq

#print axioms rectangle_flux_eq
#print axioms rectangle_cut_reaches_top
end Q23.Repair
