import RepairFiniteSizeData

open Filter
open scoped Topology BigOperators
namespace Q23.RepairPercolation.FiniteSize

private def flipAt {ι : Type} [DecidableEq ι] (i : ι) (a : ι → Bool) : ι → Bool :=
  Function.update a i (!(a i))

private theorem flipAt_involutive {ι : Type} [DecidableEq ι] (i : ι) :
    Function.Involutive (flipAt i) := by
  intro a
  simp [flipAt, Function.update_idem, Function.update_eq_self]

private theorem flipAt_pivotal {ι : Type} [DecidableEq ι] (A : Set (ι → Bool)) (i : ι)
    (a : ι → Bool) : flipAt i a ∈ boolPivotal A i ↔ a ∈ boolPivotal A i := by
  simp [boolPivotal, flipAt]

private theorem flipAt_prod {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (p : ℝ) (a : ι → Bool) :
    (∏ j ∈ (Finset.univ : Finset ι).erase i, (if flipAt i a j = true then p else 1-p)) =
      ∏ j ∈ (Finset.univ : Finset ι).erase i, (if a j = true then p else 1-p) := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [flipAt, Function.update_of_ne hji]

private theorem flipAt_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (g : (ι → Bool) → ℝ) (hg : ∀ a, g (flipAt i a) = g a) :
    (∑ a : ι → Bool, if a i = true then g a else 0) =
      ∑ a : ι → Bool, if a i = false then g a else 0 := by
  let e := Function.Involutive.toPerm (flipAt i) (flipAt_involutive i)
  apply Fintype.sum_equiv e
  intro a
  have hf : e a = flipAt i a := rfl
  rw [hf, hg]
  cases h : a i <;> simp [flipAt, h]

private theorem weighted_flip_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (p : ℝ) (g : (ι → Bool) → ℝ) (hg : ∀ a, g (flipAt i a) = g a) :
    (∑ a : ι → Bool, (if a i = true then p else 1-p) * g a) =
      ∑ a : ι → Bool, if a i = false then g a else 0 := by
  have hpair := flipAt_sum i g hg
  calc
    _ = ∑ a : ι → Bool, ((1-p) * (if a i = false then g a else 0) +
        p * (if a i = true then g a else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      cases h : a i <;> simp
    _ = (1-p) * (∑ a : ι → Bool, if a i = false then g a else 0) +
        p * (∑ a : ι → Bool, if a i = true then g a else 0) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by rw [hpair]; ring

private noncomputable def pivotalWeight {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) (i : ι) (p : ℝ) (a : ι → Bool) : ℝ := by
  classical
  exact if a ∈ boolPivotal A i then
    ∏ j ∈ (Finset.univ : Finset ι).erase i, (if a j = true then p else 1-p)
  else 0

private theorem pivotal_poly_as_slice {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) (i : ι) (p : ℝ) :
    boolPolynomial (boolPivotal A i) p =
      ∑ a : ι → Bool, if a i = false then pivotalWeight A i p a else 0 := by
  classical
  let g := pivotalWeight A i p
  have hg : ∀ a, g (flipAt i a) = g a := by
    intro a
    simp only [g, pivotalWeight, flipAt_pivotal, flipAt_prod]
  calc
    boolPolynomial (boolPivotal A i) p =
        ∑ a : ι → Bool, (if a i = true then p else 1-p) * g a := by
      unfold boolPolynomial
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_prod_erase Finset.univ (fun j => if a j = true then p else 1-p)
        (Finset.mem_univ i)]
      dsimp [g, pivotalWeight]
      by_cases h : a ∈ boolPivotal A i <;> simp [h]
    _ = _ := weighted_flip_sum i p g hg

/-- Increasing events turn the signed section difference into pivot mass. -/
theorem bool_slice_eq_pivotal_of_atoms (hatoms : BoolAtomsLaw) : BoolSliceLaw := by
  classical
  intro ι _ _ A hA i p hp0 hp1
  rw [hatoms ι (boolPivotal A i) p hp0 hp1, pivotal_poly_as_slice]
  unfold boolSliceDifference
  apply Finset.sum_congr rfl
  intro a _
  by_cases hai : a i = false
  · simp only [hai, ↓reduceIte]
    have hmono : Function.update a i false ∈ A → Function.update a i true ∈ A := by
      apply hA
      intro j hj
      by_cases hji : j = i
      · subst j
        simp
      · simpa [Function.update_of_ne hji] using hj
    by_cases hfalse : Function.update a i false ∈ A
    · have htrue := hmono hfalse
      simp [pivotalWeight, boolPivotal, hfalse, htrue]
    · by_cases htrue : Function.update a i true ∈ A <;>
        simp [pivotalWeight, boolPivotal, hfalse, htrue]
  · simp [hai]

/-- The pivot ignores its own bit; off mass is (1-p) times total pivot mass,
including endpoints. No division or positivity of the pivot event is needed. -/
theorem bool_pivotal_off_mass_of_atoms (hatoms : BoolAtomsLaw) : BoolOffMassLaw := by
  classical
  intro ι _ _ A i p hp0 hp1
  rw [hatoms ι (boolPivotal A i ∩ Aᶜ) p hp0 hp1,
    hatoms ι (boolPivotal A i) p hp0 hp1, pivotal_poly_as_slice]
  have hmem (a : ι → Bool) : a ∈ boolPivotal A i ∩ Aᶜ ↔
      a ∈ boolPivotal A i ∧ a i = false := by
    constructor
    · rintro ⟨hpiv, hnA⟩
      refine ⟨hpiv, ?_⟩
      cases h : a i with
      | false => rfl
      | true =>
        have hu : Function.update a i true = a := Function.update_eq_self_iff.mpr h.symm
        exact False.elim (hnA (hu ▸ hpiv.2))
    · rintro ⟨hpiv, hfalse⟩
      refine ⟨hpiv, ?_⟩
      have hu : Function.update a i false = a := Function.update_eq_self_iff.mpr hfalse.symm
      exact hu ▸ hpiv.1
  unfold boolPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if a j = true then p else 1-p)
    (Finset.mem_univ i)]
  simp only [hmem]
  cases h : a i <;> simp [pivotalWeight]

/-- Actual finite Russo assembly. Clamp probability agrees LOCALLY with its
polynomial at p in (0,1); differentiability is not asserted at 0 or 1. -/
theorem finite_bool_russo_of_children
    (hatoms : BoolAtomsLaw) (halgebra : BoolDerivativeLaw) (hslice : BoolSliceLaw) :
    BoolRussoLaw := by
  intro ι _ _ A hA p hp0 hp1
  have heq : (fun t : ℝ => boolProb t A) =ᶠ[nhds p] boolPolynomial A := by
    filter_upwards [lt_mem_nhds hp0, gt_mem_nhds hp1] with t ht0 ht1
    exact hatoms ι A t ht0.le ht1.le
  have hd := (halgebra ι A p).congr_of_eventuallyEq heq
  have hcoeff : (∑ i : ι, boolSliceDifference A i p) =
      ∑ i : ι, boolProb p (boolPivotal A i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hslice ι A hA i p hp0.le hp1.le
  rw [hcoeff] at hd
  exact hd

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.bool_slice_eq_pivotal_of_atoms
#print axioms Q23.RepairPercolation.FiniteSize.bool_pivotal_off_mass_of_atoms
#print axioms Q23.RepairPercolation.FiniteSize.finite_bool_russo_of_children
