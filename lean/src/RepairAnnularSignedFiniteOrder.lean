import RepairAnnularSignedCylinder
import RepairAnnularSignedFiniteOrderDiscrete

namespace Q23.Repair.AnnularSlit
noncomputable section

/-- The angular ranking in the common fixed coordinate, with the branch
of argument `(-π,π]`. Equal angles are broken by simple index order. -/
def cylinderAngleSort {n : ℕ} (U : Fin n → Circle) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => Complex.arg (U i : ℂ))

theorem cylinderAngleSort_strict {n : ℕ} (U : Fin n → Circle) (h : Function.Injective U) :
    StrictMono (fun i => Complex.arg (U (cylinderAngleSort U i) : ℂ)) := by
  have hm := Tuple.monotone_sort (fun i => Complex.arg (U i : ℂ))
  intro i j hij
  refine lt_of_le_of_ne (hm hij.le) ?_
  intro he
  exact hij.ne ((cylinderAngleSort U).injective (h (Circle.injective_arg he)))

private theorem separated_initial {n : ℕ} (P : Fin n → CylinderPath)
    (hs : ∀ i j, i ≠ j → (P i).Separated (P j)) :
    Function.Injective (fun i => (P i).angle 0) := by
  intro i j h
  by_contra hne
  exact hs i j hne 0 0 h ((P i).start_height.trans (P j).start_height.symm)

private theorem separated_terminal {n : ℕ} (P : Fin n → CylinderPath)
    (hs : ∀ i j, i ≠ j → (P i).Separated (P j)) :
    Function.Injective (fun i => (P i).angle 1) := by
  intro i j h
  by_contra hne
  exact hs i j hne 1 1 h ((P i).finish_height.trans (P j).finish_height.symm)

/-- If the start arguments are already strictly sorted, the matching to
strictly sorted terminal ranks is translation by one finite cyclic shift. -/
theorem CylinderPath.fin_matching_is_rotation {n : ℕ}
    (P : Fin (n+1) → CylinderPath) (U : Fin (n+1) → Circle)
    (f : Equiv.Perm (Fin (n+1)))
    (hs : ∀ i j, i ≠ j → (P i).Separated (P j))
    (hStart : StrictMono (fun i => Complex.arg (((P i).angle 0 : Circle) : ℂ)))
    (hEnd : StrictMono (fun i => Complex.arg (U i : ℂ)))
    (hf : ∀ i, (P i).angle 1 = U (f i)) :
    ∀ i, f i = i + f 0 := by
  let θ (i : Fin (n+1)) := Complex.arg (((P i).angle 0 : Circle) : ℂ)
  let φ (i : Fin (n+1)) := Complex.arg (U i : ℂ)
  have hθ (i : Fin (n+1)) : Circle.exp (θ i) = (P i).angle 0 := Circle.exp_arg _
  let L (i : Fin (n+1)) := (P i).lift (θ i) (hθ i) 1
  have hL : StrictMono L := CylinderPath.signed_family_order P θ hθ hs hStart
  have hturn (i : Fin (n+1)) : L i < L 0 + 2*Real.pi := by
    by_cases hz : i = 0
    · subst i
      linarith [Real.pi_pos]
    · have hi : (0 : Fin (n+1)) < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hz)
      have hb₁ : -Real.pi < θ 0 := Complex.neg_pi_lt_arg _
      have hb₂ : θ i ≤ Real.pi := Complex.arg_le_pi _
      exact ((P 0).signed_lift_between (P i) (hs _ _ hi.ne) _ _ (hθ 0) (hθ i)
        (hStart hi) (by linarith)).2
  apply fin_perm_rotation_of_signed_lifts φ L f hEnd (fun i => ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩) hL hturn
  intro i
  exact ((P i).lift_angle (θ i) (hθ i) 1).trans ((hf i).trans (Circle.exp_arg _).symm)

/-- The two signed families from the same distinct initial angles, matched
at their terminal angles by `π`, induce a cyclic translation after sorting
the physical terminal angles of the first family by the common coordinate.
The result allows different winding numbers for the two families. -/
theorem CylinderPath.fin_terminal_permutation_rotation {n : ℕ}
    (P Q : Fin (n+1) → CylinderPath) (π : Equiv.Perm (Fin (n+1)))
    (hP : ∀ i j, i ≠ j → (P i).Separated (P j))
    (hQ : ∀ i j, i ≠ j → (Q i).Separated (Q j))
    (hStart : ∀ i, (P i).angle 0 = (Q i).angle 0)
    (hEnd : ∀ i, (P i).angle 1 = (Q (π i)).angle 1) :
    let τ := cylinderAngleSort (fun i => (P i).angle 1)
    ∃ δ : Fin (n+1), ∀ i, τ.symm (π i) = τ.symm i + δ := by
  dsimp only
  let σ := cylinderAngleSort (fun i => (P i).angle 0)
  let τ := cylinderAngleSort (fun i => (P i).angle 1)
  let U (i : Fin (n+1)) := (P (τ i)).angle 1
  let f := σ.trans τ.symm
  let g := σ.trans (π.symm.trans τ.symm)
  have hs : StrictMono (fun i => Complex.arg (((P (σ i)).angle 0 : Circle) : ℂ)) :=
    cylinderAngleSort_strict _ (separated_initial P hP)
  have hl : StrictMono (fun i => Complex.arg (U i : ℂ)) :=
    cylinderAngleSort_strict _ (separated_terminal P hP)
  have hf := CylinderPath.fin_matching_is_rotation (P ∘ σ) U f
    (fun i j hij => hP _ _ (fun h => hij (σ.injective h))) hs hl (fun i => by
      change (P (σ i)).angle 1 = (P (τ (τ.symm (σ i)))).angle 1
      rw [τ.apply_symm_apply])
  have hg := CylinderPath.fin_matching_is_rotation (Q ∘ σ) U g
    (fun i j hij => hQ _ _ (fun h => hij (σ.injective h))) (by simpa [Function.comp_def,← hStart] using hs)
    hl (fun i => by
      change (Q (σ i)).angle 1 = (P (τ (τ.symm (π.symm (σ i))))).angle 1
      rw [τ.apply_symm_apply,hEnd,π.apply_symm_apply])
  refine ⟨f 0 - g 0,?_⟩
  intro i
  have hf' := hf (σ.symm (π i))
  have hg' := hg (σ.symm (π i))
  change τ.symm (σ (σ.symm (π i))) = σ.symm (π i) + f 0 at hf'
  change τ.symm (π.symm (σ (σ.symm (π i)))) = σ.symm (π i) + g 0 at hg'
  rw [σ.apply_symm_apply] at hf' hg'
  rw [π.symm_apply_apply] at hg'
  change τ.symm (π i) = τ.symm i + (f 0 - g 0)
  rw [hf',hg']
  abel

#print axioms Q23.Repair.AnnularSlit.CylinderPath.fin_matching_is_rotation
#print axioms Q23.Repair.AnnularSlit.CylinderPath.fin_terminal_permutation_rotation
end
end Q23.Repair.AnnularSlit
