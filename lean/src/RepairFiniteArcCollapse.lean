import RepairPlanarArcCollapse
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

open Set
namespace Q23.Repair

/-- A continuous map equal to the identity away from a compact set is
proper (and hence closed). This is used before and after conjugating charts. -/
theorem proper_of_continuous_fixed_off_compact (f : Plane → Plane) (hf : Continuous f)
    {E : Set Plane} (hE : IsCompact E) (hfix : ∀ x ∉ E, f x = x) :
    IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf,?_⟩
  intro K hK
  apply (hE.union hK).of_isClosed_subset (hK.isClosed.preimage hf)
  intro x hx
  by_cases he : x ∈ E
  · exact Or.inl he
  · exact Or.inr (hfix x he ▸ hx)

/-- A coordinate chart turns the explicit rectangle model into an actual
collapse of the designated arc, fixed off the prescribed neighborhood. -/
theorem exists_collapse_of_arc_chart
    (e : Plane ≃ₜ Plane) {A U : Set Plane}
    (hA : e '' A = horizontalCollapseArc) (ε : ℝ) (hε : 0 < ε)
    (htube : e ⁻¹' (Icc (-(1+ε)) (1+ε) ×ˢ Icc (-ε) ε) ⊆ U) :
    ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ x ∉ U, f x = x) ∧
      ∀ x y, f x = f y ↔ x = y ∨ x ∈ A ∧ y ∈ A := by
  let f := e.symm ∘ collapsePlane (1+ε) ε ∘ e
  let box : Set Plane := Icc (-(1+ε)) (1+ε) ×ˢ Icc (-ε) ε
  have hc : Continuous f :=
    e.symm.continuous.comp ((continuous_collapsePlane _ _).comp e.continuous)
  have hB : 1 < 1+ε := by linarith
  have hfix (x : Plane) (h : x ∉ e ⁻¹' box) : f x = x := by
    change e x ∉ box at h
    have hor : 1+ε ≤ |(e x).1| ∨ ε ≤ |(e x).2| := by
      by_contra! hn
      exact h ⟨abs_le.mp hn.1.le,abs_le.mp hn.2.le⟩
    change e.symm (collapsePlane (1+ε) ε (e x)) = x
    rw [collapsePlane_eq_self hB hε _ hor,e.symm_apply_apply]
  have hbox : IsCompact (e ⁻¹' box) := e.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  refine ⟨f,hc,proper_of_continuous_fixed_off_compact f hc hbox hfix,
    e.symm.surjective.comp ((collapsePlane_surjective hB hε).comp e.surjective),
    fun x hx => hfix x (fun h => hx (htube h)),?_⟩
  have mem (x : Plane) : e x ∈ horizontalCollapseArc ↔ x ∈ A := by
    rw [← hA]
    exact e.injective.mem_set_image
  intro x y
  change e.symm (collapsePlane (1+ε) ε (e x)) = e.symm (collapsePlane (1+ε) ε (e y)) ↔ _
  rw [e.symm.injective.eq_iff,collapsePlane_fiber hB hε,e.injective.eq_iff,mem,mem]

/-- Compose finitely many local collapses in pairwise disjoint supports.
The combined map has exactly the designated arc fibers and no others. -/
theorem exists_finite_supported_collapse {ι : Type*} [Fintype ι]
    (U A : ι → Set Plane) (Keep : Set Plane) (hsub : ∀ i, A i ⊆ U i)
    (hdis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (single : ∀ i, ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ x ∉ U i, f x = x) ∧ (∀ x ∈ Keep, f x = x) ∧
      ∀ x y, f x = f y ↔ x = y ∨ x ∈ A i ∧ y ∈ A i) :
    ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ x, (∀ i, x ∉ U i) → f x = x) ∧
      (∀ x ∈ Keep, f x = x) ∧ (∀ i x, f x ∈ U i ↔ x ∈ U i) ∧
      ∀ x y, f x = f y ↔ x = y ∨ ∃ i, x ∈ A i ∧ y ∈ A i := by
  classical
  have one (i : ι) (f : Plane → Plane) (hfix : ∀ x ∉ U i, f x = x)
      (hfib : ∀ x y, f x = f y ↔ x = y ∨ x ∈ A i ∧ y ∈ A i)
      (j : ι) (x : Plane) : f x ∈ U j ↔ x ∈ U j := by
    have own (hx : x ∈ U i) : f x ∈ U i := by
      by_contra h
      rcases (hfib (f x) x).mp (hfix _ h) with he|he
      · exact h (he.symm ▸ hx)
      · exact h (hsub _ he.1)
    by_cases hx : x ∈ U i
    · by_cases hij : i = j
      · subst j
        exact iff_of_true (own hx) hx
      · exact iff_of_false (fun h => disjoint_left.mp (hdis _ _ hij) (own hx) h)
          (fun h => disjoint_left.mp (hdis _ _ hij) hx h)
    · rw [hfix _ hx]
  have build (s : Finset ι) :
      ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
        (∀ x, (∀ i ∈ s, x ∉ U i) → f x = x) ∧
        (∀ x ∈ Keep, f x = x) ∧ (∀ i x, f x ∈ U i ↔ x ∈ U i) ∧
        ∀ x y, f x = f y ↔ x = y ∨ ∃ i ∈ s, x ∈ A i ∧ y ∈ A i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨id,continuous_id,isProperMap_id,Function.surjective_id,?_,?_,?_,?_⟩
      · simp
      · simp
      · simp
      · simp
    | @insert i s hi ih =>
      obtain ⟨f,hf,hfp,hfs,hfix,hkeep,hmem,hfib⟩ := ih
      obtain ⟨g,hg,hgp,hgs,gfix,gkeep,gfib⟩ := single i
      have preserve (j : ι) (x : Plane) : (g ∘ f) x ∈ U j ↔ x ∈ U j :=
        (one i g gfix gfib j (f x)).trans (hmem j x)
      have prev_fixes (x : Plane) (hx : x ∈ U i) : f x = x := by
        apply hfix
        intro j hj h
        exact disjoint_left.mp (hdis i j (fun e => hi (e.symm ▸ hj))) hx h
      refine ⟨g ∘ f,hg.comp hf,hgp.comp hfp,hgs.comp hfs,?_,?_,preserve,?_⟩
      · intro x hx
        have h := hfix x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        change g (f x) = x
        rw [h,gfix x (hx i (Finset.mem_insert_self _ _))]
      · intro x hx
        change g (f x) = x
        rw [hkeep x hx,gkeep x hx]
      · intro x y
        change g (f x) = g (f y) ↔ x = y ∨ ∃ j ∈ insert i s, x ∈ A j ∧ y ∈ A j
        rw [gfib,hfib]
        constructor
        · rintro ((rfl|⟨j,hj,hx,hy⟩)|⟨hx,hy⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨j,Finset.mem_insert_of_mem hj,hx,hy⟩
          · have hx' := (hmem i x).mp (hsub i hx)
            have hy' := (hmem i y).mp (hsub i hy)
            rw [prev_fixes x hx'] at hx
            rw [prev_fixes y hy'] at hy
            exact Or.inr ⟨i,Finset.mem_insert_self _ _,hx,hy⟩
        · rintro (rfl|⟨j,hj,hx,hy⟩)
          · exact Or.inl (Or.inl rfl)
          · rcases Finset.mem_insert.mp hj with he|hj
            · subst j
              exact Or.inr ⟨(prev_fixes x (hsub i hx)).symm ▸ hx,
                (prev_fixes y (hsub i hy)).symm ▸ hy⟩
            · exact Or.inl (Or.inr ⟨j,hj,hx,hy⟩)
  obtain ⟨f,hf,hprop,hsur,hfix,hkeep,hmem,hfib⟩ := build Finset.univ
  exact ⟨f,hf,hprop,hsur,fun x h => hfix x (fun i _ => h i),hkeep,hmem,
    fun x y => by simpa only [Finset.mem_univ,true_and] using hfib x y⟩

#print axioms proper_of_continuous_fixed_off_compact
#print axioms exists_collapse_of_arc_chart
#print axioms exists_finite_supported_collapse
end Q23.Repair
