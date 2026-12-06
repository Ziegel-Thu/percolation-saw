import RepairFiniteArcCollapse
import Mathlib.Topology.Separation.Regular

open Set
namespace Q23.Repair

/-- Separate a finite family of pairwise disjoint closed arc supports by
actual pairwise disjoint open sets, inside given individual neighborhoods. -/
theorem disjoint_finite_open_supports {ι : Type*} [Fintype ι]
    (A W : ι → Set Plane) (ha : ∀ i, IsClosed (A i)) (hw : ∀ i, IsOpen (W i))
    (hsub : ∀ i, A i ⊆ W i) (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    ∃ U : ι → Set Plane, (∀ i, IsOpen (U i) ∧ A i ⊆ U i ∧ U i ⊆ W i) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  classical
  have hPair (i j : ι) :
      ∃ O V : Set Plane, IsOpen O ∧ IsOpen V ∧ A i ⊆ O ∧ A j ⊆ V ∧
        (i ≠ j → Disjoint O V) := by
    by_cases h : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun hn => (hn h).elim⟩
    · obtain ⟨a,b,ha,hb,hAa,hAb,hd⟩ := normal_separation (ha i) (ha j) (hdis i j h)
      exact ⟨a,b,ha,hb,hAa,hAb,fun _ => hd⟩
  choose O V hOo hVo hAO hAV hOV using hPair
  let U (i : ι) := W i ∩ ⋂ j, O i j ∩ V j i
  refine ⟨U,?_,?_⟩
  · intro i
    refine ⟨(hw i).inter (isOpen_iInter_of_finite (fun j => (hOo i j).inter (hVo j i))),
      ?_,inter_subset_left⟩
    intro x hx
    exact ⟨hsub i hx,mem_iInter.mpr (fun j => ⟨hAO i j hx,hAV j i hx⟩)⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have hx' := ((mem_iInter.mp hx.2) j).1
    have hy' := ((mem_iInter.mp hy.2) i).2
    exact disjoint_left.mp (hOV i j hij) hx' hy'

/-- Support choices and local charts are combined into one proper
plane map. Degenerate one-point branches are never moved by their own
map; every protected point outside active neighborhoods is fixed. -/
theorem exists_collapse_of_finite_arc_charts {ι : Type*} [Fintype ι]
    (A W : ι → Set Plane) (Keep : Set Plane)
    (ha : ∀ i, IsClosed (A i)) (hw : ∀ i, IsOpen (W i))
    (hsub : ∀ i, A i ⊆ W i) (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hkeep : ∀ i, ¬ (A i).Subsingleton → Disjoint (W i) Keep)
    (chart : ∀ i, ¬ (A i).Subsingleton → ∀ U : Set Plane, IsOpen U → A i ⊆ U →
      ∃ e : Plane ≃ₜ Plane, ∃ ε > 0,
        e '' A i = horizontalCollapseArc ∧
        e ⁻¹' (Icc (-(1+ε)) (1+ε) ×ˢ Icc (-ε) ε) ⊆ U) :
    ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ x, (∀ i, x ∉ W i) → f x = x) ∧ (∀ x ∈ Keep, f x = x) ∧
      ∀ x y, f x = f y ↔ x = y ∨ ∃ i, x ∈ A i ∧ y ∈ A i := by
  classical
  obtain ⟨U,hU,hUd⟩ := disjoint_finite_open_supports A W ha hw hsub hdis
  have single (i : ι) : ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ x ∉ U i, f x = x) ∧ (∀ x ∈ Keep, f x = x) ∧
      ∀ x y, f x = f y ↔ x = y ∨ x ∈ A i ∧ y ∈ A i := by
    by_cases hi : (A i).Subsingleton
    · refine ⟨id,continuous_id,isProperMap_id,Function.surjective_id,
        fun _ _ => rfl,fun _ _ => rfl,?_⟩
      intro x y
      exact ⟨Or.inl,fun h => h.elim id (fun h => hi h.1 h.2)⟩
    · obtain ⟨e,ε,hε,he,hbox⟩ := chart i hi (U i) (hU i).1 (hU i).2.1
      obtain ⟨f,hf,hprop,hfs,hfix,hfib⟩ := exists_collapse_of_arc_chart e he ε hε hbox
      exact ⟨f,hf,hprop,hfs,hfix,fun x h => hfix x
        (fun hx => disjoint_left.mp (hkeep i hi) ((hU i).2.2 hx) h),hfib⟩
  obtain ⟨f,hf,hprop,hfs,hfix,hKeep,_,hfib⟩ :=
    exists_finite_supported_collapse U A Keep (fun i => (hU i).2.1) hUd single
  exact ⟨f,hf,hprop,hfs,fun x h => hfix x (fun i hx => h i ((hU i).2.2 hx)),hKeep,hfib⟩

#print axioms exists_collapse_of_finite_arc_charts
#print axioms disjoint_finite_open_supports
end Q23.Repair
