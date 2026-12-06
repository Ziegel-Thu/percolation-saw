import RepairCombingCutDualTreeCount

open Set SimpleGraph
namespace Q23.Repair

/-- When the Euler budget is sharp, projection to simple dual support
forgets no selected original edge: no dual loop or repeated occurrence
survives. This recovers the exact primal label of a dual tree edge. -/
theorem dual_occurrences_bijective_of_budget
    {G : FiniteMultigraph} {F : Type*}
    (left right : G.Edge → F) (S : Set G.Edge)
    (hb : Nat.card S ≤ Nat.card (dualSelectedGraph left right S).edgeSet) :
    ∃ f : (dualSelectedGraph left right S).edgeSet ≃ S,
      ∀ d, s(left (f d).val,right (f d).val) = d.val := by
  classical
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  let U := (dualSelectedGraph left right S).edgeSet
  let f (d : U) : S := (dual_edge_occurrence left right S d).choose
  have he (d : U) : s(left (f d).val,right (f d).val) = d.val :=
    (dual_edge_occurrence left right S d).choose_spec
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact (he a).symm.trans
      ((congrArg (fun e : S => s(left e.val,right e.val)) h).trans (he b))
  haveI : Finite U := Finite.of_injective f hi
  letI : Fintype U := Fintype.ofFinite _
  letI : Fintype S := Fintype.ofFinite _
  have hcard : Nat.card U = Nat.card S :=
    le_antisymm (Nat.card_le_card_of_injective f hi) hb
  have hb' : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hi,by simpa only [Nat.card_eq_fintype_card] using hcard⟩
  exact ⟨Equiv.ofBijective f hb',he⟩

theorem dual_complement_labels_faithful
    {G : FiniteMultigraph} {F : Type*} [Finite F]
    (left right : G.Edge → F) (T : Set G.Edge)
    (hT : (dualSelectedGraph left right Tᶜ).IsTree)
    (hE : Nat.card (Tᶜ : Set G.Edge) + 1 ≤ Nat.card F) :
    (∀ e ∈ Tᶜ, left e ≠ right e) ∧
    ∀ e f, e ∈ Tᶜ → f ∈ Tᶜ →
      s(left e,right e) = s(left f,right f) → e = f := by
  have hEq := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  have hB : Nat.card (Tᶜ : Set G.Edge) ≤ Nat.card (dualSelectedGraph left right Tᶜ).edgeSet := by omega
  obtain ⟨w,hw⟩ := dual_occurrences_bijective_of_budget left right Tᶜ hB
  constructor
  · intro e he
    obtain ⟨d,hd⟩ := w.surjective ⟨e,he⟩
    have hh := hw d
    rw [hd] at hh
    have hm : s(left e,right e) ∈ (dualSelectedGraph left right Tᶜ).edgeSet :=
      hh.symm ▸ d.property
    exact ((SimpleGraph.mem_edgeSet _).mp hm).ne
  · intro e f he hf h
    obtain ⟨p,hp⟩ := w.surjective ⟨e,he⟩
    obtain ⟨q,hq⟩ := w.surjective ⟨f,hf⟩
    have hh₁ := hw p
    have hh₂ := hw q
    rw [hp] at hh₁
    rw [hq] at hh₂
    have hh : p = q := Subtype.ext (hh₁.symm.trans (h.trans hh₂))
    exact congrArg Subtype.val (hp.symm.trans ((congrArg w hh).trans hq))

end Q23.Repair
#print axioms Q23.Repair.dual_complement_labels_faithful
