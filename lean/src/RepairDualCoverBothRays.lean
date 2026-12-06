import RepairDualCoverRaySpec

open Set
namespace Q23.RepairPercolation

/-- The union of components meeting the positive boundary ray cannot cut
only those ray edges: it would give an odd cut in an even frontier. -/
theorem actual_cover_boundary_both_rays : CoverBoundaryBothRays := by
  classical
  intro E heven hodd
  by_contra bad
  let K (x : Vertex) : Prop := ∃ k : ℤ, 0 ≤ k ∧ (true,(k,-1)) ∈ E ∧
    Relation.ReflTransGen (coverBondAdj E) (k,0) x
  let side (x : Vertex) : Bool := decide (K x ∧ 0 ≤ x.2)
  have same {e : CoverDualBond} (he : e ∈ E) :
      K (coverDualSrc e) ↔ K (coverDualDst e) := by
    constructor
    · rintro ⟨k,hk,ke,h⟩
      exact ⟨k,hk,ke,h.tail ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩⟩
    · rintro ⟨k,hk,ke,h⟩
      exact ⟨k,hk,ke,h.tail ⟨e,he,Or.inr ⟨rfl,rfl⟩⟩⟩
  have source (k : ℤ) (hk : 0 ≤ k) (he : (true,(k,-1)) ∈ E) :
      K (k,0) := ⟨k,hk,he,Relation.ReflTransGen.refl⟩
  have sourceneg (l : ℤ) (hl : l < 0) (he : (true,(l,-1)) ∈ E) :
      ¬ K (l,0) := by
    rintro ⟨k,hk,ke,h⟩
    exact bad ⟨k,l,hk,hl,ke,he,h⟩
  have cuts (e : CoverDualBond) (he : e ∈ E) :
      (side (coverDualSrc e) ≠ side (coverDualDst e)) ↔
        e.1 = true ∧ e.2.2 = -1 ∧ 0 ≤ e.2.1 := by
    rcases e with ⟨b,x,y⟩
    cases b
    · have eq := same he
      change K (x,y) ↔ K (x+1,y) at eq
      have es : side (coverDualSrc (false,(x,y))) =
          side (coverDualDst (false,(x,y))) := by
        simp only [side,coverDualSrc,coverDualDst,Bool.false_eq_true,if_false]
        by_cases h : K (x,y)
        · simp [h,eq.mp h]
        · have hh : ¬ K (x+1,y) := fun q => h (eq.mpr q)
          simp [h,hh]
      simp [es]
    · have eq := same he
      change K (x,y) ↔ K (x,y+1) at eq
      by_cases hy : y = -1
      · subst y
        by_cases hx : 0 ≤ x
        · have p := source x hx he
          have q : K (x,-1) := eq.mpr p
          simp [side,coverDualSrc,coverDualDst,p,q,hx]
        · have fl := sourceneg x (by omega) he
          have fr : ¬ K (x,-1) := fun h => fl (eq.mp h)
          simp [side,coverDualSrc,coverDualDst,fl,fr,hx]
      · have es : side (coverDualSrc (true,(x,y))) =
            side (coverDualDst (true,(x,y))) := by
          simp only [side,coverDualSrc,coverDualDst,if_pos rfl]
          by_cases h : K (x,y)
          · simp only [h,eq.mp h,true_and]
            by_cases p : 0 ≤ y
            · simp [p,eq.mp h,show 0 ≤ y+1 by omega]
            · simp [p,show ¬ 0 ≤ y+1 by omega]
          · have hh : ¬ K (x,y+1) := fun q => h (eq.mpr q)
            simp [h,hh]
        simp [es,hy]
  have heq : (E.filter fun e => side (coverDualSrc e) ≠ side (coverDualDst e)) =
      E.filter (fun e => e.1 = true ∧ e.2.2 = -1 ∧ 0 ≤ e.2.1) := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁,(cuts e h₁).mp h₂⟩,
      fun ⟨h₁,h₂⟩ => ⟨h₁,(cuts e h₁).mpr h₂⟩⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (heq ▸ heven side)

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.actual_cover_boundary_both_rays
