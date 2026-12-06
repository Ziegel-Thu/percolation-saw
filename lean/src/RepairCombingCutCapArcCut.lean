import RepairCombingCutCapShortcut

open Set
namespace Q23.Repair

private theorem cap_distance_cases {n : ℕ} (a b : Fin n) :
    cycleForwardDistance n a b =
      if a.val ≤ b.val then b.val-a.val else b.val+n-a.val := by
  unfold cycleForwardDistance
  split_ifs with h
  · have heq : b.val+n-a.val = n+(b.val-a.val) := by omega
    rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  · rw [Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)]

private theorem cap_distance_segment {n : ℕ} (o a b x : Fin n)
    (hab : cycleForwardDistance n o a ≤ cycleForwardDistance n o b)
    (hx : cycleForwardDistance n a x ≤ cycleForwardDistance n a b) :
    cycleForwardDistance n o x = cycleForwardDistance n o a + cycleForwardDistance n a x := by
  have := o.isLt
  have := a.isLt
  have := b.isLt
  have := x.isLt
  simp only [cap_distance_cases] at hab hx ⊢
  split_ifs at * <;> omega

private theorem cap_distance_inj {n : ℕ} (o a b : Fin n)
    (h : cycleForwardDistance n o a = cycleForwardDistance n o b) : a = b := by
  apply Fin.ext
  have := o.isLt
  have := a.isLt
  have := b.isLt
  simp only [cap_distance_cases] at h
  split_ifs at h <;> omega

/-- Two original vertices in a marked piece split the source cycle into an
old-mountain subarc and its complement. No unrelated path with the same
endpoints is substituted for the removed stretch. -/
theorem AnnularContactInterval.exists_inner_cycle_cut
    {G : FiniteMultigraph} (S : GraphCycle G) {mark : Set (Fin S.length)}
    (J : AnnularContactInterval mark) (u v : Fin S.length) (hne : u ≠ v)
    (hu : S.vertex u ∈ (J.path S).vertexSet) (hv : S.vertex v ∈ (J.path S).vertexSet)
    (horder : cycleForwardDistance S.length J.left u < cycleForwardDistance S.length J.left v) :
    ∃ M P : GraphPath G, 0 < M.length ∧ 0 < P.length ∧
      M.start = S.vertex u ∧ M.finish = S.vertex v ∧
      P.start = S.vertex v ∧ P.finish = S.vertex u ∧
      M.edgeSet ∪ P.edgeSet = S.edgeSet ∧ Disjoint M.edgeSet P.edgeSet ∧
      M.vertexSet ∪ P.vertexSet = S.vertexSet ∧
      M.vertexSet ⊆ (J.path S).vertexSet ∧ M.edgeSet ⊆ (J.path S).edgeSet := by
  have hv' : cycleForwardDistance S.length J.left v ≤
      cycleForwardDistance S.length J.left J.right := by
    rw [(J.path_spec S).2.2.2.2.1] at hv
    obtain ⟨k,hvk,hk⟩ := hv
    exact (S.vertex_injective hvk).symm ▸ hk
  let ex := graphCycle_forward_arc S u v hne
  let M := Classical.choose ex
  obtain ⟨_,hm,hMs,hMf,hMV,hME⟩ := Classical.choose_spec ex
  -- The existing two-arc partition has the same exact indexed supports;
  -- recover the desired containment for its forward arc by either index.
  -- Use direct independent forward arcs to preserve their exact support equations.
  obtain ⟨Q,_,hq,hQs,hQf,hQV,hQE⟩ := graphCycle_forward_arc S v u hne.symm
  have hvLt (x : Fin S.length) (hx : cycleForwardDistance S.length u x ≤ cycleForwardDistance S.length u v) :
      cycleForwardDistance S.length J.left x ≤ cycleForwardDistance S.length J.left J.right := by
    have h₁ := cap_distance_segment J.left u v x horder.le hx
    have h₂ := cap_distance_segment J.left u v v horder.le le_rfl
    omega
  have heLt (x : Fin S.length) (hx : cycleForwardDistance S.length u x < cycleForwardDistance S.length u v) :
      cycleForwardDistance S.length J.left x < cycleForwardDistance S.length J.left J.right := by
    have h₁ := cap_distance_segment J.left u v x horder.le hx.le
    have h₂ := cap_distance_segment J.left u v v horder.le le_rfl
    omega
  -- Exact support formula for the two forward directions gives their partition.
  have hpairE (j : Fin S.length) :
      (cycleForwardDistance S.length u j < cycleForwardDistance S.length u v) ↔
      ¬ (cycleForwardDistance S.length v j < cycleForwardDistance S.length v u) := by
    have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
    have := u.isLt
    have := v.isLt
    have := j.isLt
    simp only [cap_distance_cases]
    split_ifs <;> omega
  have hpairV (j : Fin S.length) :
      cycleForwardDistance S.length u j ≤ cycleForwardDistance S.length u v ∨
      cycleForwardDistance S.length v j ≤ cycleForwardDistance S.length v u := by
    by_cases h : cycleForwardDistance S.length u j < cycleForwardDistance S.length u v
    · exact Or.inl h.le
    · exact Or.inr (le_of_lt (by by_contra! h'; exact h ((hpairE j).mpr (not_lt_of_ge h'))))
  refine ⟨M,Q,hm,hq,hMs,hMf,hQs,hQf,?_,?_,?_,?_,?_⟩
  · rw [hME,hQE]
    ext e
    constructor
    · rintro (⟨i,rfl,_⟩ | ⟨i,rfl,_⟩) <;> exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      by_cases h : cycleForwardDistance S.length u i < cycleForwardDistance S.length u v
      · exact Or.inl ⟨i,rfl,h⟩
      · exact Or.inr ⟨i,rfl,by by_contra hn; exact h ((hpairE i).mpr hn)⟩
  · rw [hME,hQE]
    apply Set.disjoint_left.mpr
    rintro e ⟨i,rfl,hi⟩ ⟨j,hj,hj'⟩
    have he : i = j := S.edge_injective hj
    subst j
    exact (hpairE i).1 hi hj'
  · rw [hMV,hQV]
    ext v
    constructor
    · rintro (⟨i,rfl,_⟩ | ⟨i,rfl,_⟩) <;> exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact (hpairV i).imp (fun h => ⟨i,rfl,h⟩) (fun h => ⟨i,rfl,h⟩)
  · rw [hMV,(J.path_spec S).2.2.2.2.1]
    rintro _ ⟨i,rfl,hi⟩
    exact ⟨i,rfl,hvLt i hi⟩
  · rw [hME,(J.path_spec S).2.2.2.2.2]
    rintro _ ⟨i,rfl,hi⟩
    exact ⟨i,rfl,heLt i hi⟩

#print axioms AnnularContactInterval.exists_inner_cycle_cut
end Q23.Repair
