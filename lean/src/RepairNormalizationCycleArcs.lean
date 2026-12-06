import RepairCycleCutArc

open Set
namespace Q23.Repair

private theorem forward_distance_by_order (n : ℕ) (a b : Fin n) :
    cycleForwardDistance n a b =
      if a.val ≤ b.val then b.val-a.val else b.val+n-a.val := by
  unfold cycleForwardDistance
  split_ifs with h
  · have heq : b.val+n-a.val = n+(b.val-a.val) := by omega
    rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  · rw [Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)]

private theorem forward_distance_complement (n : ℕ) (a b j : Fin n) (hab : a ≠ b) :
    cycleForwardDistance n a j ≤ cycleForwardDistance n a b ∨
    cycleForwardDistance n b j ≤ cycleForwardDistance n b a := by
  have ha := a.isLt
  have hb := b.isLt
  have hj := j.isLt
  have hnab : a.val ≠ b.val := fun h => hab (Fin.ext h)
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  by_cases hab : a.val ≤ b.val <;> by_cases hba : b.val ≤ a.val <;>
    by_cases haj : a.val ≤ j.val <;> by_cases hbj : b.val ≤ j.val <;>
    simp only [forward_distance_by_order,hab,hba,haj,hbj,if_true,if_false] at h₁ h₂ <;> omega

private theorem forward_distance_overlap (n : ℕ) (a b j : Fin n)
    (hab : a ≠ b)
    (ha : cycleForwardDistance n a j ≤ cycleForwardDistance n a b)
    (hb : cycleForwardDistance n b j ≤ cycleForwardDistance n b a) : j = a ∨ j = b := by
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  suffices j.val = a.val ∨ j.val = b.val from this.imp Fin.ext Fin.ext
  simp only [forward_distance_by_order] at ha hb
  split_ifs at ha hb <;> omega

/-- The two genuine oriented simple paths cover the spanning cycle's
vertices and share only their distinct endpoints. Both are subsets of the
original edge set, so replacing one by a new edge cannot reuse it. -/
theorem graphCycle_two_complementary_paths {G : FiniteMultigraph} (S : GraphCycle G)
    (u v : G.Vertex) (hu : u ∈ S.vertexSet) (hv : v ∈ S.vertexSet) (hne : u ≠ v) :
    ∃ P Q : GraphPath G, P.start = u ∧ P.finish = v ∧ Q.start = v ∧ Q.finish = u ∧
      0 < P.length ∧ 0 < Q.length ∧ P.edgeSet ⊆ S.edgeSet ∧ Q.edgeSet ⊆ S.edgeSet ∧
      P.vertexSet ∪ Q.vertexSet = S.vertexSet ∧ P.vertexSet ∩ Q.vertexSet ⊆ {u,v} := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  have hab : a ≠ b := fun h => hne (congrArg S.vertex h)
  obtain ⟨P,_,hP,hsP,hfP,hPv,hPe⟩ := graphCycle_forward_arc S a b hab
  obtain ⟨Q,_,hQ,hsQ,hfQ,hQv,hQe⟩ := graphCycle_forward_arc S b a hab.symm
  refine ⟨P,Q,hsP,hfP,hsQ,hfQ,hP,hQ,?_,?_,?_,?_⟩
  · rw [hPe]
    rintro x ⟨i,rfl,_⟩
    exact ⟨i,rfl⟩
  · rw [hQe]
    rintro x ⟨i,rfl,_⟩
    exact ⟨i,rfl⟩
  · rw [hPv,hQv]
    ext x
    constructor
    · rintro (⟨j,rfl,_⟩|⟨j,rfl,_⟩) <;> exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact (forward_distance_complement S.length a b j hab).imp
        (fun h => ⟨j,rfl,h⟩) (fun h => ⟨j,rfl,h⟩)
  · rw [hPv,hQv]
    rintro x ⟨⟨j,rfl,hj⟩,⟨k,hjk,hk⟩⟩
    have h : j = k := S.vertex_injective hjk
    rw [← h] at hk
    rcases forward_distance_overlap S.length a b j hab hj hk with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

#print axioms graphCycle_two_complementary_paths
end Q23.Repair
