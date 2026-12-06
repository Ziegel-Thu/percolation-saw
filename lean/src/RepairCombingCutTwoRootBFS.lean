import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Q23.Repair

open SimpleGraph

/-- Distance to the two actual caps; both are allowed as roots. -/
noncomputable def twoRootDistance {V : Type*} (H : SimpleGraph V) (a b v : V) : ℕ :=
  min (H.dist v a) (H.dist v b)

theorem twoRootDistance_zero_iff {V : Type*} {H : SimpleGraph V}
    (hc : H.Connected) (a b v : V) :
    twoRootDistance H a b v = 0 ↔ v = a ∨ v = b := by
  unfold twoRootDistance
  rw [min_eq_iff]
  constructor
  · rintro (⟨h,_⟩ | ⟨h,_⟩)
    · exact Or.inl ((hc.dist_eq_zero_iff).mp h)
    · exact Or.inr ((hc.dist_eq_zero_iff).mp h)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨dist_self, by rw [dist_self]; exact Nat.zero_le _⟩
    · exact Or.inr ⟨dist_self, by rw [dist_self]; exact Nat.zero_le _⟩

theorem adj_twoRootDistance {V : Type*} {H : SimpleGraph V}
    (a b : V) {v w : V} (h : H.Adj v w) :
    twoRootDistance H a b v ≤ twoRootDistance H a b w + 1 := by
  have ha := h.diff_dist_adj (u := a)
  have hb := h.diff_dist_adj (u := b)
  have ha' : H.dist v a ≤ H.dist w a + 1 := by rw [SimpleGraph.dist_comm (u := v) (v := a),SimpleGraph.dist_comm (u := w) (v := a)]; omega
  have hb' : H.dist v b ≤ H.dist w b + 1 := by rw [SimpleGraph.dist_comm (u := v) (v := b),SimpleGraph.dist_comm (u := w) (v := b)]; omega
  change min (H.dist v a) (H.dist v b) ≤ min (H.dist w a) (H.dist w b) + 1
  by_cases h' : H.dist w a ≤ H.dist w b
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans ha'
  · rw [min_eq_right (le_of_not_ge h')]
    exact (min_le_right _ _).trans hb'

theorem twoRootDistance_parent {V : Type*} {H : SimpleGraph V}
    (hc : H.Connected) (a b v : V) (hv : twoRootDistance H a b v ≠ 0) :
    ∃ w, H.Adj v w ∧ twoRootDistance H a b w + 1 = twoRootDistance H a b v := by
  have elim_walk {z : V} (p : H.Walk v z) (hp : p.length = twoRootDistance H a b v)
      (hz : z = a ∨ z = b) :
      ∃ w, H.Adj v w ∧ twoRootDistance H a b w + 1 = twoRootDistance H a b v := by
    cases p with
    | nil => exact (hv hp.symm).elim
    | @cons _ w _ e p =>
      have ht : twoRootDistance H a b w ≤ p.length := by
        rcases hz with rfl | rfl
        · exact (min_le_left _ _).trans (dist_le p)
        · exact (min_le_right _ _).trans (dist_le p)
      have hl := adj_twoRootDistance a b e
      simp only [Walk.length_cons] at hp
      exact ⟨w,e,by omega⟩
  by_cases h : H.dist v a ≤ H.dist v b
  · obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v a
    exact elim_walk p (hp.trans (min_eq_left h).symm) (Or.inl rfl)
  · obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v b
    exact elim_walk p (hp.trans (min_eq_right (le_of_not_ge h)).symm) (Or.inr rfl)

/-- Select one common parent function, not a separate potentially
inconsistent shortest path for every vertex. -/
noncomputable def twoRootParent {V : Type*} {H : SimpleGraph V}
    (hc : H.Connected) (a b v : V) : V := by
  classical
  exact if h : twoRootDistance H a b v = 0 then v else
    Classical.choose (twoRootDistance_parent hc a b v h)

theorem twoRootParent_spec {V : Type*} {H : SimpleGraph V}
    (hc : H.Connected) (a b v : V) :
    (twoRootDistance H a b v = 0 ∧ twoRootParent hc a b v = v) ∨
    (H.Adj v (twoRootParent hc a b v) ∧
     twoRootDistance H a b (twoRootParent hc a b v) + 1 = twoRootDistance H a b v) := by
  unfold twoRootParent
  split
  · exact Or.inl ⟨‹_›,rfl⟩
  · exact Or.inr (Classical.choose_spec (twoRootDistance_parent hc a b v ‹_›))

end Q23.Repair
#print axioms Q23.Repair.twoRootParent_spec
