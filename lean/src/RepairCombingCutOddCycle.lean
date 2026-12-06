import RepairCombingCutWalkRepeated

open SimpleGraph
namespace Q23.Repair

theorem frontierWalkParity_three_le {V : Type*} {H : SimpleGraph V}
    (label : V → V → ZMod 2) (hs : ∀ x y, label x y = label y x)
    {x : V} (w : H.Walk x x) (hw : frontierWalkParity label w ≠ 0) :
    3 ≤ w.length := by
  cases w with
  | nil => exact (hw rfl).elim
  | @cons _ u _ e t =>
    cases t with
    | nil => exact (e.ne rfl).elim
    | @cons _ v _ f r =>
      cases r with
      | nil =>
        have hzero : label x u + label x u = 0 := by
          calc
            label x u + label x u = label x u + (-label x u) :=
              congrArg (label x u + ·) (ZMod.neg_eq_self_mod_two _).symm
            _ = 0 := add_neg_cancel _
        exact (hw (by simpa only [frontierWalkParity,add_zero,hs u x] using hzero)).elim
      | cons g t => simp [Walk.length_cons]

/-- Any parity-odd actual closed walk in a simple undirected graph admits
an odd simple cycle no longer than itself, in the same graph. -/
theorem frontierWalkParity_exists_short_cycle {V : Type*} {H : SimpleGraph V}
    (label : V → V → ZMod 2) (hs : ∀ x y, label x y = label y x)
    {x : V} (w : H.Walk x x) (hw : frontierWalkParity label w ≠ 0) :
    ∃ (y : V) (C : H.Walk y y),
      C.IsCycle ∧ C.length ≤ w.length ∧ frontierWalkParity label C ≠ 0 := by
  suffices h : ∀ n (x : V) (w : H.Walk x x), w.length = n →
      frontierWalkParity label w ≠ 0 →
        ∃ (y : V) (C : H.Walk y y), C.IsCycle ∧ C.length ≤ n ∧ frontierWalkParity label C ≠ 0 by
    exact h w.length x w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x w hn hw
    by_cases h : w.tail.IsPath
    · exact ⟨x,w,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨h,frontierWalkParity_three_le label hs w hw⟩,hn.le,hw⟩
    cases w with
    | nil => exact (hw rfl).elim
    | @cons _ u _ e t =>
      simp only [Walk.tail_cons] at h
      have ht : ¬t.IsPath := fun hh => h ((Walk.isPath_copy t (Walk.getVert_zero t).symm rfl).2 hh)
      obtain ⟨z,a,c,b,hc,he⟩ := frontierWalk_split_repeated t ht
      let q := Walk.cons e (a.append b)
      have hcl : 0 < c.length := by cases c <;> simp_all
      have hn' : a.length + (c.length + b.length) + 1 = n := by
        simpa only [Walk.length_cons,he,Walk.length_append] using hn
      have hq : q.length < n := by simp only [q,Walk.length_cons,Walk.length_append]; omega
      have hcs : c.length < n := by omega
      have hadd : frontierWalkParity label (Walk.cons e t) =
          frontierWalkParity label c + frontierWalkParity label q := by
        simp only [frontierWalkParity,he,frontierWalkParity_append,q]
        ring
      by_cases hcn : frontierWalkParity label c = 0
      · have hqn : frontierWalkParity label q ≠ 0 := by simpa only [hadd,hcn,zero_add] using hw
        obtain ⟨y,C,hC,hLen,hOdd⟩ := ih _ hq x q rfl hqn
        exact ⟨y,C,hC,hLen.trans hq.le,hOdd⟩
      · obtain ⟨y,C,hC,hLen,hOdd⟩ := ih _ hcs z c rfl hcn
        exact ⟨y,C,hC,hLen.trans hcs.le,hOdd⟩

theorem frontierWalkParity_short_simple {V : Type*} {H : SimpleGraph V}
    (label : V → V → ZMod 2) (hs : ∀ x y, label x y = label y x)
    (root : V) (D : ℕ) (P : ∀ v, H.Walk root v) (hP : ∀ v, (P v).length ≤ D)
    {x : V} (w : H.Walk x x) (hw : frontierWalkParity label w ≠ 0) :
    ∃ (y : V) (C : H.Walk y y), C.IsCycle ∧ C.length ≤ 2*D+1 ∧ frontierWalkParity label C ≠ 0 := by
  obtain ⟨q,hq,ho⟩ := frontierWalkParity_short_closed label hs root D P hP w hw
  obtain ⟨y,C,hC,hL,hOdd⟩ := frontierWalkParity_exists_short_cycle label hs q ho
  exact ⟨y,C,hC,hL.trans hq,hOdd⟩

end Q23.Repair
#print axioms Q23.Repair.frontierWalkParity_exists_short_cycle
#print axioms Q23.Repair.frontierWalkParity_short_simple
