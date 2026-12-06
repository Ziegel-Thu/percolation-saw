import RepairAnnularContactOrder

open Set
namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph}

private theorem cycle_dist_formula (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b = if a.val ≤ b.val then b.val-a.val else b.val+L-a.val := by
  unfold cycleForwardDistance
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i h
    rw [show b.val+L-a.val = b.val-a.val+L by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

private theorem distance_forward_members {L : ℕ} (a b j : Fin L) (hab : a < b) :
    cycleForwardDistance L a j ≤ cycleForwardDistance L a b ↔ a ≤ j ∧ j ≤ b := by
  simp only [cycle_dist_formula, Fin.le_def, Fin.lt_def] at *
  have hL := b.isLt
  have hjL := j.isLt
  simp only [if_pos (by omega : a.val ≤ b.val)]
  split_ifs <;> omega

private theorem distance_to_zero_members {L : ℕ} (a j z : Fin L)
    (hz : z.val = 0) (ha : z < a) :
    cycleForwardDistance L a j ≤ cycleForwardDistance L a z ↔ a ≤ j ∨ j = z := by
  simp only [cycle_dist_formula,Fin.le_def,Fin.lt_def] at *
  rw [show j = z ↔ j.val = 0 from ⟨fun h => by simpa [h] using hz,
    fun h => Fin.ext (h.trans hz.symm)⟩]
  split_ifs <;> omega

/-- If the label paired with the anchor lies outside the closed interval
between the other two labels, the original circle supplies two disjoint
physical arcs realizing these pairs. -/
theorem nonalternating_anchored_cycle_arcs (C : GraphCycle G) (z a b c : Fin C.length)
    (hz : z.val = 0) (ha : z < a) (hab : a ≠ b) (hac : a ≠ c) (hbc : b < c)
    (hzb : z < b) (hn : ¬ contactBetween b a c) :
    ∃ P Q : GraphPath G, P.start = C.vertex z ∧ P.finish = C.vertex a ∧
      Q.start = C.vertex b ∧ Q.finish = C.vertex c ∧
      P.vertexSet ⊆ C.vertexSet ∧ P.edgeSet ⊆ C.edgeSet ∧
      Q.vertexSet ⊆ C.vertexSet ∧ Q.edgeSet ⊆ C.edgeSet ∧ Disjoint P.vertexSet Q.vertexSet := by
  obtain ⟨Q,_,_,hQs,hQt,hQv,hQe⟩ := graphCycle_forward_arc C b c hbc.ne
  have hQVs : Q.vertexSet ⊆ C.vertexSet := by
    rw [hQv]
    rintro _ ⟨j,rfl,_⟩
    exact ⟨j,rfl⟩
  have hQEs : Q.edgeSet ⊆ C.edgeSet := by
    rw [hQe]
    rintro _ ⟨j,rfl,_⟩
    exact ⟨j,rfl⟩
  have finish (P : GraphPath G) (hs : P.start = C.vertex z) (ht : P.finish = C.vertex a)
      (hV : P.vertexSet ⊆ C.vertexSet) (hE : P.edgeSet ⊆ C.edgeSet)
      (ho : ∀ j : Fin C.length, C.vertex j ∈ P.vertexSet → ¬ (b ≤ j ∧ j ≤ c)) :
      ∃ P Q : GraphPath G, P.start = C.vertex z ∧ P.finish = C.vertex a ∧
      Q.start = C.vertex b ∧ Q.finish = C.vertex c ∧
      P.vertexSet ⊆ C.vertexSet ∧ P.edgeSet ⊆ C.edgeSet ∧
      Q.vertexSet ⊆ C.vertexSet ∧ Q.edgeSet ⊆ C.edgeSet ∧ Disjoint P.vertexSet Q.vertexSet := by
    refine ⟨P,Q,hs,ht,hQs,hQt,hV,hE,hQVs,hQEs,?_⟩
    apply Set.disjoint_left.mpr
    intro v hv hv'
    rw [hQv] at hv'
    obtain ⟨j,rfl,hj⟩ := hv'
    exact ho j hv ((distance_forward_members b c j hbc).mp hj)
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨P,_,_,hPs,hPt,hPv,hPe⟩ := graphCycle_forward_arc C z a ha.ne
    refine finish P hPs hPt ?_ ?_ ?_
    · rw [hPv]
      rintro _ ⟨j,rfl,_⟩
      exact ⟨j,rfl⟩
    · rw [hPe]
      rintro _ ⟨j,rfl,_⟩
      exact ⟨j,rfl⟩
    · intro j hj hh
      rw [hPv] at hj
      obtain ⟨k,hjk,hk⟩ := hj
      have he := C.vertex_injective hjk
      subst k
      exact (not_lt_of_ge (hh.1.trans ((distance_forward_members z a j ha).mp hk).2)) h
  · have h' : c < a := lt_of_le_of_ne (le_of_not_gt fun hh => hn (Or.inl ⟨h,hh⟩)) hac.symm
    obtain ⟨P',_,_,hPs,hPt,hPv,hPe⟩ := graphCycle_forward_arc C a z ha.ne.symm
    obtain ⟨P,_,hs,ht,hV,hE⟩ := graphPath_reverse_exists P'
    refine finish P (hs.trans hPt) (ht.trans hPs) ?_ ?_ ?_
    · rw [hV,hPv]
      rintro _ ⟨j,rfl,_⟩
      exact ⟨j,rfl⟩
    · rw [hE,hPe]
      rintro _ ⟨j,rfl,_⟩
      exact ⟨j,rfl⟩
    · intro j hj hh
      rw [hV,hPv] at hj
      obtain ⟨k,hjk,hk⟩ := hj
      have he := C.vertex_injective hjk
      subst k
      rcases (distance_to_zero_members a j z hz ha).mp hk with hh' | rfl
      · exact (not_lt_of_ge (hh'.trans hh.2)) h'
      · exact (not_lt_of_ge hh.1) hzb

#print axioms nonalternating_anchored_cycle_arcs
end Q23.Repair.AnnularSlit
