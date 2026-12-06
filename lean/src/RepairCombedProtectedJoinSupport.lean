import RepairCombedProtectedJoinSpec
import RepairUniformSupplyRingRoute

open Set
namespace Q23.Repair

private theorem protected_cycle_next_ne {G : FiniteMultigraph} (s : GraphCycle G)
    (i : Fin s.length) :
    cycleNext s.length (by have := s.length_ge_two; omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  change (i.val+1)%s.length = i.val at hv
  have hi := i.isLt
  have len := s.length_ge_two
  by_cases hh : i.val+1 < s.length
  · rw [Nat.mod_eq_of_lt hh] at hv
    omega
  · have he : i.val+1 = s.length := by omega
    rw [he,Nat.mod_self] at hv
    omega

/-- Any source cycle visiting a protected degree-two vertex uses BOTH
abstract half-edges, including its original paid physical label. -/
theorem ProtectedCycleEncoding.paid_in_terminal_cycle
    {G : FiniteMultigraph} {v u : Vertex} (D : ProtectedCycleEncoding G v u)
    (s : GraphCycle G) (hs : TerminalCycle G D.terminals s)
    (x : G.Vertex) (hx : x ∉ D.physical) : D.paid x hx ∈ s.edgeSet := by
  obtain ⟨i,ri⟩ := hs hx
  have hlen : 0 < s.length := by have := s.length_ge_two; omega
  let j := cyclePrevious s.length hlen i
  have nji : cycleNext s.length hlen j = i := supply_cycle_next_previous s.length hlen i
  have ijn : i ≠ j := by
    intro h
    exact protected_cycle_next_ne s i (h.symm ▸ nji)
  have ine : s.edge i ≠ s.edge j := fun h => ijn (s.edge_injective h)
  have ein : G.IncidentAt (s.edge i) x := by
    rw [← ri]
    exact (s.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have ejn : G.IncidentAt (s.edge j) x := by
    have h := s.incidence j
    rw [nji] at h
    exact h.elim (fun h => Or.inr (h.2.trans ri)) (fun h => Or.inl (h.1.trans ri))
  rcases D.degree_two x hx _ ein with he|he
  · rcases D.degree_two x hx _ ejn with hf|hf
    · exact (ine (he.trans hf.symm)).elim
    · exact ⟨j,hf⟩
  · exact ⟨i,he⟩

/-- Recover the whole finite repair locality and defect monotonicity from
the original protected labels, not from a metric approximation. -/
theorem actual_combed_protected_join_support
    {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}
    {C : CombedBandChoice ω A n v P e}
    (K : CombedProtectedGraph C) : CombedProtectedJoinSupport K := by
  classical
  intro s hs W
  have kept (f : Edge) (hp : f ∈ walkEdges P.2)
      (hout : f ∉ innerEdges (protectedBox A n e)) : f ∈ walkEdges W.walk.2 := by
    obtain ⟨i,_,hfi⟩ := Finset.mem_image.mp hp
    have fEq : protectedWalkBond P i = f := hfi
    let t : ExteriorWalkStep A n P e := ⟨i,fun h => hout (fEq ▸ h)⟩
    have hpaid := K.encoding.paid_in_terminal_cycle s hs (K.mid t) (K.mid_terminal t)
    change f ∈ (↑(walkEdges W.walk.2) : Set Edge)
    rw [W.edges]
    exact ⟨_, hpaid, (K.mid_label t).trans (congrArg some fEq)⟩
  have source (f : Edge) (hf : f ∈ walkEdges W.walk.2) :
      f ∈ walkEdges P.2 ∨ (f ∈ innerEdges (protectedBox A n e) ∧ ω f = true) := by
    change f ∈ (↑(walkEdges W.walk.2) : Set Edge) at hf
    rw [W.edges] at hf
    obtain ⟨g, _,hg⟩ := hf
    exact K.paid_source g f hg
  constructor
  · intro f hf
    rcases Finset.mem_union.mp hf with he | he
    · obtain ⟨hp,hq⟩ := Finset.mem_sdiff.mp he
      by_contra hn
      exact hq (kept f hp hn)
    · obtain ⟨hq,hp⟩ := Finset.mem_sdiff.mp he
      exact ((source f hq).resolve_left hp).1
  · intro f hf
    obtain ⟨hw,hc⟩ := Finset.mem_filter.mp hf
    have hp : f ∈ walkEdges P.2 := (source f hw).resolve_right
      (fun h => by rw [h.2] at hc; cases hc)
    exact Finset.mem_filter.mpr ⟨hp,hc⟩

end Q23.Repair
#print axioms Q23.Repair.actual_combed_protected_join_support
