import RepairCycleCut
import RepairPathOps

namespace Q23.Repair

def cyclePrevious (L : ℕ) (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩

def cycleForwardVertices {G : FiniteMultigraph} (S : GraphCycle G)
    (a b : Fin S.length) : Set G.Vertex :=
  {v | ∃ j : Fin S.length, v = S.vertex j ∧
    cycleForwardDistance S.length a j ≤ cycleForwardDistance S.length a b}

def cycleForwardEdges {G : FiniteMultigraph} (S : GraphCycle G)
    (a b : Fin S.length) : Set G.Edge :=
  {e | ∃ j : Fin S.length, e = S.edge j ∧
    cycleForwardDistance S.length a j < cycleForwardDistance S.length a b}

private theorem cycleForwardDistance_cases (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b =
      if a.val ≤ b.val then b.val - a.val else b.val + L - a.val := by
  unfold cycleForwardDistance
  split_ifs with h
  · have heq : b.val + L - a.val = L + (b.val - a.val) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  · rw [Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)]

/-- No other sorted marker lies on a full forward arc precisely when the
second endpoint is the cyclic successor marker. -/
theorem sixCut_no_internal_marker_next {G : FiniteMultigraph}
    (S : GraphCycle G) (O : SixCutOrder S) (a b : Fin 6) (hab : a ≠ b)
    (hmarkers : ∀ i : Fin 6,
      S.vertex (O.position i) ∈ cycleForwardVertices S (O.position a) (O.position b) →
        i = a ∨ i = b) : b = sixCutNext a := by
  have habVal : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hdist : cycleForwardDistance S.length (O.position a) (O.position (sixCutNext a)) ≤
      cycleForwardDistance S.length (O.position a) (O.position b) := by
    by_cases hlast : a.val = 5
    · have hnext0 : sixCutNext a = 0 := by
        apply Fin.ext
        simp [sixCutNext, cycleNext, hlast]
      have hba : b < a := by change b.val < a.val; have := b.isLt; omega
      have h0a : (0 : Fin 6) < a := by change 0 < a.val; omega
      have hpba := O.increasing hba
      have hp0a := O.increasing h0a
      have hp0b := O.increasing.monotone (show (0 : Fin 6) ≤ b from Nat.zero_le b.val)
      rw [hnext0, cycleForwardDistance_cases, cycleForwardDistance_cases]
      split_ifs <;> omega
    · have hnextVal : (sixCutNext a).val = a.val + 1 := by
        simp only [sixCutNext, cycleNext, Fin.val_mk]
        apply Nat.mod_eq_of_lt
        have := a.isLt
        omega
      have han : a < sixCutNext a := by change a.val < (sixCutNext a).val; omega
      have hpan := O.increasing han
      by_cases habOrder : a < b
      · have hnb : sixCutNext a ≤ b := by change (sixCutNext a).val ≤ b.val; change a.val < b.val at habOrder; omega
        have hpnb := O.increasing.monotone hnb
        have hpab := O.increasing habOrder
        rw [cycleForwardDistance_cases, cycleForwardDistance_cases]
        split_ifs <;> omega
      · have hba : b < a := by change b.val < a.val; change ¬ a.val < b.val at habOrder; omega
        have hpba := O.increasing hba
        have hnL := (O.position (sixCutNext a)).isLt
        rw [cycleForwardDistance_cases, cycleForwardDistance_cases]
        split_ifs <;> omega
  have hnext := hmarkers (sixCutNext a) ⟨O.position (sixCutNext a), rfl, hdist⟩
  rcases hnext with h | h
  · have hh := congrArg Fin.val h
    simp only [sixCutNext, cycleNext] at hh
    omega
  · exact h.symm

/-- The only two PHYSICAL cycle edges incident at a selected cycle vertex.
Their IDs remain distinct for the two-parallel-edge cycle. -/
theorem graphCycle_incident_edge_is_prev_or_next {G : FiniteMultigraph}
    (S : GraphCycle G) (i : Fin S.length) (e : G.Edge)
    (he : e ∈ S.edgeSet) (hi : G.IncidentAt e (S.vertex i)) :
    e = S.edge i ∨ e = S.edge
      (cyclePrevious S.length (by have := S.length_ge_two; omega) i) := by
  obtain ⟨j, rfl⟩ := he
  have hInc : S.vertex j = S.vertex i ∨
      S.vertex (cycleNext S.length (by have := S.length_ge_two; omega) j) = S.vertex i := by
    rcases S.incidence j with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rcases hi with hi | hi
      · exact Or.inl (hs.symm.trans hi)
      · exact Or.inr (ht.symm.trans hi)
    · rcases hi with hi | hi
      · exact Or.inr (hs.symm.trans hi)
      · exact Or.inl (ht.symm.trans hi)
  rcases hInc with h | h
  · exact Or.inl (congrArg S.edge (S.vertex_injective h))
  · right
    apply congrArg S.edge
    apply Fin.ext
    have hh := congrArg Fin.val (S.vertex_injective h)
    simp only [cycleNext, Fin.val_mk] at hh
    simp only [cyclePrevious, Fin.val_mk]
    by_cases hsmall : j.val + 1 < S.length
    · rw [Nat.mod_eq_of_lt hsmall] at hh
      have heq : i.val + S.length - 1 = S.length + j.val := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
    · have hjlast : j.val + 1 = S.length := by have := j.isLt; omega
      rw [hjlast, Nat.mod_self] at hh
      have heq : i.val + S.length - 1 = j.val := by omega
      rw [heq, Nat.mod_eq_of_lt j.isLt]

private theorem path_edge_injective_subcycle {G : FiniteMultigraph} (p : GraphPath G) :
    Function.Injective p.edge := by
  intro a b hab
  have ha := p.incidence a
  have hb := p.incidence b
  rw [← hab] at hb
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · apply Fin.ext
    have h := p.vertex_injective (ha1.symm.trans hb1)
    simpa using congrArg Fin.val h
  · have h1 := congrArg Fin.val (p.vertex_injective (ha1.symm.trans hb1))
    have h2 := congrArg Fin.val (p.vertex_injective (ha2.symm.trans hb2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · have h1 := congrArg Fin.val (p.vertex_injective (ha1.symm.trans hb1))
    have h2 := congrArg Fin.val (p.vertex_injective (ha2.symm.trans hb2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · apply Fin.ext
    have h := p.vertex_injective (ha1.symm.trans hb1)
    simpa using congrArg Fin.val h

private theorem incident_pair_subcycle {G : FiniteMultigraph} {e : G.Edge}
    {u v x y : G.Vertex} (h : G.Incident e u v) (h' : G.Incident e x y) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
  · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩

private theorem incident_other_subcycle {G : FiniteMultigraph} {e : G.Edge}
    {u v x y : G.Vertex} (h : G.Incident e u v) (h' : G.Incident e x y)
    (hu : u = x) : v = y := by
  rcases incident_pair_subcycle h h' with ⟨_, hv⟩ | ⟨huy, hvx⟩
  · exact hv
  · exact hvx.trans (hu.symm.trans huy)

private theorem incident_at_left_subcycle {G : FiniteMultigraph} {e : G.Edge}
    {u v : G.Vertex} (h : G.Incident e u v) : G.IncidentAt e u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

private theorem incident_at_right_subcycle {G : FiniteMultigraph} {e : G.Edge}
    {u v : G.Vertex} (h : G.Incident e u v) : G.IncidentAt e v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr h2
  · exact Or.inl h1

/-- Two simple subpaths of the same cycle with the same initial physical edge
and endpoints have the same vertex and edge supports. -/
private theorem subcycle_paths_unique_support {G : FiniteMultigraph} (S : GraphCycle G)
    (hdegree : ∀ (i : Fin S.length) (e : G.Edge), e ∈ S.edgeSet →
      G.IncidentAt e (S.vertex i) →
      e = S.edge i ∨ e = S.edge
        (cyclePrevious S.length (by have := S.length_ge_two; omega) i))
    (p q : GraphPath G) (hp : 0 < p.length) (hq : 0 < q.length)
    (hpe : p.edgeSet ⊆ S.edgeSet) (hqe : q.edgeSet ⊆ S.edgeSet)
    (hstart : p.start = q.start) (hfinish : p.finish = q.finish)
    (hfirst : p.edge ⟨0, hp⟩ = q.edge ⟨0, hq⟩) :
    p.vertexSet = q.vertexSet ∧ p.edgeSet = q.edgeSet := by
  have same : ∀ n : ℕ, ∀ (hnp : n ≤ p.length) (hnq : n ≤ q.length),
      p.vertex ⟨n, by omega⟩ = q.vertex ⟨n, by omega⟩ ∧
      ∀ (hep : n < p.length) (heq : n < q.length),
        p.edge ⟨n, hep⟩ = q.edge ⟨n, heq⟩ := by
    intro n
    induction n with
    | zero =>
      intro hnp hnq
      constructor
      · exact hstart
      · intro hep heq
        exact hfirst
    | succ n ih =>
      intro hnp hnq
      have prev := ih (by omega) (by omega)
      have heprev := prev.2 (by omega) (by omega)
      have hqinc := q.incidence ⟨n, by omega⟩
      rw [← heprev] at hqinc
      have hv := incident_other_subcycle (p.incidence ⟨n, by omega⟩) hqinc prev.1
      constructor
      · exact hv
      · intro hep heq
        have hpne : p.edge ⟨n + 1, hep⟩ ≠ p.edge ⟨n, by omega⟩ := by
          intro h
          have he := congrArg Fin.val (path_edge_injective_subcycle p h)
          change n + 1 = n at he
          omega
        have hqne : q.edge ⟨n + 1, heq⟩ ≠ q.edge ⟨n, by omega⟩ := by
          intro h
          have he := congrArg Fin.val (path_edge_injective_subcycle q h)
          change n + 1 = n at he
          omega
        obtain ⟨j, hj⟩ := hpe (show p.edge ⟨n, by omega⟩ ∈ p.edgeSet from ⟨_, rfl⟩)
        have hs := S.incidence j
        rw [hj] at hs
        have hm := incident_pair_subcycle (p.incidence ⟨n, by omega⟩) hs
        have hvertex : ∃ i : Fin S.length, p.vertex ⟨n + 1, by omega⟩ = S.vertex i := by
          rcases hm with ⟨_, hm⟩ | ⟨_, hm⟩
          · exact ⟨cycleNext S.length (by have := S.length_ge_two; omega) j, hm⟩
          · exact ⟨j, hm⟩
        obtain ⟨i, hi⟩ := hvertex
        have hprevAt := incident_at_right_subcycle (p.incidence ⟨n, by omega⟩)
        have hpAt := incident_at_left_subcycle (p.incidence ⟨n + 1, hep⟩)
        have hqAt := incident_at_left_subcycle (q.incidence ⟨n + 1, heq⟩)
        change G.IncidentAt _ (p.vertex ⟨n + 1, by omega⟩) at hprevAt hpAt
        change G.IncidentAt _ (q.vertex ⟨n + 1, by omega⟩) at hqAt
        change p.vertex ⟨n + 1, by omega⟩ = q.vertex ⟨n + 1, by omega⟩ at hv
        rw [hi] at hprevAt hpAt
        rw [← hv, hi] at hqAt
        have hd0 := hdegree i (p.edge ⟨n, by omega⟩)
          (hpe ⟨_, rfl⟩) hprevAt
        have hd1 := hdegree i (p.edge ⟨n + 1, hep⟩)
          (hpe ⟨_, rfl⟩) hpAt
        have hd2 := hdegree i (q.edge ⟨n + 1, heq⟩)
          (hqe ⟨_, rfl⟩) hqAt
        rcases hd0 with hd0 | hd0 <;> rcases hd1 with hd1 | hd1 <;>
          rcases hd2 with hd2 | hd2
        · exact False.elim (hpne (hd1.trans hd0.symm))
        · exact False.elim (hpne (hd1.trans hd0.symm))
        · exact False.elim (hqne (hd2.trans (hd0.symm.trans heprev)))
        · exact hd1.trans hd2.symm
        · exact hd1.trans hd2.symm
        · exact False.elim (hqne (hd2.trans (hd0.symm.trans heprev)))
        · exact False.elim (hpne (hd1.trans hd0.symm))
        · exact False.elim (hpne (hd1.trans hd0.symm))
  have hlen : p.length = q.length := by
    by_cases h : p.length ≤ q.length
    · have hv := (same p.length le_rfl h).1
      have he : q.vertex ⟨p.length, by omega⟩ = q.vertex (Fin.last q.length) := by
        exact hv.symm.trans hfinish
      have he' := congrArg Fin.val (q.vertex_injective he)
      simpa using he'
    · have h' : q.length ≤ p.length := by omega
      have hv := (same q.length h' le_rfl).1
      have he : p.vertex ⟨q.length, by omega⟩ = p.vertex (Fin.last p.length) := by
        exact hv.trans hfinish.symm
      have he' := congrArg Fin.val (p.vertex_injective he)
      simpa using he'.symm
  constructor
  · ext v
    constructor
    · rintro ⟨i, rfl⟩
      have hv := (same i.val (by have := i.isLt; omega) (by have := i.isLt; omega)).1
      exact ⟨⟨i.val, by have := i.isLt; omega⟩, hv.symm⟩
    · rintro ⟨i, rfl⟩
      have hv := (same i.val (by have := i.isLt; omega) (by have := i.isLt; omega)).1
      exact ⟨⟨i.val, by have := i.isLt; omega⟩, hv⟩
  · ext e
    constructor
    · rintro ⟨i, rfl⟩
      have he := (same i.val (by have := i.isLt; omega) (by have := i.isLt; omega)).2
        (by have := i.isLt; omega) (by have := i.isLt; omega)
      exact ⟨⟨i.val, by have := i.isLt; omega⟩, he.symm⟩
    · rintro ⟨i, rfl⟩
      have he := (same i.val (by have := i.isLt; omega) (by have := i.isLt; omega)).2
        (by have := i.isLt; omega) (by have := i.isLt; omega)
      exact ⟨⟨i.val, by have := i.isLt; omega⟩, he⟩

/-- Once true local degree-two incidence is supplied, propagate one direction
along the simple path and recover the ENTIRE forward/reverse interval support.
The wrapper below supplies the degree-two theorem for the actual original S. -/
theorem graphPath_subcycle_arc_of_incidence {G : FiniteMultigraph}
    (S : GraphCycle G)
    (hdegree : ∀ (i : Fin S.length) (e : G.Edge), e ∈ S.edgeSet →
      G.IncidentAt e (S.vertex i) →
      e = S.edge i ∨ e = S.edge
        (cyclePrevious S.length (by have := S.length_ge_two; omega) i))
    (p : GraphPath G) (a b : Fin S.length) (hab : a ≠ b)
    (hpositive : 0 < p.length) (hedges : p.edgeSet ⊆ S.edgeSet)
    (hstart : p.start = S.vertex a) (hfinish : p.finish = S.vertex b) :
    (p.vertexSet = cycleForwardVertices S a b ∧ p.edgeSet = cycleForwardEdges S a b) ∨
    (p.vertexSet = cycleForwardVertices S b a ∧ p.edgeSet = cycleForwardEdges S b a) := by
  have hpAt := incident_at_left_subcycle (p.incidence ⟨0, hpositive⟩)
  change G.IncidentAt _ p.start at hpAt
  rw [hstart] at hpAt
  have hchoice := hdegree a (p.edge ⟨0, hpositive⟩) (hedges ⟨_, rfl⟩) hpAt
  rcases hchoice with hpforward | hpbackward
  · obtain ⟨I⟩ := cycleArcIndex_exists S.length a b hab
    let q : GraphPath G := {
      length := cycleForwardDistance S.length a b
      vertex := fun i => S.vertex (I.index i)
      edge := fun i => S.edge (I.index i.castSucc)
      vertex_injective := S.vertex_injective.comp I.injective
      incidence := by
        intro i
        rw [I.step]
        exact S.incidence (I.index i.castSucc) }
    have hqpos : 0 < q.length := I.distance_pos
    have hqstart : q.start = S.vertex a := by
      change S.vertex (I.index 0) = S.vertex a
      rw [I.first]
    have hqfinish : q.finish = S.vertex b := by
      change S.vertex (I.index (Fin.last _)) = S.vertex b
      rw [I.last]
    have hqfirst : q.edge ⟨0, hqpos⟩ = S.edge a := by
      change S.edge (I.index 0) = S.edge a
      rw [I.first]
    have hqsub : q.edgeSet ⊆ S.edgeSet := by
      rintro e ⟨i, rfl⟩
      exact ⟨I.index i.castSucc, rfl⟩
    have hvq : q.vertexSet = cycleForwardVertices S a b := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨I.index i, rfl, (I.vertex_range _).1 ⟨i, rfl⟩⟩
      · rintro ⟨j, rfl, hj⟩
        obtain ⟨i, hi⟩ := (I.vertex_range j).2 hj
        exact ⟨i, congrArg S.vertex hi⟩
    have heq : q.edgeSet = cycleForwardEdges S a b := by
      ext e
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨I.index i.castSucc, rfl, (I.edge_range _).1 ⟨i, rfl⟩⟩
      · rintro ⟨j, rfl, hj⟩
        obtain ⟨i, hi⟩ := (I.edge_range j).2 hj
        exact ⟨i, congrArg S.edge hi⟩
    have hunique := subcycle_paths_unique_support S hdegree p q hpositive hqpos
      hedges hqsub (hstart.trans hqstart.symm) (hfinish.trans hqfinish.symm)
      (hpforward.trans hqfirst.symm)
    exact Or.inl ⟨hunique.1.trans hvq, hunique.2.trans heq⟩
  · obtain ⟨r, hlen, hrpos, hrstart, hrfinish, hrv, hre⟩ :=
      graphCycle_forward_arc S b a hab.symm
    obtain ⟨q, hqlen, hqstart, hqfinish, hqv, hqe⟩ := graphPath_reverse_exists r
    have hqpos : 0 < q.length := by rw [hqlen]; exact hrpos
    have hqsub : q.edgeSet ⊆ S.edgeSet := by
      intro e he
      rw [hqe, hre] at he
      obtain ⟨j, hj, _⟩ := he
      exact ⟨j, hj.symm⟩
    have hqAt := incident_at_left_subcycle (q.incidence ⟨0, hqpos⟩)
    change G.IncidentAt _ q.start at hqAt
    rw [hqstart, hrfinish] at hqAt
    have hqchoice := hdegree a (q.edge ⟨0, hqpos⟩) (hqsub ⟨_, rfl⟩) hqAt
    have hqnot : q.edge ⟨0, hqpos⟩ ≠ S.edge a := by
      intro h
      have hm : q.edge ⟨0, hqpos⟩ ∈ q.edgeSet := ⟨_, rfl⟩
      rw [hqe, hre] at hm
      obtain ⟨j, hj, hjlt⟩ := hm
      have hja : j = a := S.edge_injective (hj.symm.trans h)
      subst j
      exact (Nat.lt_irrefl _) hjlt
    have hqbackward : q.edge ⟨0, hqpos⟩ = S.edge
        (cyclePrevious S.length (by have := S.length_ge_two; omega) a) := by
      rcases hqchoice with h | h
      · exact False.elim (hqnot h)
      · exact h
    have hunique := subcycle_paths_unique_support S hdegree p q hpositive hqpos
      hedges hqsub (hstart.trans (hqstart.trans hrfinish).symm)
      (hfinish.trans (hqfinish.trans hrstart).symm) (hpbackward.trans hqbackward.symm)
    exact Or.inr ⟨hunique.1.trans (hqv.trans hrv), hunique.2.trans (hqe.trans hre)⟩

/-- A positive simple path contained in a single physical cycle is one of its
two full endpoint arcs. No graph simplicity, planarity, or L≥3 is assumed. -/
theorem graphPath_subcycle_is_forward_or_reverse_arc {G : FiniteMultigraph}
    (S : GraphCycle G) (p : GraphPath G) (a b : Fin S.length) (hab : a ≠ b)
    (hpositive : 0 < p.length) (hedges : p.edgeSet ⊆ S.edgeSet)
    (hstart : p.start = S.vertex a) (hfinish : p.finish = S.vertex b) :
    (p.vertexSet = cycleForwardVertices S a b ∧ p.edgeSet = cycleForwardEdges S a b) ∨
    (p.vertexSet = cycleForwardVertices S b a ∧ p.edgeSet = cycleForwardEdges S b a) := by
  exact graphPath_subcycle_arc_of_incidence S
    (fun i e he hi => graphCycle_incident_edge_is_prev_or_next S i e he hi)
    p a b hab hpositive hedges hstart hfinish

end Q23.Repair
#print axioms Q23.Repair.sixCut_no_internal_marker_next
#print axioms Q23.Repair.graphCycle_incident_edge_is_prev_or_next
#print axioms Q23.Repair.graphPath_subcycle_arc_of_incidence
#print axioms Q23.Repair.graphPath_subcycle_is_forward_or_reverse_arc
