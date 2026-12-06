-- Adapted after paper §§2.1/3.2 review; source hash recorded in local/grid-reuse-01.sha256.
import RepairPlane

namespace Q23.Repair

/-- Reverse the actual finite vertex and edge sequences of a simple graph path. -/
theorem graphPath_reverse_exists {G : Q23.Repair.FiniteMultigraph} (p : Q23.Repair.GraphPath G) :
    ∃ q : Q23.Repair.GraphPath G, q.length = p.length ∧
      q.start = p.finish ∧ q.finish = p.start ∧
      q.vertexSet = p.vertexSet ∧ q.edgeSet = p.edgeSet := by
  let q : Q23.Repair.GraphPath G :=
    { length := p.length
      vertex := fun i => p.vertex i.rev
      edge := fun i => p.edge i.rev
      vertex_injective := p.vertex_injective.comp Fin.rev_injective
      incidence := by
        intro i
        have h := p.incidence i.rev
        simp only [Fin.rev_castSucc, Fin.rev_succ]
        exact h.symm }
  refine ⟨q, rfl, ?_, ?_, ?_, ?_⟩
  · simp [q, Q23.Repair.GraphPath.start, Q23.Repair.GraphPath.finish]
  · simp [q, Q23.Repair.GraphPath.start, Q23.Repair.GraphPath.finish]
  · change Set.range (fun i : Fin (p.length + 1) => p.vertex i.rev) = Set.range p.vertex
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, by simp⟩
  · change Set.range (fun i : Fin p.length => p.edge i.rev) = Set.range p.edge
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, by simp⟩

#print axioms graphPath_reverse_exists




open Set



/-- Concatenate two undirected simple paths meeting exactly at the join.
The construction keeps the prefix of `p` before its last vertex and all of
`q`; this treats both zero-length cases uniformly. -/
theorem graphPath_concat_exists {G : Q23.Repair.FiniteMultigraph}
    (p q : Q23.Repair.GraphPath G) (hj : p.finish = q.start)
    (hi : p.vertexSet ∩ q.vertexSet = {p.finish}) :
    ∃ r : Q23.Repair.GraphPath G, r.length = p.length + q.length ∧
      r.start = p.start ∧ r.finish = q.finish ∧
      r.vertexSet = p.vertexSet ∪ q.vertexSet ∧
      r.edgeSet = p.edgeSet ∪ q.edgeSet := by
  let v : Fin (p.length + q.length + 1) → G.Vertex :=
    Fin.append (m := p.length) (n := q.length + 1)
      (fun i : Fin p.length => p.vertex i.castSucc) q.vertex
  let e : Fin (p.length + q.length) → G.Edge := Fin.append p.edge q.edge
  have vl (i : Fin (p.length + 1)) :
      v (i.castLE (by omega)) = p.vertex i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change v (Fin.natAdd p.length (0 : Fin (q.length + 1))) = p.vertex (Fin.last p.length)
      simpa [v, GraphPath.finish, GraphPath.start] using hj.symm
    · change v (Fin.castAdd (q.length + 1) k) = p.vertex k.castSucc
      simp [v]
  have vr (i : Fin (q.length + 1)) :
      v (Fin.natAdd p.length i) = q.vertex i := by
    simp [v]
  have vinj : Function.Injective v := by
    apply (Fin.append_injective_iff (m := p.length) (n := q.length + 1)).mpr
    refine ⟨?_, q.vertex_injective, ?_⟩
    · intro a b h
      exact Fin.castSucc_injective _ (p.vertex_injective h)
    · intro i j h
      have hm : p.vertex i.castSucc ∈ p.vertexSet ∩ q.vertexSet := by
        exact ⟨⟨i.castSucc, rfl⟩, ⟨j, h.symm⟩⟩
      have he : p.vertex i.castSucc = p.finish := by simpa [hi] using hm
      have hidx : i.castSucc = Fin.last p.length := p.vertex_injective he
      have hn := congrArg Fin.val hidx
      simp only [Fin.val_castSucc, Fin.val_last] at hn
      omega
  have vinc : ∀ i : Fin (p.length + q.length),
      G.Incident (e i) (v i.castSucc) (v i.succ) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      have h0 : (Fin.castAdd q.length k).castSucc =
          k.castSucc.castLE (by omega) := Fin.ext rfl
      have h1 : (Fin.castAdd q.length k).succ =
          k.succ.castLE (by omega) := Fin.ext rfl
      rw [h0, h1, vl, vl]
      simpa [e] using p.incidence k
    · intro k
      have h0 : (Fin.natAdd p.length k).castSucc =
          Fin.natAdd p.length k.castSucc := Fin.ext rfl
      have h1 : (Fin.natAdd p.length k).succ =
          Fin.natAdd p.length k.succ := Fin.ext (by simp; omega)
      rw [h0, h1, vr, vr]
      simpa [e] using q.incidence k
  let r : Q23.Repair.GraphPath G := ⟨p.length + q.length, v, e, vinj, vinc⟩
  refine ⟨r, rfl, ?_, ?_, ?_, ?_⟩
  · change v 0 = p.vertex 0
    simpa using vl 0
  · change v (Fin.last (p.length + q.length)) = q.vertex (Fin.last q.length)
    simpa using vr (Fin.last q.length)
  · change Set.range v = Set.range p.vertex ∪ Set.range q.vertex
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (m := p.length) (n := q.length + 1) ?_ ?_ i
      · intro k
        left
        exact ⟨k.castSucc, by simp [v]⟩
      · intro k
        right
        exact ⟨k, (vr k).symm⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i.castLE (by omega), (vl i).trans hi⟩
      · exact ⟨Fin.natAdd p.length i, (vr i).trans hi⟩
  · change Set.range e = Set.range p.edge ∪ Set.range q.edge
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases ?_ ?_ i
      · intro k
        left
        exact ⟨k, by simp [e]⟩
      · intro k
        right
        exact ⟨k, by simp [e]⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd q.length i, by simpa [e] using hi⟩
      · exact ⟨Fin.natAdd p.length i, by simpa [e] using hi⟩

#print axioms graphPath_concat_exists

/-- Actual simple path pieces arranged around k distinct joints in cyclic
order. The fields are local join/disjointness data, not an already-assembled
cycle or an existential restatement of the target. Two-joint multigraph cycles
are allowed, and distinct path edge identities must stay disjoint. -/
structure GraphPathCycleFamily (G : FiniteMultigraph) (k : ℕ) where
  k_ge_two : 2 ≤ k
  joint : Fin k → G.Vertex
  joint_injective : Function.Injective joint
  path : Fin k → GraphPath G
  path_positive : ∀ i, 0 < (path i).length
  path_start : ∀ i, (path i).start = joint i
  path_finish : ∀ i, (path i).finish = joint (cycleNext k (by omega) i)
  only_endpoint_joints : ∀ i j, joint j ∈ (path i).vertexSet →
    j = i ∨ j = cycleNext k (by omega) i
  path_intersections : ∀ i j, i ≠ j → ∀ v,
    v ∈ (path i).vertexSet → v ∈ (path j).vertexSet →
    ∃ t, v = joint t ∧ (t = i ∨ t = cycleNext k (by omega) i) ∧
      (t = j ∨ t = cycleNext k (by omega) j)
  path_edges_disjoint : ∀ i j, i ≠ j → Disjoint (path i).edgeSet (path j).edgeSet

/-- A simple path cannot repeat an edge identity. -/
private theorem graphPath_edge_injective {G : FiniteMultigraph} (p : GraphPath G) :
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

/-- Close two simple paths which meet exactly at their paired ends. -/
private theorem graphCycle_of_two_paths {G : FiniteMultigraph} (p q : GraphPath G)
    (hp : 0 < p.length) (hq : 0 < q.length)
    (hpq : p.finish = q.start) (hqp : q.finish = p.start)
    (hv : p.vertexSet ∩ q.vertexSet = {p.start, p.finish})
    (he : Disjoint p.edgeSet q.edgeSet) :
    ∃ S : GraphCycle G, S.vertexSet = p.vertexSet ∪ q.vertexSet ∧
      S.edgeSet = p.edgeSet ∪ q.edgeSet := by
  classical
  letI : NeZero p.length := ⟨Nat.ne_of_gt hp⟩
  letI : NeZero q.length := ⟨Nat.ne_of_gt hq⟩
  let N := p.length + q.length
  have hN : 2 ≤ N := by dsimp [N]; omega
  let v : Fin N → G.Vertex := Fin.append (fun i : Fin p.length => p.vertex i.castSucc)
    (fun i : Fin q.length => q.vertex i.castSucc)
  let e : Fin N → G.Edge := Fin.append p.edge q.edge
  have p_ne_finish (i : Fin p.length) : p.vertex i.castSucc ≠ p.finish := by
    intro hi
    have h := congrArg Fin.val (p.vertex_injective hi)
    simp only [Fin.val_castSucc, Fin.val_last] at h
    omega
  have q_ne_finish (i : Fin q.length) : q.vertex i.castSucc ≠ q.finish := by
    intro hi
    have h := congrArg Fin.val (q.vertex_injective hi)
    simp only [Fin.val_castSucc, Fin.val_last] at h
    omega
  have hvinj : Function.Injective v := by
    apply Fin.append_injective_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro a b h
      exact Fin.castSucc_injective _ (p.vertex_injective h)
    · intro a b h
      exact Fin.castSucc_injective _ (q.vertex_injective h)
    · intro a b h
      have hm : p.vertex a.castSucc ∈ p.vertexSet ∩ q.vertexSet :=
        ⟨⟨a.castSucc, rfl⟩, ⟨b.castSucc, h.symm⟩⟩
      rw [hv] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hstart | hfinish
      · apply q_ne_finish b
        rw [hqp, ← hstart, h]
      · exact p_ne_finish a hfinish
  have heinj : Function.Injective e := by
    apply Fin.append_injective_iff.mpr
    refine ⟨graphPath_edge_injective p, graphPath_edge_injective q, ?_⟩
    intro a b hab
    exact Set.disjoint_left.mp he ⟨a, rfl⟩ ⟨b, hab.symm⟩
  have hinc : ∀ i : Fin N, G.Incident (e i) (v i) (v (cycleNext N (by omega) i)) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      by_cases ha : a.val + 1 < p.length
      · have hn : cycleNext N (by omega) (Fin.castAdd q.length a) =
            Fin.castAdd q.length ⟨a.val + 1, ha⟩ := by
          apply Fin.ext
          simp only [cycleNext, Fin.val_castAdd]
          rw [Nat.mod_eq_of_lt (by dsimp [N]; omega)]
        rw [hn]
        have hs : (⟨a.val + 1, ha⟩ : Fin p.length).castSucc = a.succ := Fin.ext rfl
        simpa only [v, e, Fin.append_left, hs] using p.incidence a
      · have haeq : a.val + 1 = p.length := by omega
        have hn : cycleNext N (by omega) (Fin.castAdd q.length a) =
            Fin.natAdd p.length (0 : Fin q.length) := by
          apply Fin.ext
          simp only [cycleNext, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, add_zero]
          rw [Nat.mod_eq_of_lt (by dsimp [N]; omega)]
          exact haeq
        rw [hn]
        have hs : a.succ = Fin.last p.length := Fin.ext (by simpa using haeq)
        simp only [v, e, Fin.append_left, Fin.append_right]
        change G.Incident (p.edge a) (p.vertex a.castSucc) q.start
        rw [← hpq, GraphPath.finish, ← hs]
        exact p.incidence a
    · intro b
      by_cases hb : b.val + 1 < q.length
      · have hn : cycleNext N (by omega) (Fin.natAdd p.length b) =
            Fin.natAdd p.length ⟨b.val + 1, hb⟩ := by
          apply Fin.ext
          simp only [cycleNext, Fin.val_natAdd]
          rw [Nat.mod_eq_of_lt (by dsimp [N]; omega)]
          omega
        rw [hn]
        have hs : (⟨b.val + 1, hb⟩ : Fin q.length).castSucc = b.succ := Fin.ext rfl
        simpa only [v, e, Fin.append_right, hs] using q.incidence b
      · have hbeq : b.val + 1 = q.length := by omega
        have hn : cycleNext N (by omega) (Fin.natAdd p.length b) =
            Fin.castAdd q.length (0 : Fin p.length) := by
          apply Fin.ext
          simp only [cycleNext, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]
          have heq : p.length + b.val + 1 = N := by dsimp [N]; omega
          rw [heq, Nat.mod_self]
        rw [hn]
        have hs : b.succ = Fin.last q.length := Fin.ext (by simpa using hbeq)
        simp only [v, e, Fin.append_left, Fin.append_right]
        change G.Incident (q.edge b) (q.vertex b.castSucc) p.start
        rw [← hqp, GraphPath.finish, ← hs]
        exact q.incidence b
  let S : GraphCycle G := ⟨N, hN, v, e, hvinj, heinj, hinc⟩
  refine ⟨S, ?_, ?_⟩
  · change Set.range v = p.vertexSet ∪ q.vertexSet
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases ?_ ?_ i
      · intro a; exact Or.inl ⟨a.castSucc, by simp [v]⟩
      · intro b; exact Or.inr ⟨b.castSucc, by simp [v]⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · revert hi
        refine Fin.lastCases ?_ (fun a => ?_) i
        · intro hi
          refine ⟨Fin.natAdd p.length (0 : Fin q.length), ?_⟩
          simp only [v, Fin.append_right, Fin.castSucc_zero]
          change q.start = x
          exact hpq.symm.trans hi
        · intro hi
          exact ⟨Fin.castAdd q.length a, by simpa [v] using hi⟩
      · revert hi
        refine Fin.lastCases ?_ (fun b => ?_) i
        · intro hi
          refine ⟨Fin.castAdd q.length (0 : Fin p.length), ?_⟩
          simp only [v, Fin.append_left, Fin.castSucc_zero]
          change p.start = x
          exact hqp.symm.trans hi
        · intro hi
          exact ⟨Fin.natAdd p.length b, by simpa [v] using hi⟩
  · change Set.range e = p.edgeSet ∪ q.edgeSet
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases ?_ ?_ i
      · intro a; exact Or.inl ⟨a, by simp [e]⟩
      · intro b; exact Or.inr ⟨b, by simp [e]⟩
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.castAdd q.length a, by simpa [e] using ha⟩
      · exact ⟨Fin.natAdd p.length b, by simpa [e] using hb⟩

/-- Concatenate any nonempty proper initial segment of the cyclic path family. -/
private theorem graphPath_cycle_family_prefix {G : FiniteMultigraph} {k : ℕ}
    (F : GraphPathCycleFamily G k) (m : ℕ) (hm0 : 0 < m) (hmk : m < k) :
    ∃ P : GraphPath G, 0 < P.length ∧
      P.start = F.joint ⟨0, by have := F.k_ge_two; omega⟩ ∧
      P.finish = F.joint ⟨m, hmk⟩ ∧
      P.vertexSet = {v | ∃ i : Fin k, i.val < m ∧ v ∈ (F.path i).vertexSet} ∧
      P.edgeSet = {e | ∃ i : Fin k, i.val < m ∧ e ∈ (F.path i).edgeSet} := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst m
      let z : Fin k := ⟨0, by have := F.k_ge_two; omega⟩
      refine ⟨F.path z, F.path_positive z, F.path_start z, ?_, ?_, ?_⟩
      · rw [F.path_finish]
        congr 1
        apply Fin.ext
        simp only [cycleNext]
        exact Nat.mod_eq_of_lt hmk
      · ext v
        constructor
        · intro hv
          exact ⟨z, by simp [z], hv⟩
        · rintro ⟨i, hi, hv⟩
          have hiz : i = z := Fin.ext (by simp only [z]; omega)
          simpa only [hiz] using hv
      · ext e
        constructor
        · intro he
          exact ⟨z, by simp [z], he⟩
        · rintro ⟨i, hi, he⟩
          have hiz : i = z := Fin.ext (by simp only [z]; omega)
          simpa only [hiz] using he
    · let t : ℕ := m - 1
      have ht0 : 0 < t := by dsimp [t]; omega
      have htk : t < k := by dsimp [t]; omega
      have htm : t < m := by dsimp [t]; omega
      have hsucc : t + 1 = m := by dsimp [t]; omega
      obtain ⟨P, hpos, hstart, hfinish, hvertices, hedges⟩ := ih t htm ht0 htk
      let j : Fin k := ⟨t, htk⟩
      have hjnext : cycleNext k (by have := F.k_ge_two; omega) j = ⟨m, hmk⟩ := by
        apply Fin.ext
        simp only [cycleNext]
        rw [Nat.mod_eq_of_lt (by dsimp [j]; omega)]
        exact hsucc
      have hj : P.finish = (F.path j).start := by
        rw [hfinish, F.path_start]
      have hinter : P.vertexSet ∩ (F.path j).vertexSet = {P.finish} := by
        ext v
        constructor
        · rintro ⟨hvP, hvj⟩
          rw [hvertices] at hvP
          obtain ⟨i, hi, hvi⟩ := hvP
          have hij : i ≠ j := by
            intro heq
            have := congrArg Fin.val heq
            dsimp [j] at this
            omega
          obtain ⟨s, hvs, hsi, hsj⟩ := F.path_intersections i j hij v hvi hvj
          have hinext : (cycleNext k (by have := F.k_ge_two; omega) i).val = i.val + 1 := by
            simp only [cycleNext]
            exact Nat.mod_eq_of_lt (by omega)
          have hjnextval : (cycleNext k (by have := F.k_ge_two; omega) j).val = t + 1 := by
            rw [hjnext]
            exact hsucc.symm
          have hsj' : s.val = t ∨ s.val = t + 1 := by
            rcases hsj with h | h
            · left; simpa [j] using congrArg Fin.val h
            · right; simpa [hjnextval] using congrArg Fin.val h
          have hsi' : s.val = i.val ∨ s.val = i.val + 1 := by
            rcases hsi with h | h
            · exact Or.inl (congrArg Fin.val h)
            · exact Or.inr (by simpa [hinext] using congrArg Fin.val h)
          have hs : s = j := by apply Fin.ext; dsimp [j]; omega
          simp only [Set.mem_singleton_iff]
          rw [hvs, hs, hfinish]
        · intro hv
          simp only [Set.mem_singleton_iff] at hv
          subst v
          exact ⟨⟨Fin.last P.length, rfl⟩, by
            rw [hj]
            exact ⟨0, rfl⟩⟩
      obtain ⟨R, hlen, hrstart, hrfinish, hrvertices, hredges⟩ :=
        graphPath_concat_exists P (F.path j) hj hinter
      refine ⟨R, by rw [hlen]; omega, hrstart.trans hstart, ?_, ?_, ?_⟩
      · rw [hrfinish, F.path_finish, hjnext]
      · rw [hrvertices, hvertices]
        ext v
        simp only [Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (⟨i, hi, hvi⟩ | hvj)
          · exact ⟨i, by omega, hvi⟩
          · exact ⟨j, by dsimp [j]; omega, hvj⟩
        · rintro ⟨i, hi, hvi⟩
          by_cases hit : i.val < t
          · exact Or.inl ⟨i, hit, hvi⟩
          · right
            have hij : i = j := by apply Fin.ext; dsimp [j]; omega
            simpa only [hij] using hvi
      · rw [hredges, hedges]
        ext e
        simp only [Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (⟨i, hi, hei⟩ | hej)
          · exact ⟨i, by omega, hei⟩
          · exact ⟨j, by dsimp [j]; omega, hej⟩
        · rintro ⟨i, hi, hei⟩
          by_cases hit : i.val < t
          · exact Or.inl ⟨i, hit, hei⟩
          · right
            have hij : i = j := by apply Fin.ext; dsimp [j]; omega
            simpa only [hij] using hei

/-- Assemble the actual finite vertex/edge sequences of cyclically joined
simple graph paths into one simple multigraph cycle with EXACT supports. -/
theorem graphCycle_of_path_cycle_family {G : FiniteMultigraph} {k : ℕ}
    (F : GraphPathCycleFamily G k) :
    ∃ S : GraphCycle G,
      S.vertexSet = {v | ∃ i, v ∈ (F.path i).vertexSet} ∧
      S.edgeSet = {e | ∃ i, e ∈ (F.path i).edgeSet} := by
  classical
  let m := k - 1
  have hm0 : 0 < m := by dsimp [m]; have := F.k_ge_two; omega
  have hmk : m < k := by dsimp [m]; have := F.k_ge_two; omega
  have hmsucc : m + 1 = k := by dsimp [m]; have := F.k_ge_two; omega
  let j : Fin k := ⟨m, hmk⟩
  let z : Fin k := ⟨0, by have := F.k_ge_two; omega⟩
  have hnext : cycleNext k (by have := F.k_ge_two; omega) j = z := by
    apply Fin.ext
    simp only [cycleNext]
    change (m + 1) % k = 0
    rw [hmsucc, Nat.mod_self]
  obtain ⟨P, hpos, hstart, hfinish, hvertices, hedges⟩ :=
    graphPath_cycle_family_prefix F m hm0 hmk
  have hpq : P.finish = (F.path j).start := by
    rw [hfinish, F.path_start]
  have hqp : (F.path j).finish = P.start := by
    rw [F.path_finish, hnext, hstart]
  have hinter : P.vertexSet ∩ (F.path j).vertexSet = {P.start, P.finish} := by
    ext v
    constructor
    · rintro ⟨hvP, hvj⟩
      rw [hvertices] at hvP
      obtain ⟨i, hi, hvi⟩ := hvP
      have hij : i ≠ j := by
        intro heq
        have h := congrArg Fin.val heq
        dsimp [j] at h
        omega
      obtain ⟨s, hvs, _, hsj⟩ := F.path_intersections i j hij v hvi hvj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hsj with hs | hs
      · right
        calc
          v = F.joint s := hvs
          _ = F.joint j := congrArg F.joint hs
          _ = P.finish := hfinish.symm
      · left
        calc
          v = F.joint s := hvs
          _ = F.joint z := congrArg F.joint (hs.trans hnext)
          _ = P.start := hstart.symm
    · intro hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact ⟨⟨0, rfl⟩, ⟨Fin.last (F.path j).length, hqp⟩⟩
      · exact ⟨⟨Fin.last P.length, rfl⟩, ⟨0, hpq.symm⟩⟩
  have hdisj : Disjoint P.edgeSet (F.path j).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e heP hej
    rw [hedges] at heP
    obtain ⟨i, hi, hei⟩ := heP
    have hij : i ≠ j := by
      intro heq
      have h := congrArg Fin.val heq
      dsimp [j] at h
      omega
    exact Set.disjoint_left.mp (F.path_edges_disjoint i j hij) hei hej
  obtain ⟨S, hSv, hSe⟩ := graphCycle_of_two_paths P (F.path j) hpos
    (F.path_positive j) hpq hqp hinter hdisj
  refine ⟨S, ?_, ?_⟩
  · rw [hSv, hvertices]
    ext v
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨i, _, hvi⟩ | hvj)
      · exact ⟨i, hvi⟩
      · exact ⟨j, hvj⟩
    · rintro ⟨i, hvi⟩
      by_cases hi : i.val < m
      · exact Or.inl ⟨i, hi, hvi⟩
      · right
        have hij : i = j := by apply Fin.ext; dsimp [j]; have := i.isLt; omega
        simpa only [hij] using hvi
  · rw [hSe, hedges]
    ext e
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨i, _, hei⟩ | hej)
      · exact ⟨i, hei⟩
      · exact ⟨j, hej⟩
    · rintro ⟨i, hei⟩
      by_cases hi : i.val < m
      · exact Or.inl ⟨i, hi, hei⟩
      · right
        have hij : i = j := by apply Fin.ext; dsimp [j]; have := i.isLt; omega
        simpa only [hij] using hei

end Q23.Repair

#print axioms Q23.Repair.graphCycle_of_path_cycle_family
