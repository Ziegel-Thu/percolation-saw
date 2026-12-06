import RepairGridCutData
import RepairPathOps

namespace Q23.Repair

/-- The only common vertices of two different vertical segments in one column
are their common grid branch vertices. -/
private theorem vertical_common_branch {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (c r s : Fin 3) (hrs : r ≠ s) (v : G.Vertex)
    (hr : v ∈ (M.segment (.vertical r c)).vertexSet)
    (hs : v ∈ (M.segment (.vertical s c)).vertexSet) :
    ∃ i : Fin 4, v = M.node (i, c) ∧
      (i = r.castSucc ∨ i = r.succ) ∧ (i = s.castSucc ∨ i = s.succ) := by
  have hne : Grid43Segment.vertical r c ≠ Grid43Segment.vertical s c := by
    simp [hrs]
  obtain ⟨n, hnv, hnr, hns⟩ :=
    M.vertex_intersection (.vertical r c) (.vertical s c) hne v hr hs
  simp only [Grid43Segment.first, Grid43Segment.last] at hnr hns
  have hc : n.2 = c := by
    rcases hnr with h | h <;> exact congrArg Prod.snd h
  refine ⟨n.1, ?_, ?_, ?_⟩
  · have hn : n = (n.1, c) := Prod.ext rfl hc
    exact hnv.symm.trans (congrArg M.node hn)
  · rcases hnr with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)
  · rcases hns with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)

/-- Different columns cannot share a vertex, even at branch vertices. -/
private theorem vertical_different_columns {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (c d r s : Fin 3) (hcd : c ≠ d) :
    Disjoint (M.segment (.vertical r c)).vertexSet
      (M.segment (.vertical s d)).vertexSet := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  have hne : Grid43Segment.vertical r c ≠ Grid43Segment.vertical s d := by
    simp [hcd]
  obtain ⟨n, _, hnr, hns⟩ :=
    M.vertex_intersection (.vertical r c) (.vertical s d) hne v hv hw
  simp only [Grid43Segment.first, Grid43Segment.last] at hnr hns
  have hc : n.2 = c := by
    rcases hnr with h | h <;> exact congrArg Prod.snd h
  have hd : n.2 = d := by
    rcases hns with h | h <;> exact congrArg Prod.snd h
  exact hcd (hc.symm.trans hd)

/-- Assemble the three actual vertical paths in one column. -/
private theorem vertical_column_path {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (c : Fin 3) :
    ∃ p : GraphPath G, 0 < p.length ∧
      p.start = M.endpoint (c, false) ∧ p.finish = M.endpoint (c, true) ∧
      p.vertexSet = oneColumnVertices M c ∧ p.edgeSet = oneColumnEdges M c := by
  let p0 := M.segment (.vertical 0 c)
  let p1 := M.segment (.vertical 1 c)
  let p2 := M.segment (.vertical 2 c)
  have hj01 : p0.finish = p1.start := by
    simp [p0, p1, M.segment_finish, M.segment_start,
      Grid43Segment.first, Grid43Segment.last]
  have hj12 : p1.finish = p2.start := by
    simp [p1, p2, M.segment_finish, M.segment_start,
      Grid43Segment.first, Grid43Segment.last]
  have hi01 : p0.vertexSet ∩ p1.vertexSet = {p0.finish} := by
    ext v
    constructor
    · rintro ⟨hv0, hv1⟩
      obtain ⟨i, hvi, hi0, hi1⟩ :=
        vertical_common_branch M c 0 1 (by decide) v hv0 hv1
      have hi : i = 1 := by fin_cases i <;> simp_all
      simp only [Set.mem_singleton_iff]
      simpa [p0, M.segment_finish, Grid43Segment.last, hi] using hvi
    · intro hv
      have hv' : v = p0.finish := by simpa using hv
      subst v
      exact ⟨⟨Fin.last p0.length, rfl⟩, by rw [hj01]; exact ⟨0, rfl⟩⟩
  have hi12 : p1.vertexSet ∩ p2.vertexSet = {p1.finish} := by
    ext v
    constructor
    · rintro ⟨hv1, hv2⟩
      obtain ⟨i, hvi, hi1, hi2⟩ :=
        vertical_common_branch M c 1 2 (by decide) v hv1 hv2
      have hi : i = 2 := by fin_cases i <;> simp_all
      simp only [Set.mem_singleton_iff]
      simpa [p1, M.segment_finish, Grid43Segment.last, hi] using hvi
    · intro hv
      have hv' : v = p1.finish := by simpa using hv
      subst v
      exact ⟨⟨Fin.last p1.length, rfl⟩, by rw [hj12]; exact ⟨0, rfl⟩⟩
  have hd02 : Disjoint p0.vertexSet p2.vertexSet := by
    apply Set.disjoint_left.mpr
    intro v hv0 hv2
    obtain ⟨i, _, hi0, hi2⟩ :=
      vertical_common_branch M c 0 2 (by decide) v hv0 hv2
    fin_cases i <;> simp_all
  obtain ⟨q, hqlen, hqstart, hqfinish, hqv, hqe⟩ :=
    graphPath_concat_exists p0 p1 hj01 hi01
  have hiq2 : q.vertexSet ∩ p2.vertexSet = {q.finish} := by
    ext v
    constructor
    · rintro ⟨hvq, hv2⟩
      rw [hqv] at hvq
      rcases hvq with hv0 | hv1
      · exact (Set.disjoint_left.mp hd02 hv0 hv2).elim
      · have hv : v = p1.finish := by
          have h : v ∈ p1.vertexSet ∩ p2.vertexSet := ⟨hv1, hv2⟩
          simpa only [hi12, Set.mem_singleton_iff] using h
        simpa only [Set.mem_singleton_iff, hqfinish] using hv
    · intro hv
      have hv' : v = q.finish := by simpa using hv
      subst v
      exact ⟨⟨Fin.last q.length, rfl⟩, by
        rw [hqfinish, hj12]; exact ⟨0, rfl⟩⟩
  have hjq2 : q.finish = p2.start := hqfinish.trans hj12
  obtain ⟨p, hplen, hpstart, hpfinish, hpv, hpe⟩ :=
    graphPath_concat_exists q p2 hjq2 hiq2
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hplen, hqlen]
    have h := M.segment_positive (.vertical 0 c)
    change 0 < p0.length at h
    omega
  · rw [hpstart, hqstart]
    simpa [p0, Grid43Subdivision.endpoint, Grid43Segment.first] using
      M.segment_start (.vertical 0 c)
  · rw [hpfinish]
    simpa [p2, Grid43Subdivision.endpoint, Grid43Segment.last] using
      M.segment_finish (.vertical 2 c)
  · rw [hpv, hqv]
    ext v
    change (v ∈ p0.vertexSet ∨ v ∈ p1.vertexSet) ∨ v ∈ p2.vertexSet ↔
      ∃ r : Fin 3, v ∈ (M.segment (.vertical r c)).vertexSet
    constructor
    · rintro ((hv | hv) | hv)
      · exact ⟨0, hv⟩
      · exact ⟨1, hv⟩
      · exact ⟨2, hv⟩
    · rintro ⟨r, hv⟩
      fin_cases r
      · exact Or.inl (Or.inl hv)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr hv
  · rw [hpe, hqe]
    ext e
    change (e ∈ p0.edgeSet ∨ e ∈ p1.edgeSet) ∨ e ∈ p2.edgeSet ↔
      ∃ r : Fin 3, e ∈ (M.segment (.vertical r c)).edgeSet
    constructor
    · rintro ((he | he) | he)
      · exact ⟨0, he⟩
      · exact ⟨1, he⟩
      · exact ⟨2, he⟩
    · rintro ⟨r, he⟩
      fin_cases r
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr he)
      · exact Or.inr he

/-- Three actual complete column paths, with exact physical supports, disjoint
columns, and no other top/bottom endpoint along a column interior. -/
theorem grid43_complete_columns {G : FiniteMultigraph} (M : Grid43Subdivision G) :
    (∀ x : Grid43End, M.endpoint x ∈ M.vertices) ∧
    ∃ X : Fin 3 → GraphPath G,
      (∀ c, 0 < (X c).length ∧
        (X c).start = M.endpoint (c, false) ∧
        (X c).finish = M.endpoint (c, true) ∧
        (X c).vertexSet = oneColumnVertices M c ∧
        (X c).edgeSet = oneColumnEdges M c) ∧
      (∀ c d, c ≠ d → Disjoint (X c).vertexSet (X d).vertexSet) ∧
      (∀ (c : Fin 3) (x : Grid43End), M.endpoint x ∈ (X c).vertexSet →
        x = (c, false) ∨ x = (c, true)) := by
  classical
  constructor
  · rintro ⟨c, b⟩
    cases b
    · refine ⟨.vertical 0 c, ?_⟩
      change M.node (0, c) ∈ (M.segment (.vertical 0 c)).vertexSet
      exact ⟨0, by simpa [GraphPath.start, Grid43Segment.first] using M.segment_start (.vertical 0 c)⟩
    · refine ⟨.vertical 2 c, ?_⟩
      change M.node (3, c) ∈ (M.segment (.vertical 2 c)).vertexSet
      exact ⟨Fin.last _, by simpa [GraphPath.finish, Grid43Segment.last] using M.segment_finish (.vertical 2 c)⟩
  · have hex := vertical_column_path M
    choose X hpos hstart hfinish hvertices hedges using hex
    refine ⟨X, ?_, ?_, ?_⟩
    · intro c
      exact ⟨hpos c, hstart c, hfinish c, hvertices c, hedges c⟩
    · intro c d hcd
      rw [hvertices c, hvertices d]
      apply Set.disjoint_left.mpr
      rintro v ⟨r, hvr⟩ ⟨s, hvs⟩
      exact Set.disjoint_left.mp (vertical_different_columns M c d r s hcd) hvr hvs
    · intro c ⟨d, b⟩ hv
      rw [hvertices c] at hv
      obtain ⟨r, hr⟩ := hv
      change M.node (if b then 3 else 0, d) ∈
        (M.segment (.vertical r c)).vertexSet at hr
      have h := M.no_extra_branch (.vertical r c) (if b then 3 else 0, d) hr
      simp only [Grid43Segment.first, Grid43Segment.last] at h
      have hd : d = c := by
        rcases h with h | h <;> exact congrArg Prod.snd h
      subst d
      cases b <;> simp

end Q23.Repair
#print axioms Q23.Repair.grid43_complete_columns
