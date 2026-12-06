import RepairMatchingOrder
import RepairGridEndpoint

namespace Q23.Repair

/-- Reverse a path if requested, without changing its edge and vertex supports. -/
private theorem grid43_orient_path {G : FiniteMultigraph} (p : GraphPath G) (rev : Bool) :
    ∃ q : GraphPath G, q.length = p.length ∧
      q.start = (if rev then p.finish else p.start) ∧
      q.finish = (if rev then p.start else p.finish) ∧
      q.vertexSet = p.vertexSet ∧ q.edgeSet = p.edgeSet := by
  cases rev
  · exact ⟨p, rfl, rfl, rfl, rfl, rfl⟩
  · simpa using graphPath_reverse_exists p

/-- Choose and orient every physical matching piece along the given cyclic order. -/
private theorem grid43_paths_of_ordering {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (m n : Grid43Matching) (P Q : Fin 3 → GraphPath G)
    (hP : ∀ i, (P i).start = M.endpoint (m i).1 ∧ (P i).finish = M.endpoint (m i).2)
    (hQ : ∀ i, (Q i).start = M.endpoint (n i).1 ∧ (Q i).finish = M.endpoint (n i).2)
    (O : Grid43CycleOrdering m n) :
    ∃ R : Fin 6 → GraphPath G, ∀ i,
      (R i).start = M.endpoint (O.vertex i) ∧
      (R i).finish = M.endpoint (O.vertex (cycleNext 6 (by decide) i)) ∧
      (R i).length = (Sum.elim P Q (O.piece i)).length ∧
      (R i).vertexSet = (Sum.elim P Q (O.piece i)).vertexSet ∧
      (R i).edgeSet = (Sum.elim P Q (O.piece i)).edgeSet := by
  classical
  have hor (i : Fin 6) := grid43_orient_path (Sum.elim P Q (O.piece i)) (O.reverse i)
  choose R hlen hstart hfinish hv he using hor
  refine ⟨R, fun i => ?_⟩
  have hbase (s : Fin 3 ⊕ Fin 3) :
      ((Sum.elim P Q s).start, (Sum.elim P Q s).finish) =
        (M.endpoint (matchingPieceEndpoints m n s).1,
         M.endpoint (matchingPieceEndpoints m n s).2) := by
    cases s with
    | inl a => exact Prod.ext (hP a).1 (hP a).2
    | inr a => exact Prod.ext (hQ a).1 (hQ a).2
  have hpair := congrArg (fun x : Grid43End × Grid43End =>
    (M.endpoint x.1, M.endpoint x.2)) (O.incidence i)
  have hend : ((R i).start, (R i).finish) =
      (M.endpoint (O.vertex i), M.endpoint (O.vertex (cycleNext 6 (by decide) i))) := by
    rw [hstart i, hfinish i]
    cases hr : O.reverse i with
    | false =>
      simp only [hr, Bool.false_eq_true, if_false] at hpair ⊢
      exact (hbase (O.piece i)).trans hpair
    | true =>
      simp only [hr, if_true] at hpair ⊢
      have hb := congrArg Prod.swap (hbase (O.piece i))
      simpa only [Prod.swap_prod_mk] using hb.trans hpair
  exact ⟨congrArg Prod.fst hend, congrArg Prod.snd hend, hlen i, hv i, he i⟩

/-- The six named terminals are distinct vertices of the actual grid. -/
private theorem grid43_endpoint_injective {G : FiniteMultigraph} (M : Grid43Subdivision G) :
    Function.Injective M.endpoint := by
  intro x y h
  apply M.node_injective at h
  rcases x with ⟨x, b⟩
  rcases y with ⟨y, c⟩
  cases b <;> cases c <;> simp_all [Grid43Subdivision.endpoint]

private theorem grid43_endpoint_mem_vertices {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (x : Grid43End) : M.endpoint x ∈ M.vertices := by
  rcases x with ⟨a, b⟩
  cases b with
  | false =>
    refine ⟨.vertical 0 a, ⟨0, ?_⟩⟩
    simpa [GraphPath.start, Grid43Subdivision.endpoint, Grid43Segment.first] using
      M.segment_start (.vertical 0 a)
  | true =>
    refine ⟨.vertical 2 a, ⟨Fin.last (M.segment (.vertical 2 a)).length, ?_⟩⟩
    simpa [GraphPath.finish, Grid43Subdivision.endpoint, Grid43Segment.last] using
      M.segment_finish (.vertical 2 a)

private theorem grid43_forbidden_mem_vertices {G : FiniteMultigraph} (M : Grid43Subdivision G) :
    M.forbidden ∈ M.vertices := by
  refine ⟨.vertical 1 1, ⟨0, ?_⟩⟩
  simpa [GraphPath.start, Grid43Subdivision.forbidden, Grid43Segment.first] using
    M.segment_start (.vertical 1 1)

private theorem grid43_forbidden_ne_endpoint {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (x : Grid43End) : M.forbidden ≠ M.endpoint x := by
  intro h
  apply M.node_injective at h
  rcases x with ⟨c, b⟩
  cases b <;> simp [Grid43Subdivision.forbidden, Grid43Subdivision.endpoint] at h

private theorem grid43_matching_endpoints_ne (m : Grid43Matching)
    (hm : Grid43PerfectMatching m) (i : Fin 3) : (m i).1 ≠ (m i).2 := by
  intro h
  have hslots : (i, false) = (i, true) := hm.1 (by simpa using h)
  have : false = true := congrArg Prod.snd hslots
  contradiction

private theorem grid43_path_length_pos {G : FiniteMultigraph} (p : GraphPath G)
    (h : p.start ≠ p.finish) : 0 < p.length := by
  by_contra hn
  have hz : p.length = 0 := by omega
  apply h
  apply congrArg p.vertex
  apply Fin.ext
  simp [hz]

private theorem grid43_path_src_mem {G : FiniteMultigraph} (p : GraphPath G)
    (e : G.Edge) (he : e ∈ p.edgeSet) : G.src e ∈ p.vertexSet := by
  obtain ⟨i, rfl⟩ := he
  rcases p.incidence i with h | h
  · exact ⟨i.castSucc, h.1.symm⟩
  · exact ⟨i.succ, h.1.symm⟩

private theorem grid43_path_edges_disjoint {G : FiniteMultigraph} (p q : GraphPath G)
    (hv : Disjoint p.vertexSet q.vertexSet) : Disjoint p.edgeSet q.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e he he'
  exact Set.disjoint_left.mp hv (grid43_path_src_mem p e he) (grid43_path_src_mem q e he')

/-- Physical assembly once the internal paths have been shown to meet the six
named terminals only at their own ends. -/
private theorem grid43_family_from_endpoint_control {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (m : Grid43Matching) (P : Fin 3 → GraphPath G)
    (hExterior : Grid43ExteriorLinkage M m P) (choice : Fin 3)
    (Q : Fin 3 → GraphPath G)
    (hends : ∀ i, (Q i).start = M.endpoint ((grid43MatchingChoice choice i).1) ∧
      (Q i).finish = M.endpoint ((grid43MatchingChoice choice i).2))
    (hsupport : ∀ i, (Q i).vertexSet = M.routeVertices (grid43ChoiceRoutes choice i) ∧
      (Q i).edgeSet = M.routeEdges (grid43ChoiceRoutes choice i))
    (havoid : ∀ i, M.forbidden ∉ (Q i).vertexSet)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet)
    (O : Grid43CycleOrdering m (grid43MatchingChoice choice))
    (hQend : ∀ i x, M.endpoint x ∈ (Q i).vertexSet →
      x = (grid43MatchingChoice choice i).1 ∨ x = (grid43MatchingChoice choice i).2) :
    ∃ F : GraphPathCycleFamily G 6,
      {e | ∃ i, e ∈ (F.path i).edgeSet} =
        {e | (∃ i, e ∈ (P i).edgeSet) ∨
          (∃ i, e ∈ M.routeEdges (grid43ChoiceRoutes choice i))} ∧
      (∀ i, M.forbidden ∉ (F.path i).vertexSet) ∧
      (∀ i, (P i).vertexSet ⊆ {v | ∃ j, v ∈ (F.path j).vertexSet}) := by
  classical
  let n := grid43MatchingChoice choice
  let raw : (Fin 3 ⊕ Fin 3) → GraphPath G := Sum.elim P Q
  obtain ⟨R, hR⟩ := grid43_paths_of_ordering M m n P Q hExterior.2.1 hends O
  have hQgrid (i : Fin 3) : (Q i).vertexSet ⊆ M.vertices := by
    intro v hv
    rw [(hsupport i).1] at hv
    obtain ⟨s, _, hs⟩ := hv
    exact ⟨s, hs⟩
  have hQedges (i : Fin 3) : (Q i).edgeSet ⊆ M.edges := by
    intro e he
    rw [(hsupport i).2] at he
    obtain ⟨s, _, hs⟩ := he
    exact ⟨s, hs⟩
  have hPavoid (i : Fin 3) : M.forbidden ∉ (P i).vertexSet := by
    intro hv
    have hm : M.forbidden ∈ (P i).vertexSet ∩ M.vertices :=
      ⟨hv, grid43_forbidden_mem_vertices M⟩
    rw [hExterior.2.2.1 i] at hm
    change M.forbidden = M.endpoint (m i).1 ∨ M.forbidden = M.endpoint (m i).2 at hm
    rcases hm with hm | hm
    · exact grid43_forbidden_ne_endpoint M _ hm
    · exact grid43_forbidden_ne_endpoint M _ hm
  have hpieces_end (s : Fin 3 ⊕ Fin 3) (x : Grid43End)
      (hx : M.endpoint x ∈ (raw s).vertexSet) :
      x = (matchingPieceEndpoints m n s).1 ∨ x = (matchingPieceEndpoints m n s).2 := by
    cases s with
    | inl i =>
      have hm : M.endpoint x ∈ (P i).vertexSet ∩ M.vertices :=
        ⟨hx, grid43_endpoint_mem_vertices M x⟩
      rw [hExterior.2.2.1 i] at hm
      change M.endpoint x = M.endpoint (m i).1 ∨ M.endpoint x = M.endpoint (m i).2 at hm
      rcases hm with hm | hm
      · exact Or.inl (grid43_endpoint_injective M hm)
      · exact Or.inr (grid43_endpoint_injective M hm)
    | inr i => exact hQend i x hx
  have hjoints (i : Fin 6) (x : Grid43End) (hx : M.endpoint x ∈ (R i).vertexSet) :
      x = O.vertex i ∨ x = O.vertex (cycleNext 6 (by decide) i) := by
    have hx' : M.endpoint x ∈ (raw (O.piece i)).vertexSet := by
      rw [← (hR i).2.2.2.1]
      exact hx
    have he := hpieces_end (O.piece i) x hx'
    have ho := O.incidence i
    cases hr : O.reverse i with
    | false =>
      simp only [hr, Bool.false_eq_true, if_false] at ho
      have ha := congrArg Prod.fst ho
      have hb := congrArg Prod.snd ho
      rcases he with he | he
      · exact Or.inl (he.trans ha)
      · exact Or.inr (he.trans hb)
    | true =>
      simp only [hr, if_true] at ho
      have ha := congrArg Prod.fst ho
      have hb := congrArg Prod.snd ho
      rcases he with he | he
      · exact Or.inr (he.trans hb)
      · exact Or.inl (he.trans ha)
  have hsharedP (i : Fin 3) (v : G.Vertex) (hp : v ∈ (P i).vertexSet)
      (hg : v ∈ M.vertices) : ∃ x : Grid43End, v = M.endpoint x := by
    have hx : v ∈ (P i).vertexSet ∩ M.vertices := ⟨hp, hg⟩
    rw [hExterior.2.2.1 i] at hx
    change v = M.endpoint (m i).1 ∨ v = M.endpoint (m i).2 at hx
    rcases hx with hx | hx
    · exact ⟨(m i).1, hx⟩
    · exact ⟨(m i).2, hx⟩
  have hshared_piece (s t : Fin 3 ⊕ Fin 3) (hst : s ≠ t) (v : G.Vertex)
      (hs : v ∈ (raw s).vertexSet) (ht : v ∈ (raw t).vertexSet) :
      ∃ x : Grid43End, v = M.endpoint x := by
    cases s with
    | inl a =>
      cases t with
      | inl b =>
        have hab : a ≠ b := by intro h; apply hst; simpa [h]
        exact (Set.disjoint_left.mp (hExterior.2.2.2.2 a b hab) hs ht).elim
      | inr b => exact hsharedP a v hs (hQgrid b ht)
    | inr a =>
      cases t with
      | inl b => exact hsharedP b v ht (hQgrid a hs)
      | inr b =>
        have hab : a ≠ b := by intro h; apply hst; simpa [h]
        exact (Set.disjoint_left.mp (hdisjoint a b hab) hs ht).elim
  have hdisj_piece (s t : Fin 3 ⊕ Fin 3) (hst : s ≠ t) :
      Disjoint (raw s).edgeSet (raw t).edgeSet := by
    cases s with
    | inl a =>
      cases t with
      | inl b =>
        have hab : a ≠ b := by intro h; apply hst; simpa [h]
        exact grid43_path_edges_disjoint _ _ (hExterior.2.2.2.2 a b hab)
      | inr b =>
        apply Set.disjoint_left.mpr
        intro e he he'
        exact Set.disjoint_left.mp (hExterior.2.2.2.1 a) he (hQedges b he')
    | inr a =>
      cases t with
      | inl b =>
        apply Set.disjoint_left.mpr
        intro e he he'
        exact Set.disjoint_left.mp (hExterior.2.2.2.1 b) he' (hQedges a he)
      | inr b =>
        have hab : a ≠ b := by intro h; apply hst; simpa [h]
        exact grid43_path_edges_disjoint _ _ (hdisjoint a b hab)
  have hnext (i : Fin 6) : cycleNext 6 (by decide) i ≠ i := by
    fin_cases i <;> decide
  let F : GraphPathCycleFamily G 6 :=
    { k_ge_two := by decide
      joint := fun i => M.endpoint (O.vertex i)
      joint_injective := (grid43_endpoint_injective M).comp O.vertex.injective
      path := R
      path_positive := by
        intro i
        apply grid43_path_length_pos
        rw [(hR i).1, (hR i).2.1]
        intro he
        apply hnext i
        exact (O.vertex.injective ((grid43_endpoint_injective M) he)).symm
      path_start := fun i => (hR i).1
      path_finish := fun i => (hR i).2.1
      only_endpoint_joints := by
        intro i j hj
        rcases hjoints i (O.vertex j) hj with h | h
        · exact Or.inl (O.vertex.injective h)
        · exact Or.inr (O.vertex.injective h)
      path_intersections := by
        intro i j hij v hi hj
        have hpij : O.piece i ≠ O.piece j := fun he => hij (O.piece.injective he)
        have hi' : v ∈ (raw (O.piece i)).vertexSet := by
          rw [← (hR i).2.2.2.1]; exact hi
        have hj' : v ∈ (raw (O.piece j)).vertexSet := by
          rw [← (hR j).2.2.2.1]; exact hj
        obtain ⟨x, hx⟩ := hshared_piece (O.piece i) (O.piece j) hpij v hi' hj'
        let t := O.vertex.symm x
        have heq : v = M.endpoint (O.vertex t) := by simpa [t] using hx
        refine ⟨t, heq, ?_, ?_⟩
        · have ht : M.endpoint (O.vertex t) ∈ (R i).vertexSet := by rwa [← heq]
          rcases hjoints i (O.vertex t) ht with h | h
          · exact Or.inl (O.vertex.injective h)
          · exact Or.inr (O.vertex.injective h)
        · have ht : M.endpoint (O.vertex t) ∈ (R j).vertexSet := by rwa [← heq]
          rcases hjoints j (O.vertex t) ht with h | h
          · exact Or.inl (O.vertex.injective h)
          · exact Or.inr (O.vertex.injective h)
      path_edges_disjoint := by
        intro i j hij
        rw [(hR i).2.2.2.2, (hR j).2.2.2.2]
        exact hdisj_piece _ _ (fun he => hij (O.piece.injective he)) }
  refine ⟨F, ?_, ?_, ?_⟩
  · ext e
    constructor
    · rintro ⟨i, hi⟩
      have hi' : e ∈ (raw (O.piece i)).edgeSet := by
        rw [← (hR i).2.2.2.2]; exact hi
      cases hs : O.piece i with
      | inl a => exact Or.inl ⟨a, by simpa [raw, hs] using hi'⟩
      | inr a =>
        right
        refine ⟨a, ?_⟩
        rw [← (hsupport a).2]
        change e ∈ (Q a).edgeSet
        simpa only [raw, hs, Sum.elim_inr] using hi'
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · refine ⟨O.piece.symm (Sum.inl a), ?_⟩
        rw [(hR _).2.2.2.2]
        simpa [raw] using ha
      · refine ⟨O.piece.symm (Sum.inr a), ?_⟩
        rw [(hR _).2.2.2.2]
        simp only [Equiv.apply_symm_apply, Sum.elim_inr]
        change e ∈ (Q a).edgeSet
        rw [(hsupport a).2]
        exact ha
  · intro i hi
    have hi' : M.forbidden ∈ (raw (O.piece i)).vertexSet := by
      rw [← (hR i).2.2.2.1]; exact hi
    cases hs : O.piece i with
    | inl a => exact hPavoid a (by simpa [raw, hs] using hi')
    | inr a => exact havoid a (by simpa [raw, hs] using hi')
  · intro i v hv
    refine ⟨O.piece.symm (Sum.inl i), ?_⟩
    rw [(hR _).2.2.2.1]
    simpa [raw] using hv

/-- Assemble the six real disjoint path pieces along their alternating
endpoint cycle. This finite graph-splicing obligation remains explicit; the
A/B/C path lift and matching enumeration are already genuine proved inputs. -/
theorem grid43_alternating_path_family_of_ordering {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (m : Grid43Matching) (P : Fin 3 → GraphPath G)
    (hExterior : Grid43ExteriorLinkage M m P) (choice : Fin 3)
    (hchoice : Grid43NoCommonPair m (grid43MatchingChoice choice))
    (Q : Fin 3 → GraphPath G)
    (hends : ∀ i, (Q i).start = M.endpoint ((grid43MatchingChoice choice i).1) ∧
      (Q i).finish = M.endpoint ((grid43MatchingChoice choice i).2))
    (hsupport : ∀ i, (Q i).vertexSet = M.routeVertices (grid43ChoiceRoutes choice i) ∧
      (Q i).edgeSet = M.routeEdges (grid43ChoiceRoutes choice i))
    (havoid : ∀ i, M.forbidden ∉ (Q i).vertexSet)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet)
    (horder : Grid43CycleOrdering m (grid43MatchingChoice choice)) :
    ∃ F : GraphPathCycleFamily G 6,
      {e | ∃ i, e ∈ (F.path i).edgeSet} =
        {e | (∃ i, e ∈ (P i).edgeSet) ∨
          (∃ i, e ∈ M.routeEdges (grid43ChoiceRoutes choice i))} ∧
      (∀ i, M.forbidden ∉ (F.path i).vertexSet) ∧
      (∀ i, (P i).vertexSet ⊆ {v | ∃ j, v ∈ (F.path j).vertexSet}) := by
  apply grid43_family_from_endpoint_control M m P hExterior choice Q hends hsupport havoid hdisjoint horder
  intro i x hx
  apply grid43_endpoint_mem_route_ends M choice i x
  rwa [← (hsupport i).1]

/-- The finite endpoint-cycle ordering and the physical path-family producer
are separately instantiated, so their proofs can proceed independently. -/
theorem grid43_alternating_path_family {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (m : Grid43Matching) (P : Fin 3 → GraphPath G)
    (hExterior : Grid43ExteriorLinkage M m P) (choice : Fin 3)
    (hchoice : Grid43NoCommonPair m (grid43MatchingChoice choice))
    (Q : Fin 3 → GraphPath G)
    (hends : ∀ i, (Q i).start = M.endpoint ((grid43MatchingChoice choice i).1) ∧
      (Q i).finish = M.endpoint ((grid43MatchingChoice choice i).2))
    (hsupport : ∀ i, (Q i).vertexSet = M.routeVertices (grid43ChoiceRoutes choice i) ∧
      (Q i).edgeSet = M.routeEdges (grid43ChoiceRoutes choice i))
    (havoid : ∀ i, M.forbidden ∉ (Q i).vertexSet)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet) :
    ∃ F : GraphPathCycleFamily G 6,
      {e | ∃ i, e ∈ (F.path i).edgeSet} =
        {e | (∃ i, e ∈ (P i).edgeSet) ∨
          (∃ i, e ∈ M.routeEdges (grid43ChoiceRoutes choice i))} ∧
      (∀ i, M.forbidden ∉ (F.path i).vertexSet) ∧
      (∀ i, (P i).vertexSet ⊆ {v | ∃ j, v ∈ (F.path j).vertexSet}) := by
  obtain ⟨O⟩ := grid43_matching_cycle_order m (grid43MatchingChoice choice)
    hExterior.1.1 (grid43_choice_perfect choice) hchoice
  exact grid43_alternating_path_family_of_ordering M m P hExterior choice hchoice
    Q hends hsupport havoid hdisjoint O

/-- Actual six-piece family→simple cycle construction. The finite alternating
matching-order producer is separated from the generic path-cycle assembly. -/
theorem grid43_alternating_cycle_splice {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (m : Grid43Matching) (P : Fin 3 → GraphPath G)
    (hExterior : Grid43ExteriorLinkage M m P) (choice : Fin 3)
    (hchoice : Grid43NoCommonPair m (grid43MatchingChoice choice))
    (Q : Fin 3 → GraphPath G)
    (hends : ∀ i, (Q i).start = M.endpoint ((grid43MatchingChoice choice i).1) ∧
      (Q i).finish = M.endpoint ((grid43MatchingChoice choice i).2))
    (hsupport : ∀ i, (Q i).vertexSet = M.routeVertices (grid43ChoiceRoutes choice i) ∧
      (Q i).edgeSet = M.routeEdges (grid43ChoiceRoutes choice i))
    (havoid : ∀ i, M.forbidden ∉ (Q i).vertexSet)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet) :
    ∃ S : GraphCycle G,
      S.edgeSet = {e | (∃ i, e ∈ (P i).edgeSet) ∨
        (∃ i, e ∈ M.routeEdges (grid43ChoiceRoutes choice i))} ∧
      M.forbidden ∉ S.vertexSet ∧ (∀ i, (P i).vertexSet ⊆ S.vertexSet) := by
  obtain ⟨F, hFedges, hFavoid, hFexternal⟩ :=
    grid43_alternating_path_family M m P hExterior choice hchoice Q hends hsupport havoid hdisjoint
  obtain ⟨S, hSvertices, hSedges⟩ := graphCycle_of_path_cycle_family F
  refine ⟨S, hSedges.trans hFedges, ?_, ?_⟩
  · intro hbad
    rw [hSvertices] at hbad
    obtain ⟨i, hi⟩ := hbad
    exact hFavoid i hi
  · intro i v hv
    rw [hSvertices]
    exact hFexternal i hv

/-- Actual combination of finite matching enumeration, true subdivision path
lifts and the explicit remaining alternating-cycle assembly child. -/
theorem grid43_splice_exterior {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (m : Grid43Matching) (P : Fin 3 → GraphPath G)
    (hExterior : Grid43ExteriorLinkage M m P) :
    ∃ (choice : Fin 3) (S : GraphCycle G),
      Grid43NoCommonPair m (grid43MatchingChoice choice) ∧
      S.edgeSet = {e | (∃ i, e ∈ (P i).edgeSet) ∨
        (∃ i, e ∈ M.routeEdges (grid43ChoiceRoutes choice i))} ∧
      M.forbidden ∉ S.vertexSet ∧ (∀ i, (P i).vertexSet ⊆ S.vertexSet) := by
  obtain ⟨choice, hchoice⟩ := grid43_matching_enumeration m hExterior.1
  obtain ⟨Q, hends, hsupport, havoid, hdisjoint⟩ := grid43_abc_lift M choice
  obtain ⟨S, hS⟩ := grid43_alternating_cycle_splice M m P hExterior choice hchoice
    Q hends hsupport havoid hdisjoint
  exact ⟨choice, S, hchoice, hS⟩

end Q23.Repair

#print axioms Q23.Repair.grid43_splice_exterior
