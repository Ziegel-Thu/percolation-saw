-- Adapted after paper §§2.1/3.2 review; source hash recorded in local/grid-reuse-01.sha256.
import RepairPlane
import RepairPathOps

/-!
# The four-by-three grid rerouting lemma

The grid is an actual subdivision of the 4-row, 3-column rectangular grid,
not an arbitrary predicate.  Every one of its seventeen elementary grid
edges is represented by a nonempty simple graph path; the paths meet only
at their common branch vertices.  The ambient graph need not be planar.

The endpoint matchings and routes are those of Lemma 2.2 of the paper,
pp. 4–5.  Row and column indices in the code are zero based.
-/

namespace Q23.Repair

/-- The twelve crossings of the four rows with the three columns. -/
abbrev Grid43Node := Fin 4 × Fin 3

/-- The eight horizontal and nine vertical elementary grid edges. -/
inductive Grid43Segment where
  | horizontal (row : Fin 4) (column : Fin 2)
  | vertical (row : Fin 3) (column : Fin 3)
  deriving DecidableEq

/-- Endpoints in the unsubdivided rectangular grid, ordered rightwards/downwards. -/
def Grid43Segment.first : Grid43Segment → Grid43Node
  | .horizontal r c => (r, c.castSucc)
  | .vertical r c => (r.castSucc, c)

def Grid43Segment.last : Grid43Segment → Grid43Node
  | .horizontal r c => (r, c.succ)
  | .vertical r c => (r.succ, c)

/-- A genuine graph subdivision of the rectangular grid.  Different segment
paths have disjoint edge sets, and any common vertex must be the branch vertex
corresponding to a common endpoint.  No other branch vertex may occur in a
segment interior.  Extra edges of the ambient graph are allowed. -/
structure Grid43Subdivision (G : FiniteMultigraph) where
  node : Grid43Node → Fin G.vertexCount
  node_injective : Function.Injective node
  segment : Grid43Segment → GraphPath G
  segment_positive : ∀ s, 0 < (segment s).length
  segment_start : ∀ s, (segment s).start = node s.first
  segment_finish : ∀ s, (segment s).finish = node s.last
  no_extra_branch : ∀ s n, node n ∈ (segment s).vertexSet →
    n = s.first ∨ n = s.last
  vertex_intersection : ∀ s t, s ≠ t → ∀ v,
    v ∈ (segment s).vertexSet → v ∈ (segment t).vertexSet →
      ∃ n, node n = v ∧ (n = s.first ∨ n = s.last) ∧
        (n = t.first ∨ n = t.last)
  edge_disjoint : ∀ s t, s ≠ t → Disjoint (segment s).edgeSet (segment t).edgeSet

namespace Grid43Subdivision

def vertices {G : FiniteMultigraph} (M : Grid43Subdivision G) : Set (Fin G.vertexCount) :=
  {v | ∃ s, v ∈ (M.segment s).vertexSet}

def edges {G : FiniteMultigraph} (M : Grid43Subdivision G) : Set (Fin G.edgeCount) :=
  {e | ∃ s, e ∈ (M.segment s).edgeSet}

/-- The union of all three complete column paths, as a vertex set. -/
def columnVertices {G : FiniteMultigraph} (M : Grid43Subdivision G) : Set (Fin G.vertexCount) :=
  {v | ∃ (r : Fin 3) (c : Fin 3), v ∈ (M.segment (.vertical r c)).vertexSet}

/-- The union of all three complete column paths, as an edge set. -/
def columnEdges {G : FiniteMultigraph} (M : Grid43Subdivision G) : Set (Fin G.edgeCount) :=
  {e | ∃ (r : Fin 3) (c : Fin 3), e ∈ (M.segment (.vertical r c)).edgeSet}

/-- The forbidden crossing, second row and second column. -/
def forbidden {G : FiniteMultigraph} (M : Grid43Subdivision G) : Fin G.vertexCount :=
  M.node (1, 1)

end Grid43Subdivision

/-- The six endpoints: column 0,1,2 and `false` = top, `true` = bottom. -/
abbrev Grid43End := Fin 3 × Bool

/-- A list of three unordered endpoint pairs, represented by ordered pairs. -/
abbrev Grid43Matching := Fin 3 → Grid43End × Grid43End

/-- The original matching V of the three vertical columns. -/
def grid43VerticalMatching : Grid43Matching :=
  ![((0, false), (0, true)), ((1, false), (1, true)), ((2, false), (2, true))]

/-- The three alternatives A, B, C in the paper. -/
def grid43MatchingA : Grid43Matching :=
  ![((0, false), (0, true)), ((1, false), (2, false)), ((1, true), (2, true))]

def grid43MatchingB : Grid43Matching :=
  ![((0, false), (2, true)), ((1, false), (2, false)), ((0, true), (1, true))]

def grid43MatchingC : Grid43Matching :=
  ![((2, false), (0, true)), ((0, false), (1, false)), ((1, true), (2, true))]

def grid43MatchingChoice : Fin 3 → Grid43Matching :=
  ![grid43MatchingA, grid43MatchingB, grid43MatchingC]

/-- All six endpoint occurrences appear exactly once. -/
def Grid43PerfectMatching (m : Grid43Matching) : Prop :=
  Function.Bijective (fun x : Fin 3 × Bool => if x.2 then (m x.1).2 else (m x.1).1)

/-- External matching from a single cycle: no pair has both ends in one column.
With three columns this is equivalent to having one pair between each pair of
columns.  In particular, no planarity restriction is imposed on the matching. -/
def Grid43ExternalMatching (m : Grid43Matching) : Prop :=
  Grid43PerfectMatching m ∧ ∀ i, (m i).1.1 ≠ (m i).2.1

/-- Two matchings have no edge in common, treating endpoint pairs as unordered. -/
def Grid43NoCommonPair (m n : Grid43Matching) : Prop :=
  ∀ i j, ¬ ((m i).1 = (n j).1 ∧ (m i).2 = (n j).2) ∧
          ¬ ((m i).1 = (n j).2 ∧ (m i).2 = (n j).1)

/-- The finite A/B/C enumeration for all, including nonplanar, exterior pairings. -/
theorem grid43_matching_enumeration (external : Grid43Matching)
    (hExternal : Grid43ExternalMatching external) :
    ∃ choice : Fin 3, Grid43NoCommonPair external (grid43MatchingChoice choice) := by
  classical
  let Pair (x y : Grid43End) : Prop :=
    ∃ i, ((external i).1 = x ∧ (external i).2 = y) ∨
      ((external i).1 = y ∧ (external i).2 = x)
  have pair_swap {x y : Grid43End} (h : Pair x y) : Pair y x := by
    rcases h with ⟨i, h | h⟩
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩
  have pair_unique {x y z : Grid43End} (p : Pair x y) (q : Pair x z) : y = z := by
    rcases p with ⟨i, hp | hp⟩ <;> rcases q with ⟨j, hq | hq⟩
    · have hij : i = j := congrArg Prod.fst (show (i, false) = (j, false) from by
        apply hExternal.1.1
        simpa using hp.1.trans hq.1.symm)
      subst j
      exact hp.2.symm.trans hq.2
    · have hbad : false = true := congrArg Prod.snd (show (i, false) = (j, true) from by
        apply hExternal.1.1
        simpa using hp.1.trans hq.2.symm)
      cases hbad
    · have hbad : true = false := congrArg Prod.snd (show (i, true) = (j, false) from by
        apply hExternal.1.1
        simpa using hp.2.trans hq.1.symm)
      cases hbad
    · have hij : i = j := congrArg Prod.fst (show (i, true) = (j, true) from by
        apply hExternal.1.1
        simpa using hp.2.trans hq.2.symm)
      subst j
      exact hp.1.symm.trans hq.1
  have pair_exists (x : Grid43End) : ∃ y, Pair x y := by
    obtain ⟨⟨i, s⟩, h⟩ := hExternal.1.2 x
    cases s with
    | false => exact ⟨(external i).2, i, Or.inl ⟨by simpa using h, rfl⟩⟩
    | true => exact ⟨(external i).1, i, Or.inr ⟨rfl, by simpa using h⟩⟩
  have pair_diff {x y : Grid43End} (h : Pair x y) : x.1 ≠ y.1 := by
    rcases h with ⟨i, h | h⟩
    · intro heq
      apply hExternal.2 i
      rw [h.1, h.2]
      exact heq
    · intro heq
      apply hExternal.2 i
      rw [h.1, h.2]
      exact heq.symm
  have no_common (n : Grid43Matching)
      (h : ∀ j, ¬ Pair (n j).1 (n j).2) : Grid43NoCommonPair external n := by
    intro i j
    constructor
    · intro hij
      exact h j ⟨i, Or.inl hij⟩
    · intro hij
      exact h j ⟨i, Or.inr hij⟩
  have not_both (hT : Pair (1, false) (2, false))
      (hU : Pair (1, true) (2, true)) : False := by
    obtain ⟨z, hz⟩ := pair_exists (0, false)
    have hd := pair_diff hz
    have h1 : z ≠ (1, false) := by
      intro h
      subst z
      have hc := pair_unique hT (pair_swap hz)
      simp at hc
    have h2 : z ≠ (2, false) := by
      intro h
      subst z
      have hc := pair_unique (pair_swap hT) (pair_swap hz)
      simp at hc
    have h3 : z ≠ (1, true) := by
      intro h
      subst z
      have hc := pair_unique hU (pair_swap hz)
      simp at hc
    have h4 : z ≠ (2, true) := by
      intro h
      subst z
      have hc := pair_unique (pair_swap hU) (pair_swap hz)
      simp at hc
    rcases z with ⟨col, side⟩
    fin_cases col <;> cases side
    · exact hd rfl
    · exact hd rfl
    · exact h1 rfl
    · exact h3 rfl
    · exact h2 rfl
    · exact h4 rfl
  by_cases hT : Pair (1, false) (2, false)
  · by_cases hU : Pair (1, true) (2, true)
    · exact (not_both hT hU).elim
    · have hZ : ¬ Pair (2, false) (0, true) := by
        intro h
        have hc := pair_unique (pair_swap hT) h
        simp at hc
      have hW : ¬ Pair (0, false) (1, false) := by
        intro h
        have hc := pair_unique hT (pair_swap h)
        simp at hc
      refine ⟨2, no_common _ ?_⟩
      intro j
      fin_cases j
      · exact hZ
      · exact hW
      · exact hU
  · by_cases hU : Pair (1, true) (2, true)
    · have hX : ¬ Pair (0, false) (2, true) := by
        intro h
        have hc := pair_unique (pair_swap hU) (pair_swap h)
        simp at hc
      have hY : ¬ Pair (0, true) (1, true) := by
        intro h
        have hc := pair_unique hU (pair_swap h)
        simp at hc
      refine ⟨1, no_common _ ?_⟩
      intro j
      fin_cases j
      · exact hX
      · exact hT
      · exact hY
    · have hV : ¬ Pair (0, false) (0, true) := by
        intro h
        exact pair_diff h rfl
      refine ⟨0, no_common _ ?_⟩
      intro j
      fin_cases j
      · exact hV
      · exact hT
      · exact hU

/-- The explicit elementary segments used by the three paths for A, B and C.
For B and C the long route goes through the third row, avoiding (row 2,col 2).
Segments are unoriented, since the ambient edges are undirected. -/
def grid43ChoiceRoutes : Fin 3 → Fin 3 → List Grid43Segment :=
  ![ ![ [.vertical 0 0, .vertical 1 0, .vertical 2 0],
          [.horizontal 0 1], [.horizontal 3 1] ],
     ![ [.vertical 0 0, .vertical 1 0, .horizontal 2 0,
          .horizontal 2 1, .vertical 2 2],
          [.horizontal 0 1], [.horizontal 3 0] ],
     ![ [.vertical 0 2, .vertical 1 2, .horizontal 2 1,
          .horizontal 2 0, .vertical 2 0],
          [.horizontal 0 0], [.horizontal 3 1] ] ]

namespace Grid43Subdivision

def endpoint {G : FiniteMultigraph} (M : Grid43Subdivision G) (x : Grid43End) :
    Fin G.vertexCount :=
  M.node (if x.2 then 3 else 0, x.1)

def routeVertices {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (route : List Grid43Segment) : Set (Fin G.vertexCount) :=
  {v | ∃ s, s ∈ route ∧ v ∈ (M.segment s).vertexSet}

def routeEdges {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (route : List Grid43Segment) : Set (Fin G.edgeCount) :=
  {e | ∃ s, s ∈ route ∧ e ∈ (M.segment s).edgeSet}

end Grid43Subdivision

/- Adapted finite path-lift implementation. Pending final splice/cut obligations are explicit below; no old scheduling is inherited. -/

/-- Branch vertices incident to the selected elementary segments. -/
private def grid43RouteBranchSupport (route : List Grid43Segment) : Set Grid43Node :=
  {n | ∃ s, s ∈ route ∧ (n = s.first ∨ n = s.last)}

/-- A simple oriented branch walk through exactly the listed segments.
Orientation is allowed to disagree with first/last (the C route uses this). -/
private def grid43RouteChain (route : List Grid43Segment) (a b : Grid43Node) : Prop :=
  ∃ walk : Fin (route.length + 1) → Grid43Node,
    Function.Injective walk ∧ walk 0 = a ∧ walk (Fin.last route.length) = b ∧
    ∀ k : Fin route.length,
      ((route.get k).first = walk k.castSucc ∧ (route.get k).last = walk k.succ) ∨
      ((route.get k).last = walk k.castSucc ∧ (route.get k).first = walk k.succ)

/-- exact vertex AND edge support under a list cons. -/
private theorem grid43_route_support_cons {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (s : Grid43Segment) (rest : List Grid43Segment) :
    M.routeVertices (s :: rest) = (M.segment s).vertexSet ∪ M.routeVertices rest ∧
    M.routeEdges (s :: rest) = (M.segment s).edgeSet ∪ M.routeEdges rest := by
  constructor
  · apply Set.ext
    intro x
    change (∃ a, a ∈ s :: rest ∧ x ∈ (M.segment a).vertexSet) ↔
      (x ∈ (M.segment s).vertexSet ∨ ∃ a, a ∈ rest ∧ x ∈ (M.segment a).vertexSet)
    simp [List.mem_cons, or_and_right, exists_or]
  · apply Set.ext
    intro x
    change (∃ a, a ∈ s :: rest ∧ x ∈ (M.segment a).edgeSet) ↔
      (x ∈ (M.segment s).edgeSet ∨ ∃ a, a ∈ rest ∧ x ∈ (M.segment a).edgeSet)
    simp [List.mem_cons, or_and_right, exists_or]

/-- no extra branch vertex occurs in the selected segment interiors. -/
private theorem grid43_node_mem_route_iff {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (route : List Grid43Segment) (n : Grid43Node) :
    M.node n ∈ M.routeVertices route ↔ n ∈ grid43RouteBranchSupport route := by
  constructor
  · rintro ⟨s, hs, hv⟩
    exact ⟨s, hs, M.no_extra_branch s n hv⟩
  · rintro ⟨s, hs, h | h⟩
    · subst n
      refine ⟨s, hs, ?_⟩
      change M.node s.first ∈ Set.range (M.segment s).vertex
      exact ⟨0, M.segment_start s⟩
    · subst n
      refine ⟨s, hs, ?_⟩
      change M.node s.last ∈ Set.range (M.segment s).vertex
      exact ⟨Fin.last _, M.segment_finish s⟩

/-- intersections of disjoint segment lists are only shared branches.
No ambient planarity or simplicity assumption is present. -/
private theorem grid43_route_intersection_subset {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (r t : List Grid43Segment)
    (hseg : ∀ s, s ∈ r → s ∉ t) :
    M.routeVertices r ∩ M.routeVertices t ⊆
      M.node '' (grid43RouteBranchSupport r ∩ grid43RouteBranchSupport t) := by
  intro v hv
  rcases hv with ⟨⟨s, hs, hsv⟩, ⟨u, hu, huv⟩⟩
  have hsu : s ≠ u := by
    intro h
    subst u
    exact hseg s hs hu
  obtain ⟨n, hnv, hns, hnu⟩ := M.vertex_intersection s u hsu v hsv huv
  exact ⟨n, ⟨⟨s, hs, hns⟩, ⟨u, hu, hnu⟩⟩, hnv⟩

/-- orient a real subdivided segment, preserving both exact supports. -/
private theorem grid43_oriented_segment {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (s : Grid43Segment) (a b : Grid43Node)
    (h : (s.first = a ∧ s.last = b) ∨ (s.last = a ∧ s.first = b)) :
    ∃ p : GraphPath G, p.start = M.node a ∧ p.finish = M.node b ∧
      p.vertexSet = (M.segment s).vertexSet ∧ p.edgeSet = (M.segment s).edgeSet := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨M.segment s, ?_, ?_, rfl, rfl⟩
    · simpa [ha] using M.segment_start s
    · simpa [hb] using M.segment_finish s
  · obtain ⟨p, _, hp0, hp1, hpv, hpe⟩ := graphPath_reverse_exists (M.segment s)
    refine ⟨p, ?_, ?_, hpv, hpe⟩
    · rw [hp0, M.segment_finish, ha]
    · rw [hp1, M.segment_start, hb]

/-- concatenate a simple branch chain through arbitrary subdivisions.
The producer must establish every join/intersection needed by PathOps. -/
private theorem grid43_chain_lift {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (route : List Grid43Segment) (a b : Grid43Node)
    (hne : route ≠ []) (hchain : grid43RouteChain route a b) :
    ∃ p : GraphPath G, p.start = M.node a ∧ p.finish = M.node b ∧
      p.vertexSet = M.routeVertices route ∧ p.edgeSet = M.routeEdges route := by
  classical
  induction route generalizing a b with
  | nil => exact (hne rfl).elim
  | cons s rest ih =>
    rcases hchain with ⟨w, winj, wa, wb, hw⟩
    let c : Grid43Node := w (Fin.succ (0 : Fin (rest.length + 1)))
    have hs0 : (s.first = w 0 ∧ s.last = c) ∨
        (s.last = w 0 ∧ s.first = c) := by
      simpa only [List.length_cons, List.get_cons_zero, Fin.castSucc_zero, c] using
        hw (0 : Fin (rest.length + 1))
    have hs_first : w 0 = s.first ∨ w 0 = s.last := by
      rcases hs0 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hs_branch (n : Grid43Node) (hn : n = s.first ∨ n = s.last) :
        n = w 0 ∨ n = c := by
      rcases hs0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hn with h | h
        · exact Or.inl (h.trans h1)
        · exact Or.inr (h.trans h2)
      · rcases hn with h | h
        · exact Or.inr (h.trans h2)
        · exact Or.inl (h.trans h1)
    obtain ⟨p, hp0, hp1, hpv, hpe⟩ := grid43_oriented_segment M s (w 0) c hs0
    by_cases hempty : rest = []
    · subst rest
      have hcb : c = b := by simpa [c] using wb
      refine ⟨p, hp0.trans (congrArg M.node wa), hp1.trans (congrArg M.node hcb), ?_, ?_⟩
      · rw [hpv]
        ext v
        simp [Grid43Subdivision.routeVertices]
        rfl
      · rw [hpe]
        ext e
        simp [Grid43Subdivision.routeEdges]
        rfl
    · have htail : grid43RouteChain rest c b := by
        refine ⟨fun i => w i.succ, ?_, ?_, ?_, ?_⟩
        · intro x y h
          exact Fin.succ_inj.mp (winj h)
        · rfl
        · simpa only [List.length_cons, Fin.succ_last] using wb
        · intro k
          simpa only [List.get_cons_succ', Fin.castSucc_succ] using hw k.succ
      obtain ⟨q, hq0, hq1, hqv, hqe⟩ := ih c b hempty htail
      have hzero : w 0 ∉ grid43RouteBranchSupport rest := by
        rintro ⟨t, ht, hnt⟩
        obtain ⟨k, hk⟩ := List.get_of_mem ht
        have hkt := hw k.succ
        rw [List.get_cons_succ', hk] at hkt
        have hnleft : w 0 ≠ w k.succ.castSucc := by
          intro h
          have hv := congrArg Fin.val (winj h)
          simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ] at hv
          omega
        have hnright : w 0 ≠ w k.succ.succ := by
          intro h
          have hv := congrArg Fin.val (winj h)
          simp only [Fin.val_zero, Fin.val_succ] at hv
          omega
        rcases hkt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hnt with h | h
        · exact hnleft (h.trans h1)
        · exact hnright (h.trans h2)
        · exact hnright (h.trans h2)
        · exact hnleft (h.trans h1)
      have hs_not : s ∉ rest := by
        intro h
        exact hzero ⟨s, h, hs_first⟩
      have hsep : ∀ t, t ∈ [s] → t ∉ rest := by
        intro t ht
        simp only [List.mem_singleton] at ht
        subst t
        exact hs_not
      have hj : p.finish = q.start := hp1.trans hq0.symm
      have hi : p.vertexSet ∩ q.vertexSet = {p.finish} := by
        ext v
        constructor
        · intro hv
          have hv' : v ∈ M.routeVertices [s] ∩ M.routeVertices rest := by
            constructor
            · exact ⟨s, by simp, hpv ▸ hv.1⟩
            · exact hqv ▸ hv.2
          obtain ⟨n, ⟨hnhead, hntail⟩, hn⟩ :=
            grid43_route_intersection_subset M [s] rest hsep hv'
          obtain ⟨t, ht, hnt⟩ := hnhead
          simp only [List.mem_singleton] at ht
          subst t
          rcases hs_branch n hnt with h | h
          · subst n
            exact (hzero hntail).elim
          · have : v = M.node c := hn.symm.trans (congrArg M.node h)
            simpa only [Set.mem_singleton_iff, hp1] using this
        · intro hv
          have hv' : v = p.finish := by simpa using hv
          subst v
          constructor
          · exact ⟨Fin.last p.length, rfl⟩
          · rw [hj]
            exact ⟨0, rfl⟩
      obtain ⟨r, _, hr0, hr1, hrv, hre⟩ := graphPath_concat_exists p q hj hi
      refine ⟨r, hr0.trans (hp0.trans (congrArg M.node wa)), hr1.trans hq1, ?_, ?_⟩
      · rw [hrv, hpv, hqv, (grid43_route_support_cons M s rest).1]
      · rw [hre, hpe, hqe, (grid43_route_support_cons M s rest).2]

/-- all nine explicit routes have the specified oriented ends. -/
private theorem grid43_choice_chain (choice i : Fin 3) :
    grid43ChoiceRoutes choice i ≠ [] ∧
    grid43RouteChain (grid43ChoiceRoutes choice i)
      (if (grid43MatchingChoice choice i).1.2 then 3 else 0,
        (grid43MatchingChoice choice i).1.1)
      (if (grid43MatchingChoice choice i).2.2 then 3 else 0,
        (grid43MatchingChoice choice i).2.1) := by
  fin_cases choice <;> fin_cases i
  all_goals constructor
  all_goals try decide
  · refine ⟨![(0, 0), (1, 0), (2, 0), (3, 0)], ?_⟩
    decide
  · refine ⟨![(0, 1), (0, 2)], ?_⟩
    decide
  · refine ⟨![(3, 1), (3, 2)], ?_⟩
    decide
  · refine ⟨![(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 2)], ?_⟩
    decide
  · refine ⟨![(0, 1), (0, 2)], ?_⟩
    decide
  · refine ⟨![(3, 0), (3, 1)], ?_⟩
    decide
  · refine ⟨![(0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (3, 0)], ?_⟩
    decide
  · refine ⟨![(0, 0), (0, 1)], ?_⟩
    decide
  · refine ⟨![(3, 1), (3, 2)], ?_⟩
    decide

/-- no selected segment has the forbidden branch as an endpoint. -/
private theorem grid43_choice_avoids (choice i : Fin 3) :
    (1, 1) ∉ grid43RouteBranchSupport (grid43ChoiceRoutes choice i) := by
  fin_cases choice <;> fin_cases i <;>
    simp [grid43RouteBranchSupport, grid43ChoiceRoutes,
      Grid43Segment.first, Grid43Segment.last]

/-- distinct routes have neither a common branch nor a segment. -/
private theorem grid43_choice_separated (choice i j : Fin 3) (hij : i ≠ j) :
    Disjoint (grid43RouteBranchSupport (grid43ChoiceRoutes choice i))
      (grid43RouteBranchSupport (grid43ChoiceRoutes choice j)) ∧
    (∀ s, s ∈ grid43ChoiceRoutes choice i → s ∉ grid43ChoiceRoutes choice j) := by
  fin_cases choice <;> fin_cases i <;> fin_cases j <;>
    simp_all [Set.disjoint_left, grid43RouteBranchSupport, grid43ChoiceRoutes,
      Grid43Segment.first, Grid43Segment.last]
  all_goals
    intro a b
    fin_cases a <;> fin_cases b <;> simp_all

/-- The three explicitly described abstract-grid routes lift through every
subdivision to mutually vertex-disjoint simple graph paths. -/
theorem grid43_abc_lift {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (choice : Fin 3) :
    ∃ P : Fin 3 → GraphPath G,
      (∀ i, (P i).start = M.endpoint ((grid43MatchingChoice choice i).1) ∧
            (P i).finish = M.endpoint ((grid43MatchingChoice choice i).2)) ∧
      (∀ i, (P i).vertexSet = M.routeVertices (grid43ChoiceRoutes choice i) ∧
            (P i).edgeSet = M.routeEdges (grid43ChoiceRoutes choice i)) ∧
      (∀ i, M.forbidden ∉ (P i).vertexSet) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  classical
  have hex : ∀ i : Fin 3, ∃ p : GraphPath G,
      p.start = M.endpoint ((grid43MatchingChoice choice i).1) ∧
      p.finish = M.endpoint ((grid43MatchingChoice choice i).2) ∧
      p.vertexSet = M.routeVertices (grid43ChoiceRoutes choice i) ∧
      p.edgeSet = M.routeEdges (grid43ChoiceRoutes choice i) := by
    intro i
    obtain ⟨hne, hchain⟩ := grid43_choice_chain choice i
    simpa only [Grid43Subdivision.endpoint] using
      (grid43_chain_lift M (grid43ChoiceRoutes choice i) _ _ hne hchain)
  choose P hstart hfinish hvertices hedges using hex
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hstart i, hfinish i⟩
  · intro i
    exact ⟨hvertices i, hedges i⟩
  · intro i
    rw [hvertices i]
    change M.node (1, 1) ∉ M.routeVertices (grid43ChoiceRoutes choice i)
    intro h
    exact grid43_choice_avoids choice i
      ((grid43_node_mem_route_iff M (grid43ChoiceRoutes choice i) (1, 1)).mp h)
  · intro i j hij
    rw [hvertices i, hvertices j]
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    have hsep := grid43_choice_separated choice i j hij
    have hv := grid43_route_intersection_subset M (grid43ChoiceRoutes choice i)
      (grid43ChoiceRoutes choice j) hsep.2 ⟨hvi, hvj⟩
    obtain ⟨n, hn, _⟩ := hv
    exact (Set.disjoint_left.mp hsep.1) hn.1 hn.2

/-- Three exterior paths realizing a perfect matching of the six ends.  Their
only grid vertices are their own endpoints; all their edges lie outside the
grid, and the paths are pairwise vertex-disjoint. -/
def Grid43ExteriorLinkage {G : FiniteMultigraph} (M : Grid43Subdivision G)
    (m : Grid43Matching) (P : Fin 3 → GraphPath G) : Prop :=
  Grid43ExternalMatching m ∧
  (∀ i, (P i).start = M.endpoint (m i).1 ∧
        (P i).finish = M.endpoint (m i).2) ∧
  (∀ i, (P i).vertexSet ∩ M.vertices = {M.endpoint (m i).1, M.endpoint (m i).2}) ∧
  (∀ i, Disjoint (P i).edgeSet M.edges) ∧
  (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet)

end Q23.Repair

#print axioms Q23.Repair.grid43_matching_enumeration
#print axioms Q23.Repair.grid43_abc_lift
