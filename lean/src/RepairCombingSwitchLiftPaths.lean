import RepairCombingSwitchData
import RepairPathOps

/-!
Finite path expansion for annular contact contraction.  The route-orientation,
interval, and path-cycle assembly arguments are generalized from the existing
disk normalization lift, with the disk/Jordan parameters removed.  The input
is only actual paths, their incidence, and their disjointness.
-/

namespace Q23.Repair.CombingSwitch
noncomputable section
open Set

def pathInside {G : FiniteMultigraph} (p : GraphPath G) (j : Fin (p.length + 1)) : Prop :=
  0 < j.val ∧ j.val < p.length

abbrev liftNext {H : FiniteMultigraph} (Q : GraphCycle H) (i : Fin Q.length) :=
  cycleNext Q.length (by have := Q.length_ge_two; omega) i

theorem liftNext_injective {H : FiniteMultigraph} (Q : GraphCycle H) :
    Function.Injective (liftNext Q) := by
  intro i j hij
  have h := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  have hk := Q.length_ge_two
  simp only [liftNext, cycleNext] at h
  by_cases hi' : i.val + 1 < Q.length <;>
    by_cases hj' : j.val + 1 < Q.length
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h
    apply Fin.ext; omega
  · have he : j.val + 1 = Q.length := by omega
    rw [Nat.mod_eq_of_lt hi', he, Nat.mod_self] at h
    omega
  · have he : i.val + 1 = Q.length := by omega
    rw [he, Nat.mod_self, Nat.mod_eq_of_lt hj'] at h
    omega
  · apply Fin.ext; omega

theorem liftNext_ne {H : FiniteMultigraph} (Q : GraphCycle H) (i : Fin Q.length) :
    liftNext Q i ≠ i := by
  intro hi
  have h := congrArg Fin.val hi
  have hk := Q.length_ge_two
  have hil := i.isLt
  simp only [liftNext, cycleNext] at h
  by_cases hh : i.val + 1 < Q.length
  · rw [Nat.mod_eq_of_lt hh] at h; omega
  · have he : i.val + 1 = Q.length := by omega
    rw [he, Nat.mod_self] at h; omega

variable {G H : FiniteMultigraph}

/-- The actual routes, oriented by the quotient cycle. No assembled G-cycle. -/
structure LiftRoutes (M : PathExpansion G H) (Q : GraphCycle H) where
  path : Fin Q.length → GraphPath G
  positive : ∀ i, 0 < (path i).length
  vertices : ∀ i, (path i).vertexSet = (M.route (Q.edge i)).vertexSet
  edges : ∀ i, (path i).edgeSet = (M.route (Q.edge i)).edgeSet
  start_mem : ∀ i, (path i).start ∈ (M.branchPath (Q.vertex i)).vertexSet
  finish_mem : ∀ i, (path i).finish ∈ (M.branchPath (Q.vertex (liftNext Q i))).vertexSet
  branch_contact : ∀ i x v, v ∈ (path i).vertexSet →
    v ∈ (M.branchPath x).vertexSet →
    (x = Q.vertex i ∧ v = (path i).start) ∨
      (x = Q.vertex (liftNext Q i) ∧ v = (path i).finish)
  route_contact : ∀ i j, i ≠ j → ∀ v,
    v ∈ (path i).vertexSet → v ∈ (path j).vertexSet →
    (v = (path i).start ∨ v = (path i).finish) ∧
      (v = (path j).start ∨ v = (path j).finish)

/-- Connectors may be zero length, but stay in the next branch path. -/
structure LiftConnectors (M : PathExpansion G H)
    (Q : GraphCycle H) (R : LiftRoutes M Q) where
  path : Fin Q.length → GraphPath G
  start_eq : ∀ i, (path i).start = (R.path i).finish
  finish_eq : ∀ i, (path i).finish = (R.path (liftNext Q i)).start
  vertices : ∀ i, (path i).vertexSet ⊆ (M.branchPath (Q.vertex (liftNext Q i))).vertexSet
  edges : ∀ i, (path i).edgeSet ⊆ (M.branchPath (Q.vertex (liftNext Q i))).edgeSet

/-- A route followed by its next-branch connector, with exact physical support. -/
structure LiftPieces (M : PathExpansion G H)
    (Q : GraphCycle H) (R : LiftRoutes M Q) (B : LiftConnectors M Q R) where
  path : Fin Q.length → GraphPath G
  positive : ∀ i, 0 < (path i).length
  start_eq : ∀ i, (path i).start = (R.path i).start
  finish_eq : ∀ i, (path i).finish = (R.path (liftNext Q i)).start
  vertices : ∀ i, (path i).vertexSet = (R.path i).vertexSet ∪ (B.path i).vertexSet
  edges : ∀ i, (path i).edgeSet = (R.path i).edgeSet ∪ (B.path i).edgeSet

end
end Q23.Repair.CombingSwitch

namespace Q23.Repair.CombingSwitch

/-- Restrict the vertex and physical edge sequences to an ordered interval.
The construction includes the degenerate interval, which has zero edges. -/
private theorem graphPath_interval {G : FiniteMultigraph} (p : GraphPath G)
    (i j : Fin (p.length + 1)) (hij : i.val ≤ j.val) :
    ∃ q : GraphPath G, q.length = j.val - i.val ∧
      q.start = p.vertex i ∧ q.finish = p.vertex j ∧
      q.vertexSet ⊆ p.vertexSet ∧ q.edgeSet ⊆ p.edgeSet := by
  let n := j.val - i.val
  let vi : Fin (n + 1) → Fin (p.length + 1) := fun k =>
    ⟨i.val + k.val, by have := k.isLt; have := j.isLt; dsimp [n] at *; omega⟩
  let ei : Fin n → Fin p.length := fun k =>
    ⟨i.val + k.val, by have := k.isLt; have := j.isLt; dsimp [n] at *; omega⟩
  have vinj : Function.Injective vi := by
    intro x y h
    apply Fin.ext
    have hh := congrArg Fin.val h
    dsimp [vi] at hh
    omega
  have vinc (k : Fin n) :
      G.Incident (p.edge (ei k)) (p.vertex (vi k.castSucc))
        (p.vertex (vi k.succ)) := by
    have h0 : vi k.castSucc = (ei k).castSucc := Fin.ext rfl
    have h1 : vi k.succ = (ei k).succ := Fin.ext (by simp [vi, ei]; omega)
    rw [h0, h1]
    exact p.incidence (ei k)
  let q : GraphPath G :=
    ⟨n, fun k => p.vertex (vi k), fun k => p.edge (ei k),
      p.vertex_injective.comp vinj, vinc⟩
  refine ⟨q, rfl, ?_, ?_, ?_, ?_⟩
  · change p.vertex (vi 0) = p.vertex i
    congr 1
  · change p.vertex (vi (Fin.last n)) = p.vertex j
    congr 1
    apply Fin.ext
    simp only [vi, Fin.val_last]
    dsimp [n]
    omega
  · rintro v ⟨k, rfl⟩
    exact ⟨vi k, rfl⟩
  · rintro e ⟨k, rfl⟩
    exact ⟨ei k, rfl⟩

/-- Actual subpath between any two vertices; equal endpoints give length zero.
Only inclusions are required, so reverse order is handled by true path reverse. -/
theorem branch_subpath_exists {G : FiniteMultigraph} (p : GraphPath G)
    (a b : G.Vertex) (ha : a ∈ p.vertexSet) (hb : b ∈ p.vertexSet) :
    ∃ q : GraphPath G, q.start = a ∧ q.finish = b ∧
      q.vertexSet ⊆ p.vertexSet ∧ q.edgeSet ⊆ p.edgeSet := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  by_cases hij : i.val ≤ j.val
  · obtain ⟨q, _, hs, hf, hv, he⟩ := graphPath_interval p i j hij
    exact ⟨q, hs.trans hi, hf.trans hj, hv, he⟩
  · have hji : j.val ≤ i.val := by omega
    obtain ⟨q, _, hs, hf, hv, he⟩ := graphPath_interval p j i hji
    obtain ⟨r, _, hrs, hrf, hrv, hre⟩ := graphPath_reverse_exists q
    refine ⟨r, hrs.trans (hf.trans hi), hrf.trans (hs.trans hj), ?_, ?_⟩
    · rw [hrv]; exact hv
    · rw [hre]; exact he
end Q23.Repair.CombingSwitch

namespace Q23.Repair.CombingSwitch

private theorem path_vertex_end_or_inside {G : FiniteMultigraph}
    (p : GraphPath G) (v : G.Vertex) (hv : v ∈ p.vertexSet) :
    v = p.start ∨ v = p.finish ∨
      ∃ j, pathInside p j ∧ p.vertex j = v := by
  obtain ⟨j, hj⟩ := hv
  by_cases hzero : j.val = 0
  · left
    have hjzero : j = 0 := Fin.ext (by simpa using hzero)
    simpa only [hjzero, GraphPath.start] using hj.symm
  · by_cases hlast : j.val = p.length
    · right; left
      have hjlast : j = Fin.last p.length := Fin.ext (by simpa using hlast)
      simpa only [hjlast, GraphPath.finish] using hj.symm
    · right; right
      refine ⟨j, ⟨?_, ?_⟩, hj⟩
      · omega
      · have := j.isLt
        omega

private theorem route_end_of_branch {G H : FiniteMultigraph}
    (M : PathExpansion G H) (f : H.Edge) (x : H.Vertex)
    (v : G.Vertex) (hv : v ∈ (M.route f).vertexSet)
    (hb : v ∈ (M.branchPath x).vertexSet) :
    v = (M.route f).start ∨ v = (M.route f).finish := by
  rcases path_vertex_end_or_inside (M.route f) v hv with h | h | ⟨j, hj, hjv⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hn := M.route_inner_avoids_branches f j hj.1 hj.2 x
    rw [hjv] at hn
    exact False.elim (hn hb)

private theorem route_end_of_route {G H : FiniteMultigraph}
    (M : PathExpansion G H) (f g : H.Edge) (hfg : f ≠ g)
    (v : G.Vertex) (hv : v ∈ (M.route f).vertexSet)
    (hg : v ∈ (M.route g).vertexSet) :
    v = (M.route f).start ∨ v = (M.route f).finish := by
  rcases path_vertex_end_or_inside (M.route f) v hv with h | h | ⟨j, hj, hjv⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hn := M.route_inner_avoids_routes f g hfg j hj.1 hj.2
    rw [hjv] at hn
    exact False.elim (hn hg)

private theorem branch_name_eq {G H : FiniteMultigraph}
    (M : PathExpansion G H) (x y : H.Vertex) (v : G.Vertex)
    (hx : v ∈ (M.branchPath x).vertexSet) (hy : v ∈ (M.branchPath y).vertexSet) :
    x = y := by
  by_contra hxy
  exact Set.disjoint_left.mp (M.branch_disjoint x y hxy) hx hy

/-- Orient one physical route by the incidence of the quotient edge. -/
private theorem orient_route {G H : FiniteMultigraph}
    (M : PathExpansion G H) (f : H.Edge) (u w : H.Vertex)
    (hinc : H.Incident f u w) :
    ∃ p : GraphPath G, p.length = (M.route f).length ∧
      p.vertexSet = (M.route f).vertexSet ∧ p.edgeSet = (M.route f).edgeSet ∧
      p.start ∈ (M.branchPath u).vertexSet ∧ p.finish ∈ (M.branchPath w).vertexSet ∧
      ((p.start = (M.route f).start ∧ p.finish = (M.route f).finish) ∨
       (p.start = (M.route f).finish ∧ p.finish = (M.route f).start)) := by
  have hm := M.route_incidence f
  have hends :
      ((M.route f).start ∈ (M.branchPath u).vertexSet ∧
       (M.route f).finish ∈ (M.branchPath w).vertexSet) ∨
      ((M.route f).start ∈ (M.branchPath w).vertexSet ∧
       (M.route f).finish ∈ (M.branchPath u).vertexSet) := by
    rcases hinc with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs, hd] at hm
      exact hm
    · rw [hs, hd] at hm
      exact hm.symm
  rcases hends with ⟨hs, hf⟩ | ⟨hs, hf⟩
  · exact ⟨M.route f, rfl, rfl, rfl, hs, hf, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨p, hl, hpstart, hpfinish, hpvertices, hpedges⟩ :=
      graphPath_reverse_exists (M.route f)
    refine ⟨p, hl, hpvertices, hpedges, ?_, ?_, Or.inr ⟨hpstart, hpfinish⟩⟩
    · rw [hpstart]; exact hf
    · rw [hpfinish]; exact hs

/-- Choose forward or genuinely reversed route by the actual incidence in Q,
then classify all branch contacts and contacts of distinct routes. -/
theorem lift_routes_exists {G H : FiniteMultigraph}
    (M : PathExpansion G H) (Q : GraphCycle H) :
    Nonempty (LiftRoutes M Q) := by
  classical
  have horient (i : Fin Q.length) :=
    orient_route M (Q.edge i) (Q.vertex i) (Q.vertex (liftNext Q i)) (Q.incidence i)
  choose p hlength hvertices hedges hstart hfinish hends using horient
  have htransport (i : Fin Q.length) (v : G.Vertex)
      (hv : v = (M.route (Q.edge i)).start ∨ v = (M.route (Q.edge i)).finish) :
      v = (p i).start ∨ v = (p i).finish := by
    rcases hends i with ⟨hs, hf⟩ | ⟨hs, hf⟩
    · rcases hv with hv | hv
      · exact Or.inl (hv.trans hs.symm)
      · exact Or.inr (hv.trans hf.symm)
    · rcases hv with hv | hv
      · exact Or.inr (hv.trans hf.symm)
      · exact Or.inl (hv.trans hs.symm)
  refine ⟨{ path := p
            positive := ?_
            vertices := hvertices
            edges := hedges
            start_mem := hstart
            finish_mem := hfinish
            branch_contact := ?_
            route_contact := ?_ }⟩
  · intro i
    rw [hlength i]
    exact M.route_positive (Q.edge i)
  · intro i x v hv hb
    have hv' : v ∈ (M.route (Q.edge i)).vertexSet := by
      rw [← hvertices i]; exact hv
    have hendpoint := htransport i v (route_end_of_branch M (Q.edge i) x v hv' hb)
    rcases hendpoint with hs | hf
    · left
      refine ⟨branch_name_eq M x (Q.vertex i) v hb ?_, hs⟩
      rw [hs]; exact hstart i
    · right
      refine ⟨branch_name_eq M x (Q.vertex (liftNext Q i)) v hb ?_, hf⟩
      rw [hf]; exact hfinish i
  · intro i j hij v hvi hvj
    have heij : Q.edge i ≠ Q.edge j := by
      intro he
      exact hij (Q.edge_injective he)
    have hvi' : v ∈ (M.route (Q.edge i)).vertexSet := by
      rw [← hvertices i]; exact hvi
    have hvj' : v ∈ (M.route (Q.edge j)).vertexSet := by
      rw [← hvertices j]; exact hvj
    exact ⟨htransport i v (route_end_of_route M _ _ heij v hvi' hvj'),
      htransport j v (route_end_of_route M _ _ heij.symm v hvj' hvi')⟩

end Q23.Repair.CombingSwitch

namespace Q23.Repair.CombingSwitch

open Set

/-- Local intersection verification only: joins are the oriented route starts;
actual routes/connectors/pieces are inputs, not any preexisting G-cycle. -/
theorem lift_pieces_family {G H : FiniteMultigraph}
    (M : PathExpansion G H) (Q : GraphCycle H)
    (R : LiftRoutes M Q) (B : LiftConnectors M Q R) (P : LiftPieces M Q R B) :
    ∃ F : GraphPathCycleFamily G Q.length,
      F.path = P.path ∧ F.joint = (fun i => (R.path i).start) := by
  classical
  have branch_index (a b : Fin Q.length) (v : G.Vertex)
      (ha : v ∈ (M.branchPath (Q.vertex a)).vertexSet)
      (hb : v ∈ (M.branchPath (Q.vertex b)).vertexSet) : a = b := by
    by_contra hab
    exact (Set.disjoint_left.mp (M.branch_disjoint _ _
      (fun he => hab (Q.vertex_injective he)))) ha hb
  have edge_src_mem (p : GraphPath G) (e : G.Edge) (he : e ∈ p.edgeSet) :
      G.src e ∈ p.vertexSet := by
    obtain ⟨k, rfl⟩ := he
    rcases p.incidence k with ⟨hs, _⟩ | ⟨hs, _⟩
    · exact ⟨k.castSucc, hs.symm⟩
    · exact ⟨k.succ, hs.symm⟩
  have route_connector (i j : Fin Q.length) (hij : i ≠ j) (v : G.Vertex)
      (hr : v ∈ (R.path i).vertexSet) (hb : v ∈ (B.path j).vertexSet) :
      ∃ t, v = (R.path t).start ∧ (t = i ∨ t = liftNext Q i) ∧
        (t = j ∨ t = liftNext Q j) := by
    rcases R.branch_contact i (Q.vertex (liftNext Q j)) v hr (B.vertices j hb) with
      ⟨hx, hv⟩ | ⟨hx, hv⟩
    · have he : liftNext Q j = i := Q.vertex_injective hx
      exact ⟨i, hv, Or.inl rfl, Or.inr he.symm⟩
    · have he : liftNext Q j = liftNext Q i := Q.vertex_injective hx
      exact (hij (liftNext_injective Q he).symm).elim
  refine ⟨{
    k_ge_two := Q.length_ge_two
    joint := fun i => (R.path i).start
    joint_injective := ?_
    path := P.path
    path_positive := P.positive
    path_start := P.start_eq
    path_finish := P.finish_eq
    only_endpoint_joints := ?_
    path_intersections := ?_
    path_edges_disjoint := ?_ }, rfl, rfl⟩
  · intro i j h
    change (R.path i).start = (R.path j).start at h
    apply branch_index i j (R.path i).start (R.start_mem i)
    rw [h]
    exact R.start_mem j
  · intro i j hj
    change (R.path j).start ∈ (P.path i).vertexSet at hj
    rw [P.vertices] at hj
    rcases hj with hr | hb
    · rcases R.branch_contact i (Q.vertex j) (R.path j).start hr (R.start_mem j) with
        ⟨hx, _⟩ | ⟨hx, _⟩
      · exact Or.inl (Q.vertex_injective hx)
      · exact Or.inr (Q.vertex_injective hx)
    · right
      exact branch_index j (liftNext Q i) (R.path j).start (R.start_mem j) (B.vertices i hb)
  · intro i j hij v hi hj
    change v ∈ (P.path i).vertexSet at hi
    change v ∈ (P.path j).vertexSet at hj
    rw [P.vertices] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · obtain ⟨hi', hj'⟩ := R.route_contact i j hij v hi hj
      rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
      · have ha : v ∈ (M.branchPath (Q.vertex i)).vertexSet := by rw [hi']; exact R.start_mem i
        have hb : v ∈ (M.branchPath (Q.vertex j)).vertexSet := by rw [hj']; exact R.start_mem j
        exact (hij (branch_index i j v ha hb)).elim
      · have ha : v ∈ (M.branchPath (Q.vertex i)).vertexSet := by rw [hi']; exact R.start_mem i
        have hb : v ∈ (M.branchPath (Q.vertex (liftNext Q j))).vertexSet := by rw [hj']; exact R.finish_mem j
        have he := branch_index i (liftNext Q j) v ha hb
        exact ⟨i, hi', Or.inl rfl, Or.inr he⟩
      · have ha : v ∈ (M.branchPath (Q.vertex (liftNext Q i))).vertexSet := by rw [hi']; exact R.finish_mem i
        have hb : v ∈ (M.branchPath (Q.vertex j)).vertexSet := by rw [hj']; exact R.start_mem j
        have he := branch_index (liftNext Q i) j v ha hb
        exact ⟨j, hj', Or.inr he.symm, Or.inl rfl⟩
      · have ha : v ∈ (M.branchPath (Q.vertex (liftNext Q i))).vertexSet := by rw [hi']; exact R.finish_mem i
        have hb : v ∈ (M.branchPath (Q.vertex (liftNext Q j))).vertexSet := by rw [hj']; exact R.finish_mem j
        exact (hij (liftNext_injective Q (branch_index _ _ v ha hb))).elim
    · exact route_connector i j hij v hi hj
    · obtain ⟨t, hv, htj, hti⟩ := route_connector j i hij.symm v hj hi
      exact ⟨t, hv, hti, htj⟩
    · have he := branch_index (liftNext Q i) (liftNext Q j) v (B.vertices i hi) (B.vertices j hj)
      exact (hij (liftNext_injective Q he)).elim
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro e hi hj
    change e ∈ (P.path i).edgeSet at hi
    change e ∈ (P.path j).edgeSet at hj
    rw [P.edges] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · rw [R.edges] at hi hj
      exact Set.disjoint_left.mp (M.route_edge_disjoint _ _
        (fun h => hij (Q.edge_injective h))) hi hj
    · rw [R.edges] at hi
      exact Set.disjoint_left.mp (M.branch_route_edge_disjoint _ _) (B.edges j hj) hi
    · rw [R.edges] at hj
      exact Set.disjoint_left.mp (M.branch_route_edge_disjoint _ _) (B.edges i hi) hj
    · have he := branch_index (liftNext Q i) (liftNext Q j) (G.src e)
        (B.vertices i (edge_src_mem (B.path i) e hi))
        (B.vertices j (edge_src_mem (B.path j) e hj))
      exact hij (liftNext_injective Q he)
end Q23.Repair.CombingSwitch

namespace Q23.Repair.CombingSwitch
noncomputable section
open Set

variable {G H : FiniteMultigraph}

theorem lift_connectors_exists (M : PathExpansion G H)
    (Q : GraphCycle H) (R : LiftRoutes M Q) : Nonempty (LiftConnectors M Q R) := by
  have h : ∀ i, ∃ p : GraphPath G,
      p.start = (R.path i).finish ∧ p.finish = (R.path (liftNext Q i)).start ∧
      p.vertexSet ⊆ (M.branchPath (Q.vertex (liftNext Q i))).vertexSet ∧
      p.edgeSet ⊆ (M.branchPath (Q.vertex (liftNext Q i))).edgeSet := by
    intro i
    exact branch_subpath_exists _ _ _ (R.finish_mem i) (R.start_mem (liftNext Q i))
  choose p hs hf hv he using h
  exact ⟨⟨p, hs, hf, hv, he⟩⟩

theorem lift_pieces_exists (M : PathExpansion G H)
    (Q : GraphCycle H) (R : LiftRoutes M Q) (B : LiftConnectors M Q R) :
    Nonempty (LiftPieces M Q R B) := by
  have hinter (i : Fin Q.length) :
      (R.path i).vertexSet ∩ (B.path i).vertexSet = {(R.path i).finish} := by
    ext v
    constructor
    · rintro ⟨hr, hb⟩
      rcases R.branch_contact i _ v hr (B.vertices i hb) with ⟨hx, _⟩ | ⟨_, hv⟩
      · exact (liftNext_ne Q i (Q.vertex_injective hx)).elim
      · exact hv
    · intro hv
      have heq : v = (R.path i).finish := hv
      subst v
      refine ⟨⟨Fin.last _, rfl⟩, ?_⟩
      exact ⟨0, B.start_eq i⟩
  have h : ∀ i, ∃ p : GraphPath G, p.length = (R.path i).length + (B.path i).length ∧
      p.start = (R.path i).start ∧ p.finish = (B.path i).finish ∧
      p.vertexSet = (R.path i).vertexSet ∪ (B.path i).vertexSet ∧
      p.edgeSet = (R.path i).edgeSet ∪ (B.path i).edgeSet := by
    intro i
    exact graphPath_concat_exists _ _ (B.start_eq i).symm (hinter i)
  choose p hl hs hf hv he using h
  refine ⟨⟨p, ?_, hs, ?_, hv, he⟩⟩
  · intro i
    rw [hl]
    have := R.positive i
    omega
  · intro i
    exact (hf i).trans (B.finish_eq i)

/-- Lift a simple quotient cycle through the actual disjoint branch paths.
Every selected edge-route is retained; only subpaths of visited branches may
be added.  This finite graph theorem contains no annular straightening premise. -/
theorem simple_cycle_lift (M : PathExpansion G H) (Q : GraphCycle H) :
    ∃ L : GraphCycle G, LiftSupport M Q L := by
  obtain ⟨R⟩ := lift_routes_exists M Q
  obtain ⟨B⟩ := lift_connectors_exists M Q R
  obtain ⟨P⟩ := lift_pieces_exists M Q R B
  obtain ⟨F, hFp, _⟩ := lift_pieces_family M Q R B P
  obtain ⟨L, hLv, hLe⟩ := graphCycle_of_path_cycle_family F
  refine ⟨L, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro f ⟨i, rfl⟩ v hv
    rw [hLv]
    refine ⟨i, ?_⟩
    rw [hFp, P.vertices, R.vertices]
    exact Or.inl hv
  · rintro f ⟨i, rfl⟩ e he
    rw [hLe]
    refine ⟨i, ?_⟩
    rw [hFp, P.edges, R.edges]
    exact Or.inl he
  · intro v hv
    rw [hLv] at hv
    obtain ⟨i, hi⟩ := hv
    rw [hFp, P.vertices] at hi
    rcases hi with hr | hb
    · apply Or.inr
      exact Set.mem_iUnion.mpr ⟨Q.edge i, Set.mem_iUnion.mpr
        ⟨⟨i, rfl⟩, by rwa [R.vertices] at hr⟩⟩
    · apply Or.inl
      exact Set.mem_iUnion.mpr ⟨Q.vertex (liftNext Q i),
        Set.mem_iUnion.mpr ⟨⟨_, rfl⟩, B.vertices i hb⟩⟩
  · intro e he
    rw [hLe] at he
    obtain ⟨i, hi⟩ := he
    rw [hFp, P.edges] at hi
    rcases hi with hr | hb
    · apply Or.inr
      exact Set.mem_iUnion.mpr ⟨Q.edge i, Set.mem_iUnion.mpr
        ⟨⟨i, rfl⟩, by rwa [R.edges] at hr⟩⟩
    · apply Or.inl
      exact Set.mem_iUnion.mpr ⟨Q.vertex (liftNext Q i),
        Set.mem_iUnion.mpr ⟨⟨_, rfl⟩, B.edges i hb⟩⟩
  · rintro x ⟨i, rfl⟩
    refine ⟨(R.path i).start, R.start_mem i, ?_⟩
    rw [hLv]
    refine ⟨i, ?_⟩
    rw [hFp, P.vertices]
    exact Or.inl ⟨0, rfl⟩

end
end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.simple_cycle_lift
