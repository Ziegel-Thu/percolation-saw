import RepairNormalizationLiftBuildData

namespace Q23.Repair.Normalization

open Set

/-- Local intersection verification only: joins are the oriented route starts;
actual routes/connectors/pieces are inputs, not any preexisting G-cycle. -/
theorem lift_pieces_family {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} {C : NestedJordanCycles D r} {S : GraphCycle G}
    (M : ZeroBranchRouteChecks (H := H) C S) (Q : GraphCycle H)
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
end Q23.Repair.Normalization
#print axioms Q23.Repair.Normalization.lift_pieces_family
