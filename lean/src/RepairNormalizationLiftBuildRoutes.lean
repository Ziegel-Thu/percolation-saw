import RepairNormalizationLiftBuildData

namespace Q23.Repair.Normalization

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

private theorem route_end_of_branch {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} {C : NestedJordanCycles D r} {S : GraphCycle G}
    (M : ZeroBranchRouteChecks (H := H) C S) (f : H.Edge) (x : H.Vertex)
    (v : G.Vertex) (hv : v ∈ (M.route f).vertexSet)
    (hb : v ∈ (M.branchPath x).vertexSet) :
    v = (M.route f).start ∨ v = (M.route f).finish := by
  rcases path_vertex_end_or_inside (M.route f) v hv with h | h | ⟨j, hj, hjv⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hn := M.route_inner_avoids_branches f j hj x
    rw [hjv] at hn
    exact False.elim (hn hb)

private theorem route_end_of_route {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} {C : NestedJordanCycles D r} {S : GraphCycle G}
    (M : ZeroBranchRouteChecks (H := H) C S) (f g : H.Edge) (hfg : f ≠ g)
    (v : G.Vertex) (hv : v ∈ (M.route f).vertexSet)
    (hg : v ∈ (M.route g).vertexSet) :
    v = (M.route f).start ∨ v = (M.route f).finish := by
  rcases path_vertex_end_or_inside (M.route f) v hv with h | h | ⟨j, hj, hjv⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hn := M.route_inner_avoids_routes f g hfg j hj
    rw [hjv] at hn
    exact False.elim (hn hg)

private theorem branch_name_eq {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} {C : NestedJordanCycles D r} {S : GraphCycle G}
    (M : ZeroBranchRouteChecks (H := H) C S) (x y : H.Vertex) (v : G.Vertex)
    (hx : v ∈ (M.branchPath x).vertexSet) (hy : v ∈ (M.branchPath y).vertexSet) :
    x = y := by
  by_contra hxy
  exact Set.disjoint_left.mp (M.branch_disjoint x y hxy) hx hy

/-- Orient one physical route by the incidence of the quotient edge. -/
private theorem orient_route {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} {C : NestedJordanCycles D r} {S : GraphCycle G}
    (M : ZeroBranchRouteChecks (H := H) C S) (f : H.Edge) (u w : H.Vertex)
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
theorem lift_routes_exists {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} {C : NestedJordanCycles D r} {S : GraphCycle G}
    (M : ZeroBranchRouteChecks (H := H) C S) (Q : GraphCycle H) :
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
    exact M.route_nonempty (Q.edge i)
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

end Q23.Repair.Normalization
#print axioms Q23.Repair.Normalization.lift_routes_exists
