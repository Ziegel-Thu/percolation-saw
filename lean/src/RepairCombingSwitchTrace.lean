import RepairCombingSwitchData

namespace Q23.Repair.CombingSwitch

open Set

private theorem zero_path_vertex_eq {G : FiniteMultigraph} (p : GraphPath G)
    (hz : p.length = 0) (v : G.Vertex) (hv : v ∈ p.vertexSet) : v = p.start := by
  obtain ⟨j, rfl⟩ := hv
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  rw [hj]
  rfl

private theorem zero_path_no_edge {G : FiniteMultigraph} (p : GraphPath G)
    (hz : p.length = 0) (e : G.Edge) (he : e ∈ p.edgeSet) : False := by
  obtain ⟨j, _⟩ := he
  have := j.isLt
  omega

/-- Every quotient incidence has a genuine original vertex in its branch and
edge-route, even when the branch consists of only one vertex. -/
theorem route_touches_branch {G H : FiniteMultigraph} (M : PathExpansion G H)
    (f : H.Edge) (x : H.Vertex) (hx : H.IncidentAt f x) :
    ((M.branchPath x).vertexSet ∩ (M.route f).vertexSet).Nonempty := by
  rcases hx with hs | hd
  · rcases M.route_incidence f with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨(M.route f).start, by simpa only [hs] using h, ⟨0, rfl⟩⟩
    · exact ⟨(M.route f).finish, by simpa only [hs] using h, ⟨Fin.last _, rfl⟩⟩
  · rcases M.route_incidence f with ⟨_, h⟩ | ⟨h, _⟩
    · exact ⟨(M.route f).finish, by simpa only [hd] using h, ⟨Fin.last _, rfl⟩⟩
    · exact ⟨(M.route f).start, by simpa only [hd] using h, ⟨0, rfl⟩⟩

/-- A singleton branch visited by a quotient cycle is already represented in
one of that cycle's edge-routes.  This retains isolated geometric contacts. -/
theorem zero_branch_vertex_on_route {G H : FiniteMultigraph} (M : PathExpansion G H)
    (Q : GraphCycle H) (x : H.Vertex) (hx : x ∈ Q.vertexSet)
    (hz : (M.branchPath x).length = 0) (v : G.Vertex)
    (hv : v ∈ (M.branchPath x).vertexSet) :
    ∃ f ∈ Q.edgeSet, v ∈ (M.route f).vertexSet := by
  obtain ⟨i, rfl⟩ := hx
  have hi : H.IncidentAt (Q.edge i) (Q.vertex i) := by
    rcases Q.incidence i with ⟨hs, _⟩ | ⟨_, hd⟩
    · exact Or.inl hs
    · exact Or.inr hd
  obtain ⟨w, hw, hwr⟩ := route_touches_branch M (Q.edge i) (Q.vertex i) hi
  have heq : v = w :=
    (zero_path_vertex_eq _ hz v hv).trans (zero_path_vertex_eq _ hz w hw).symm
  exact ⟨Q.edge i, ⟨i, rfl⟩, by simpa only [heq] using hwr⟩

private theorem pathImage_mono {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) (L : GraphCycle G)
    (hv : p.vertexSet ⊆ L.vertexSet) (he : p.edgeSet ⊆ L.edgeSet) :
    d.pathImage p ⊆ d.cycleImage L := by
  rintro z (⟨v, hp, rfl⟩ | hp)
  · exact Or.inl ⟨v, hv hp, rfl⟩
  · obtain ⟨e, h⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hep, hz⟩ := Set.mem_iUnion.mp h
    exact Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he hep, hz⟩⟩)

/-- Lifting changes the drawing only along nontrivial branch paths.  Outside
those paths the ENTIRE cycle image equals the union of selected edge-routes,
including every vertex, rather than only the drawn edge interiors. -/
theorem lift_trace_eq {G H : FiniteMultigraph} (M : PathExpansion G H)
    (d : LocalDrawing G) (Q : GraphCycle H) (L : GraphCycle G)
    (hL : LiftSupport M Q L) (U : Set Plane)
    (hlocal : ∀ x, (M.branchPath x).length = 0 ∨
      Disjoint (d.pathImage (M.branchPath x)) U) :
    d.cycleImage L ∩ U = M.edgeTrace d Q.edgeSet ∩ U := by
  ext z
  constructor
  · rintro ⟨hz, hzU⟩
    refine ⟨?_, hzU⟩
    rcases hz with ⟨v, hv, rfl⟩ | hz
    · rcases hL.vertices_supported hv with hb | hr
      · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hb
        obtain ⟨hxQ, hvb⟩ := Set.mem_iUnion.mp hx
        rcases hlocal x with hzero | hdis
        · obtain ⟨f, hfQ, hvf⟩ := zero_branch_vertex_on_route M Q x hxQ hzero v hvb
          exact Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr
            ⟨hfQ, Or.inl ⟨v, hvf, rfl⟩⟩⟩
        · exact (Set.disjoint_left.mp hdis (Or.inl ⟨v, hvb, rfl⟩) hzU).elim
      · obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hr
        obtain ⟨hfQ, hvf⟩ := Set.mem_iUnion.mp hf
        exact Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr
          ⟨hfQ, Or.inl ⟨v, hvf, rfl⟩⟩⟩
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hz
      obtain ⟨heL, hze⟩ := Set.mem_iUnion.mp he
      rcases hL.edges_supported heL with hb | hr
      · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hb
        obtain ⟨_hxQ, heb⟩ := Set.mem_iUnion.mp hx
        rcases hlocal x with hzero | hdis
        · exact (zero_path_no_edge _ hzero e heb).elim
        · have hzb : z ∈ d.pathImage (M.branchPath x) :=
            Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heb, hze⟩⟩)
          exact (Set.disjoint_left.mp hdis hzb hzU).elim
      · obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hr
        obtain ⟨hfQ, hef⟩ := Set.mem_iUnion.mp hf
        exact Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr
          ⟨hfQ, Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨hef, hze⟩⟩)⟩⟩
  · rintro ⟨hz, hzU⟩
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hfQ, hzf⟩ := Set.mem_iUnion.mp hf
    exact ⟨pathImage_mono d (M.route f) L
      (hL.route_vertices f hfQ) (hL.route_edges f hfQ) hzf, hzU⟩

/-- The explicit A/B/C table has exactly one middle vertical column. -/
theorem middle_vertical_mem_choice (choice c : Fin 3) :
    (∃ i : Fin 3, Grid43Segment.vertical 1 c ∈ grid43ChoiceRoutes choice i) ↔
      c = survivingColumn choice := by
  fin_cases choice <;> fin_cases c <;>
    simp [grid43ChoiceRoutes, survivingColumn, Fin.exists_fin_succ]

theorem edgeTrace_union {G H : FiniteMultigraph} (M : PathExpansion G H)
    (d : LocalDrawing G) (E F : Set H.Edge) :
    M.edgeTrace d (E ∪ F) = M.edgeTrace d E ∪ M.edgeTrace d F := by
  ext z
  simp only [PathExpansion.edgeTrace, Set.mem_iUnion, Set.mem_union]
  aesop

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {T : Set G.Vertex}
variable {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}

/-- Expansion of the actual A/B/C edge lists has exactly the surviving rail
as its deep trace.  Only the elementary segment certificates are used. -/
theorem choice_edgeTrace (N : Normalization R T b hroom S selected)
    (choice : Fin 3) :
    N.model.edgeTrace A.drawing
        {e | ∃ i, e ∈ N.grid.routeEdges (grid43ChoiceRoutes choice i)} ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
    A.drawing.pathImage (R.rail (N.chosen (survivingColumn choice))) ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) := by
  ext z
  constructor
  · rintro ⟨hz, hzU⟩
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hz
    obtain ⟨⟨i, seg, hseg, hfseg⟩, hzf⟩ := Set.mem_iUnion.mp hf
    have htrace : z ∈ middleTrace R N.chosen b hroom seg := by
      rw [← N.segment_trace seg]
      exact ⟨Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hfseg, hzf⟩⟩, hzU⟩
    cases seg with
    | horizontal r c => exact htrace.elim
    | vertical r c =>
        by_cases hr : r = 1
        · subst r
          have hc := (middle_vertical_mem_choice choice c).mp ⟨i, hseg⟩
          simpa [middleTrace, hc] using htrace
        · have hempty : z ∈ (∅ : Set Plane) := by
            simpa only [middleTrace, if_neg hr] using htrace
          exact hempty.elim
  · intro hz
    obtain ⟨i, hi⟩ :=
      (middle_vertical_mem_choice choice (survivingColumn choice)).mpr rfl
    have htrace : z ∈ N.model.edgeTrace A.drawing
        (N.grid.segment (.vertical 1 (survivingColumn choice))).edgeSet ∩
        R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) := by
      rw [N.segment_trace]
      simpa [middleTrace] using hz
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp htrace.1
    obtain ⟨hfseg, hzf⟩ := Set.mem_iUnion.mp hf
    refine ⟨Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨?_, hzf⟩⟩, htrace.2⟩
    exact ⟨i, .vertical 1 (survivingColumn choice), hi, hfseg⟩

/-- Exact exterior and A/B/C edge support gives the new rail set, before
constructing any original-graph cycle. -/
theorem switch_edgeTrace (N : Normalization R T b hroom S selected)
    (choice : Fin 3) (Q : GraphCycle N.graph)
    (hEdges : Q.edgeSet = (N.source.edgeSet \ N.grid.edges) ∪
      {e | ∃ i, e ∈ N.grid.routeEdges (grid43ChoiceRoutes choice i)}) :
    N.model.edgeTrace A.drawing Q.edgeSet ∩
        R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
      (⋃ j ∈ afterSwitch selected N.chosen choice, A.drawing.pathImage (R.rail j)) ∩
        R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) := by
  rw [hEdges, edgeTrace_union, Set.union_inter_distrib_right,
    N.exterior_trace, choice_edgeTrace]
  ext z
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
    afterSwitch, Finset.mem_union, Finset.mem_singleton]
  aesop

/-- Protected terminals are singleton branches and every lifted cycle visits
each quotient branch on that cycle. -/
theorem lift_terminal_cycle (N : Normalization R T b hroom S selected)
    (Q : GraphCycle N.graph) (L : GraphCycle G)
    (hQ : TerminalCycle N.graph N.terminals Q) (hL : LiftSupport N.model Q L) :
    TerminalCycle G T L := by
  intro t ht
  obtain ⟨x, hx, hsingleton⟩ := N.terminal_forward t ht
  obtain ⟨v, hv, hvL⟩ := hL.visits_branches x (hQ hx)
  rw [hsingleton] at hv
  have hvt : v = t := Set.mem_singleton_iff.mp hv
  simpa only [hvt] using hvL

end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.zero_branch_vertex_on_route
#print axioms Q23.Repair.CombingSwitch.lift_trace_eq
#print axioms Q23.Repair.CombingSwitch.middle_vertical_mem_choice
#print axioms Q23.Repair.CombingSwitch.choice_edgeTrace
#print axioms Q23.Repair.CombingSwitch.switch_edgeTrace
#print axioms Q23.Repair.CombingSwitch.lift_terminal_cycle
