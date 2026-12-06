import RepairNormalizationCharge
import RepairCycleExchange
import RepairNormalizationNoLoops
import RepairNormalizationLift
import RepairNormalizationLiftSupport
import RepairDiskTopology
import RepairNormalizationBoundarySides
import RepairNormalizationPathClosure
import RepairNormalizationCycleArcs
import RepairZeroReductionBoundaryGeometry

namespace Q23.Repair

/-- Construct the actual physical partition and cyclic orders, then
realize the computed quotient by the marked ambient collar, exact branch
collapse, and protected-point homeomorphism. -/
private theorem computed_zero_cost_geometry {G : FiniteMultigraph} (D : LocalDiskEmbedding G)
    (T : Set G.Vertex) (r : ℕ) (C : NestedJordanCycles D r) (S : GraphCycle G)
    (v : G.Vertex) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet) :
    ∃ (P : Normalization.PhysicalPiecePartition C S) (A : Normalization.SpanningSeams P)
      (K : ∀ i : Fin r, Normalization.CircleOrderCertificate P i),
      Nonempty (Normalization.ComputedQuotientDrawing P A K v hvS) := by
  obtain ⟨P⟩ := Normalization.physical_piece_partition_of_reduction_inputs
    T v hT hTout hr hvinside hS hvS
  obtain ⟨A⟩ := Normalization.spanning_seams_of_reduction_inputs (P := P)
    T v hT hTout hr hvinside hS hvS
  let K (i : Fin r) := Classical.choice
    (Normalization.circle_orders_of_reduction_inputs P T v hT hTout hr hvinside hS hvS i)
  exact ⟨P,A,K,Normalization.computed_zero_reduction_ambient_drawing P A K v hvS hr hvinside⟩

/-- The real restriction/contact-contraction/circle-suppression geometry must
produce this strongly linked data. No simple/unique/cost-bound goal is a field.
This is retained by the repair middle layer for stage-by-stage decomposition. -/
theorem local_zero_cost_reduction {G : FiniteMultigraph} (D : LocalDiskEmbedding G)
    (T : Set G.Vertex) (r : ℕ) (C : NestedJordanCycles D r) (S : GraphCycle G)
    (v : G.Vertex) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet) :
    Nonempty (LocalZeroCostReduction D T r C S v) := by
  exact Normalization.local_zero_cost_reduction_of_some_computed_drawing
    T v hTout hr hvinside hS.1 hvS (computed_zero_cost_geometry D T r C S v hT hTout hr hvinside hS hvS)

/-- Spanning, size, and actual terminal positions are derived from real branch
paths, physical image equations and protected singleton correspondence. -/
theorem normalization_basic_facts {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {r : ℕ} {C : NestedJordanCycles D r} {S : GraphCycle G}
    {v : G.Vertex} (R : LocalZeroCostReduction D T r C S v) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk) :
    R.graph.vertexCount ≤ G.vertexCount ∧ R.cycle.vertexSet = Set.univ ∧
      TerminalCycle R.graph R.terminals R.cycle ∧ R.terminals.Nonempty ∧
      (∀ t ∈ R.terminals, R.disk.drawing.vertexPoint t ∉ R.disk.disk.closedDisk) := by
  classical
  have hspan : R.cycle.vertexSet = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    apply (R.images.S_vertices x).mpr
    have hx : (R.model.branchPath x).start ∈ (R.model.branchPath x).vertexSet := ⟨0, rfl⟩
    exact ⟨(R.model.branchPath x).start, R.model.branch_in_S x hx, hx⟩
  have hsize : R.graph.vertexCount ≤ G.vertexCount := by
    letI : Fintype R.graph.Vertex := inferInstanceAs (Fintype (Fin R.graph.vertexCount))
    letI : Fintype G.Vertex := inferInstanceAs (Fintype (Fin G.vertexCount))
    let f : R.graph.Vertex → G.Vertex := fun x => (R.model.branchPath x).start
    have hf : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hx : f x ∈ (R.model.branchPath x).vertexSet := ⟨0, rfl⟩
      have hy : f x ∈ (R.model.branchPath y).vertexSet := by rw [hxy]; exact ⟨0, rfl⟩
      exact Set.disjoint_left.mp (R.model.branch_disjoint x y hne) hx hy
    have hc := Fintype.card_le_of_injective f hf
    change Fintype.card (Fin R.graph.vertexCount) ≤ Fintype.card (Fin G.vertexCount) at hc
    simpa only [Fintype.card_fin] using hc
  have hterm : TerminalCycle R.graph R.terminals R.cycle := by
    intro t _ht
    rw [hspan]
    exact Set.mem_univ t
  have hT' : R.terminals.Nonempty := by
    obtain ⟨t, ht⟩ := hT
    obtain ⟨x, hx, _⟩ := R.preserve.terminal_forward t ht
    exact ⟨x, hx⟩
  refine ⟨hsize, hspan, hterm, hT', ?_⟩
  intro x hx
  obtain ⟨t, ht, hxt⟩ := R.preserve.terminal_backward x hx
  obtain ⟨y, _hy, hyt, hpos⟩ := R.preserve.terminal_forward t ht
  have hxy : x = y := by
    by_contra hne
    have hxmem : t ∈ (R.model.branchPath x).vertexSet := by rw [hxt]; simp
    have hymem : t ∈ (R.model.branchPath y).vertexSet := by rw [hyt]; simp
    exact Set.disjoint_left.mp (R.model.branch_disjoint x y hne) hxmem hymem
  subst x
  intro hin
  apply hTout t ht
  have hp : R.disk.drawing.vertexPoint y ∈ D.disk.closedDisk := by
    simpa only [R.preserve.disk_unchanged] using hin
  rwa [hpos] at hp

/-- Actual quotient-cycle lifting along physical routes and branch subpaths.
The output is a TRUE original terminal cycle with pointwise positive support;
no numeric cost inequality or uniqueness is assumed here. Middle-layer stages
must establish the real branch connectors, cyclic assembly and terminal transfer. -/
theorem normalization_lift_terminal_support {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {r : ℕ} {C : NestedJordanCycles D r} {S : GraphCycle G}
    {v : G.Vertex} (R : LocalZeroCostReduction D T r C S v)
    (P : Normalization.PositiveOrigins C S R.cycle R.model)
    (Q : GraphCycle R.graph) (hQ : TerminalCycle R.graph R.terminals Q) :
    ∃ L : GraphCycle G, TerminalCycle G T L ∧
      {e | e ∈ L.edgeSet ∧ e ∉ Normalization.circleEdges C} ⊆
        P.origin '' {f : {f : R.graph.Edge // f ∈ R.cycle.edgeSet} | f.val ∈ Q.edgeSet} := by
  obtain ⟨L, _hroutes, haccount, hmeet⟩ := Normalization.simple_cycle_lift C S R.model Q
  have hterminal : TerminalCycle G T L := by
    intro t ht
    obtain ⟨x, hx, hbranch, _hposition⟩ := R.preserve.terminal_forward t ht
    have hnonempty := Set.nonempty_iff_ne_empty.mpr (hmeet x (hQ hx))
    obtain ⟨u, hu⟩ := hnonempty
    have hut : u = t := by simpa only [hbranch, Set.mem_singleton_iff] using hu.1
    simpa only [hut] using hu.2
  exact ⟨L, hterminal,
    Normalization.positive_support_of_route_branch_accounting C S R.cycle Q L R.model P haccount⟩

/-- An unordered physical edge can occur only once in a simple cycle of
length at least three, even if the ambient graph has parallel edges. -/
private theorem cycle_parallel_eq_of_length_three {H : FiniteMultigraph}
    (S : GraphCycle H) (hn : 3 ≤ S.length)
    (e f : H.Edge) (he : e ∈ S.edgeSet) (hf : f ∈ S.edgeSet)
    (h : H.Incident e (H.src f) (H.dst f)) : e = f := by
  obtain ⟨i,rfl⟩ := he
  obtain ⟨j,rfl⟩ := hf
  let next := cycleNext S.length (by omega)
  have hi : H.Incident (S.edge i) (S.vertex i) (S.vertex (next i)) := S.incidence i
  have hj : H.Incident (S.edge j) (S.vertex j) (S.vertex (next j)) := S.incidence j
  have hmatch : i = j ∨ (i = next j ∧ next i = j) := by
    unfold FiniteMultigraph.Incident at hi hj h
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rcases h with h|h <;>
      rcases hi with ⟨h1,h2⟩ <;> rcases hj with ⟨h3,h4⟩ <;>
      rcases h with ⟨h5,h6⟩ <;> simp only [h1,h2,h3,h4] at h5 h6 <;>
      first
      | exact Or.inl (S.vertex_injective h5)
      | exact Or.inl (S.vertex_injective h6)
      | exact Or.inr ⟨S.vertex_injective h5,S.vertex_injective h6⟩
      | exact Or.inr ⟨S.vertex_injective h6,S.vertex_injective h5⟩
  rcases hmatch with h | ⟨h₁,h₂⟩
  · rw [h]
  · exfalso
    have hnext : next (next i) = i := by rw [h₂,← h₁]
    have hv := congrArg Fin.val hnext
    change (((i.val+1)%S.length+1)%S.length) = i.val at hv
    rw [Nat.mod_add_mod] at hv
    have hiLt := i.isLt
    by_cases hlt : i.val+2 < S.length
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have hh : i.val+1+1 = S.length + (i.val+2-S.length) := by omega
      rw [hh,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at hv
      omega

private theorem normalized_vertex_away_from_inner_circle
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G} {v : G.Vertex}
    (R : LocalZeroCostReduction D T r C S v) (i : Fin r) (hi : i.val = 0) :
    R.preserve.vImage ∉ (R.circles.circle i).cycle.vertexSet := by
  intro hv
  let J := R.circles.circle i
  have hb : R.disk.drawing.vertexPoint R.preserve.vImage ∈ J.disk.boundary := by
    rw [← J.image_eq_boundary]
    exact Or.inl ⟨R.preserve.vImage,hv,rfl⟩
  rw [J.disk.boundary_eq_closed_sdiff_open] at hb
  exact hb.2 (R.preserve.v_innermost i hi)

private theorem normalized_spanning_cycle_length_ge_three
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G} {v : G.Vertex}
    (R : LocalZeroCostReduction D T r C S v) (hr : 0 < r)
    (hunique : UniqueSpanningCycle R.graph R.terminals R.cycle) :
    3 ≤ R.cycle.length := by
  let i : Fin r := ⟨0,hr⟩
  let J := (R.circles.circle i).cycle
  let u := J.vertex ⟨0,by have := J.length_ge_two; omega⟩
  let w := J.vertex ⟨1,by have := J.length_ge_two; omega⟩
  have hu : u ∈ J.vertexSet := ⟨_,rfl⟩
  have hw : w ∈ J.vertexSet := ⟨_,rfl⟩
  have huw : u ≠ w := by
    intro h
    have hh := congrArg Fin.val (J.vertex_injective h)
    change (0 : ℕ) = 1 at hh
    omega
  have hv := normalized_vertex_away_from_inner_circle R i rfl
  have hspan (x : R.graph.Vertex) : x ∈ R.cycle.vertexSet := by
    rw [hunique.2.1]
    trivial
  obtain ⟨a,ha⟩ := hspan u
  obtain ⟨b,hb⟩ := hspan w
  obtain ⟨c,hc⟩ := hspan R.preserve.vImage
  have hab : a.val ≠ b.val := by
    intro h
    exact huw (ha.symm.trans ((congrArg R.cycle.vertex (Fin.ext h)).trans hb))
  have hac : a.val ≠ c.val := by
    intro h
    exact hv (hc.symm ▸ (Fin.ext h ▸ ha : R.cycle.vertex c = u).symm ▸ hu)
  have hbc : b.val ≠ c.val := by
    intro h
    exact hv (hc.symm ▸ (Fin.ext h ▸ hb : R.cycle.vertex c = w).symm ▸ hw)
  have ha' := a.isLt
  have hb' := b.isLt
  have hc' := c.isLt
  omega

private theorem normalized_image_circle_length_ge_three_of_sides
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G} {v : G.Vertex}
    (R : LocalZeroCostReduction D T r C S v) (hr : 0 < r)
    (hT : T.Nonempty) (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hunique : UniqueSpanningCycle R.graph R.terminals R.cycle)
    (i : Fin r)
    (hside : ∀ P : GraphPath R.graph,
      (∀ x ∈ P.vertexSet, x ≠ P.start → x ≠ P.finish →
        R.disk.drawing.vertexPoint x ∉ (R.circles.circle i).disk.boundary) →
      (∃ x ∈ P.vertexSet, x ≠ P.start ∧ x ≠ P.finish ∧
        R.disk.drawing.vertexPoint x ∈ (R.circles.circle i).disk.openDisk) →
      ∀ x ∈ P.vertexSet, x ≠ P.start → x ≠ P.finish →
        R.disk.drawing.vertexPoint x ∈ (R.circles.circle i).disk.openDisk) :
    3 ≤ (R.circles.circle i).cycle.length := by
  let J := R.circles.circle i
  let d := R.disk.drawing
  let p₀ := R.preserve.vImage
  have hge := J.cycle.length_ge_two
  by_contra! hlen
  change J.cycle.length < 3 at hlen
  have ht2 : J.cycle.length = 2 := by omega
  let k₀ : Fin J.cycle.length := ⟨0,by omega⟩
  let k₁ : Fin J.cycle.length := ⟨1,by omega⟩
  let u := J.cycle.vertex k₀
  let w := J.cycle.vertex k₁
  have huw : u ≠ w := by
    intro h
    have hh := congrArg Fin.val (J.cycle.vertex_injective h)
    change (0 : ℕ) = 1 at hh
    omega
  have hverts : ∀ x, x ∈ J.cycle.vertexSet → x = u ∨ x = w := by
    rintro x ⟨k,rfl⟩
    have hk := k.isLt
    have h : k.val = 0 ∨ k.val = 1 := by omega
    rcases h with h|h
    · exact Or.inl (congrArg J.cycle.vertex (Fin.ext h))
    · exact Or.inr (congrArg J.cycle.vertex (Fin.ext h))
  have huJ : u ∈ J.cycle.vertexSet := ⟨k₀,rfl⟩
  have hwJ : w ∈ J.cycle.vertexSet := ⟨k₁,rfl⟩
  have hub := (J.mem_boundary_iff_vertex u).mpr huJ
  have hwb := (J.mem_boundary_iff_vertex w).mpr hwJ
  have hopenClosed (A : JordanDisk) : A.openDisk ⊆ A.closedDisk := by
    rintro y ⟨z,_,rfl⟩
    exact ⟨z,rfl⟩
  have hp₀ : d.vertexPoint p₀ ∈ J.disk.openDisk := by
    by_cases hi : i.val = 0
    · exact R.preserve.v_innermost i hi
    · let j : Fin r := ⟨0,hr⟩
      exact R.circles.nesting j i (by change 0 < i.val; omega)
        (hopenClosed _ (R.preserve.v_innermost j rfl))
  have hp₀u : p₀ ≠ u := by
    intro he
    rw [J.disk.boundary_eq_closed_sdiff_open,← he] at hub
    exact hub.2 hp₀
  have hp₀w : p₀ ≠ w := by
    intro he
    rw [J.disk.boundary_eq_closed_sdiff_open,← he] at hwb
    exact hwb.2 hp₀
  have hspan (x : R.graph.Vertex) : x ∈ R.cycle.vertexSet := by
    rw [hunique.2.1]; trivial
  obtain ⟨P,Q,hsP,hfP,hsQ,hfQ,hp,hq,hpE,hqE,hCover,_⟩ :=
    graphCycle_two_complementary_paths R.cycle u w (hspan u) (hspan w) huw
  have hterm := (normalization_basic_facts R hT hTout).2.2.2.2
  let e₀ := J.cycle.edge k₀
  have he₀ : e₀ ∉ R.cycle.edgeSet := by
    intro he
    obtain ⟨g,_,hg,_,hr⟩ := (R.images.S_edges e₀).mp he
    have hgroute : g ∈ (R.model.route e₀).edgeSet := by rw [hr]; rfl
    have hgC := R.images.circle_routes_forward i e₀ ⟨k₀,rfl⟩ hgroute
    exact hg (Set.mem_iUnion.mpr ⟨i,hgC⟩)
  have he₀inc : R.graph.Incident e₀ u w := by
    have hh := J.cycle.incidence k₀
    have hk : cycleNext J.cycle.length (by omega) k₀ = k₁ := by
      apply Fin.ext
      change (0+1)%J.cycle.length = 1
      rw [ht2]
    rw [hk] at hh
    exact hh
  have impossible (I O : GraphPath R.graph) (hPos : 0 < O.length)
      (hsI : I.start = u ∨ I.start = w) (hfI : I.finish = u ∨ I.finish = w)
      (hEndsI : ∀ x, x ≠ I.start → x ≠ I.finish → x ≠ u ∧ x ≠ w)
      (hEnd : R.graph.Incident e₀ O.finish O.start)
      (hCover : I.vertexSet ∪ O.vertexSet = R.cycle.vertexSet)
      (hO : O.edgeSet ⊆ R.cycle.edgeSet) (hIn : p₀ ∈ I.vertexSet) : False := by
    have hi₀ : p₀ ≠ I.start := by rcases hsI with h|h <;> rw [h] <;> assumption
    have hf₀ : p₀ ≠ I.finish := by rcases hfI with h|h <;> rw [h] <;> assumption
    have hBoundary : ∀ x ∈ I.vertexSet, x ≠ I.start → x ≠ I.finish →
        d.vertexPoint x ∉ J.disk.boundary := by
      intro x hx hx₁ hx₂ hz
      have hr := hEndsI x hx₁ hx₂
      rcases hverts x ((J.mem_boundary_iff_vertex x).mp hz) with he|he
      · exact hr.1 he
      · exact hr.2 he
    have hI := hside I hBoundary ⟨p₀,hIn,hi₀,hf₀,hp₀⟩
    have hAllIn : ∀ x ∈ I.vertexSet, d.vertexPoint x ∈ J.disk.closedDisk := by
      intro x hx
      by_cases hx₁ : x = I.start
      · rcases hsI with h|h
        · exact hx₁.symm ▸ h.symm ▸ (J.disk.boundary_eq_closed_sdiff_open ▸ hub).1
        · exact hx₁.symm ▸ h.symm ▸ (J.disk.boundary_eq_closed_sdiff_open ▸ hwb).1
      by_cases hx₂ : x = I.finish
      · rcases hfI with h|h
        · exact hx₂.symm ▸ h.symm ▸ (J.disk.boundary_eq_closed_sdiff_open ▸ hub).1
        · exact hx₂.symm ▸ h.symm ▸ (J.disk.boundary_eq_closed_sdiff_open ▸ hwb).1
      · exact hopenClosed _ (hI x hx hx₁ hx₂)
    obtain ⟨L,hLv,hLe⟩ := graphCycle_of_path_and_edge O hPos e₀ hEnd (fun h => he₀ (hO h))
    have hLT : TerminalCycle R.graph R.terminals L := by
      intro t htx
      rw [hLv]
      have htS := hunique.1 htx
      rw [← hCover] at htS
      rcases htS with he|he
      · exact (hterm t htx (R.circles.disks_in_disk i (hAllIn t he))).elim
      · exact he
    apply he₀
    rw [← hunique.2.2 L hLT,hLe]
    exact Set.mem_insert _ _
  have hX := hspan p₀
  rw [← hCover] at hX
  rcases hX with h | h
  · apply impossible P Q hq (.inl hsP) (.inr hfP) _ _ hCover hqE h
    · intro x h₁ h₂
      exact ⟨fun h => h₁ (h.trans hsP.symm),fun h => h₂ (h.trans hfP.symm)⟩
    · rw [hfQ,hsQ]
      exact he₀inc
  · rw [Set.union_comm] at hCover
    apply impossible Q P hp (.inr hsQ) (.inl hfQ) _ _ hCover hpE h
    · intro x h₁ h₂
      exact ⟨fun h => h₂ (h.trans hfQ.symm),fun h => h₁ (h.trans hsQ.symm)⟩
    · rw [hfP,hsP]
      rcases he₀inc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inr ⟨h₁,h₂⟩
      · exact Or.inl ⟨h₁,h₂⟩

#print axioms normalized_image_circle_length_ge_three_of_sides
/-- Geometric part only: a two-edge image circle is excluded by replacing
the exterior complementary arc of the spanning cycle by a zero edge. -/
private theorem normalized_image_circle_length_ge_three
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex} {r : ℕ}
    {C : NestedJordanCycles D r} {S : GraphCycle G} {v : G.Vertex}
    (R : LocalZeroCostReduction D T r C S v) (hr : 0 < r)
    (hT : T.Nonempty) (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hunique : UniqueSpanningCycle R.graph R.terminals R.cycle)
    (i : Fin r) : 3 ≤ (R.circles.circle i).cycle.length := by
  apply normalized_image_circle_length_ge_three_of_sides R hr hT hTout hunique i
  intro P hP hinside x hx hx₁ hx₂
  obtain ⟨w,hw,hws,hwf,hwIn⟩ := hinside
  obtain ⟨j,rfl⟩ := hw
  obtain ⟨k,rfl⟩ := hx
  have endpoints (m : Fin (P.length+1)) (hm₀ : 0 < m.val) (hm₁ : m.val < P.length) :
      P.vertex m ≠ P.start ∧ P.vertex m ≠ P.finish := by
    constructor
    · intro h
      have hh := congrArg Fin.val (P.vertex_injective h)
      change m.val = 0 at hh
      omega
    · intro h
      have hh := congrArg Fin.val (P.vertex_injective h)
      change m.val = P.length at hh
      omega
  have bounds (m : Fin (P.length+1)) (h₀ : P.vertex m ≠ P.start) (h₁ : P.vertex m ≠ P.finish) :
      0 < m.val ∧ m.val < P.length := by
    constructor
    · by_contra! hz
      exact h₀ (congrArg P.vertex (Fin.ext (by change m.val = 0; omega)))
    · by_contra! hz
      exact h₁ (congrArg P.vertex (Fin.ext (by change m.val = P.length; have := m.isLt; omega)))
  have hb := bounds j hws hwf
  have hb' := bounds k hx₁ hx₂
  exact (R.disk.circle_inside_iff_interior_path_indices (R.circles.circle i)
    (R.circles.disks_in_disk i) P
    (fun m hm₀ hm₁ => hP (P.vertex m) ⟨m,rfl⟩ (endpoints m hm₀ hm₁).1
      (endpoints m hm₀ hm₁).2) j k hb.1 hb.2 hb'.1 hb'.2).mp hwIn

#print axioms cycle_parallel_eq_of_length_three
#print axioms normalized_spanning_cycle_length_ge_three

/-- Same positive/zero-class parallel cases: actual normalized circle images,
strict vertex separation and the true length≥3 geometric exclusions are still
repair-owned obligations, not an added simplicity premise on the original graph. -/
theorem normalization_same_class_parallel_eq {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {r : ℕ} {C : NestedJordanCycles D r} {S : GraphCycle G}
    {v : G.Vertex} (R : LocalZeroCostReduction D T r C S v) (hr : 0 < r)
    (hT : T.Nonempty) (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hunique : UniqueSpanningCycle R.graph R.terminals R.cycle)
    (e f : R.graph.Edge) (hparallel : R.graph.Incident e (R.graph.src f) (R.graph.dst f))
    (hclass : e ∈ R.cycle.edgeSet ↔ f ∈ R.cycle.edgeSet) : e = f := by
  by_cases he : e ∈ R.cycle.edgeSet
  · exact cycle_parallel_eq_of_length_three R.cycle
      (normalized_spanning_cycle_length_ge_three R hr hunique) e f he (hclass.mp he) hparallel
  · have hf : f ∉ R.cycle.edgeSet := fun h => he (hclass.mpr h)
    obtain h | ⟨i,hi⟩ := R.images.no_extra_edges e
    · exact (he h).elim
    obtain h | ⟨j,hj⟩ := R.images.no_extra_edges f
    · exact (hf h).elim
    have endpoint (Q : GraphCycle R.graph) (g : R.graph.Edge)
        (hg : g ∈ Q.edgeSet) : R.graph.src g ∈ Q.vertexSet ∧ R.graph.dst g ∈ Q.vertexSet := by
      obtain ⟨k,rfl⟩ := hg
      rcases Q.incidence k with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact ⟨⟨k,h₁.symm⟩,⟨_,h₂.symm⟩⟩
      · exact ⟨⟨_,h₁.symm⟩,⟨k,h₂.symm⟩⟩
    have hsi : R.graph.src f ∈ (R.circles.circle i).cycle.vertexSet := by
      rcases hparallel with ⟨h₁,_⟩ | ⟨_,h₂⟩
      · exact h₁ ▸ (endpoint _ _ hi).1
      · exact h₂ ▸ (endpoint _ _ hi).2
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (R.circles.vertices_disjoint i j hne) hsi (endpoint _ _ hj).1
    subst j
    exact cycle_parallel_eq_of_length_three (R.circles.circle i).cycle
      (normalized_image_circle_length_ge_three R hr hT hTout hunique i) e f hi hj hparallel

/-- The actual simple parent invokes the independent true parallel-edge
exchange in BOTH mixed positive/noncycle cases; same-class geometry stays a
separate child, and no SimpleFiniteGraph conclusion was stored in R. -/
theorem normalization_simple {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {r : ℕ} {C : NestedJordanCycles D r} {S : GraphCycle G}
    {v : G.Vertex} (R : LocalZeroCostReduction D T r C S v) (hr : 0 < r)
    (hT : T.Nonempty) (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hunique : UniqueSpanningCycle R.graph R.terminals R.cycle) : SimpleFiniteGraph R.graph := by
  refine ⟨normalization_no_loops R, ?_⟩
  intro e f hparallel
  have hsymm : R.graph.Incident f (R.graph.src e) (R.graph.dst e) := by
    rcases hparallel with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₂.symm, h₁.symm⟩
  by_cases he : e ∈ R.cycle.edgeSet <;> by_cases hf : f ∈ R.cycle.edgeSet
  · exact normalization_same_class_parallel_eq R hr hT hTout hunique e f hparallel
      ⟨fun _ => hf, fun _ => he⟩
  · exact (uniqueSpanning_forbids_extra_parallel R.terminals R.cycle hunique e f he hf hsymm).elim
  · exact (uniqueSpanning_forbids_extra_parallel R.terminals R.cycle hunique f e hf he hparallel).elim
  · exact normalization_same_class_parallel_eq R hr hT hTout hunique e f hparallel
      ⟨fun h => (he h).elim, fun h => (hf h).elim⟩

/-- Frozen Lemma2.3 projection, now obtained ONLY from a physically linked raw
reduction and actual original-cost lifting/counting. The internal certificate
retains all branch/route/v/circle/exterior information before this projection. -/
theorem local_uniquification {G : FiniteMultigraph} (D : LocalDiskEmbedding G)
    (T : Set G.Vertex) (r : ℕ) (C : NestedJordanCycles D r) (S : GraphCycle G)
    (v : G.Vertex) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet) :
    ∃ (H : FiniteMultigraph) (D' : LocalDiskEmbedding H) (T' : Set H.Vertex)
      (S' : GraphCycle H) (C' : NestedJordanCycles D' r),
      H.vertexCount ≤ G.vertexCount ∧ SimpleFiniteGraph H ∧
      UniqueSpanningCycle H T' S' ∧ T'.Nonempty ∧
      (∀ t ∈ T', D'.drawing.vertexPoint t ∉ D'.disk.closedDisk) := by
  obtain ⟨R⟩ := local_zero_cost_reduction D T r C S v hT hTout hr hvinside hS hvS
  obtain ⟨hsize, hspan, hterminal, hT', hTout'⟩ := normalization_basic_facts R hT hTout
  obtain ⟨P⟩ := Normalization.positive_origins_of_images C S R.cycle R.disk R.circles R.model R.images
  have hunique := Normalization.unique_spanning_from_physical_lifts C T R.terminals S R.cycle
    R.model P hS.2 hterminal hspan (normalization_lift_terminal_support R P)
  exact ⟨R.graph, R.disk, R.terminals, R.cycle, R.circles, hsize,
    normalization_simple R hr hT hTout hunique, hunique, hT', hTout'⟩

end Q23.Repair

#print axioms Q23.Repair.normalization_basic_facts
#print axioms Q23.Repair.normalization_same_class_parallel_eq
#print axioms Q23.Repair.normalization_simple
#print axioms Q23.Repair.local_uniquification

#print axioms Q23.Repair.local_zero_cost_reduction
