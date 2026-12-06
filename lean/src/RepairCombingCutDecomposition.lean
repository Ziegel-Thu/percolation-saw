import RepairCombingData
import RepairDiskStatement
import RepairConvexLinkageEdges
import RepairTightenChord

open Set
namespace Q23.Repair

/-- The connected open hole misses the extracted boundary and contains the
excluded marker, so the extracted disk is genuinely in the annulus. -/
theorem JordanDisk.closedDisk_subset_annulus_of_hole_marker
    {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G) (B : JordanDisk)
    (hB : B.boundary ⊆ A.closedRegion) {u : Plane}
    (hu : u ∈ A.inner.openDisk) (huB : u ∉ B.closedDisk) :
    B.closedDisk ⊆ A.closedRegion := by
  have houter := B.closedDisk_subset_of_boundary_subset A.outer (fun x hx => (hB hx).1)
  have hdis : Disjoint A.inner.openDisk B.boundary :=
    Set.disjoint_left.mpr fun _ hx hb => (hB hb).2 hx
  have hhole := B.connected_avoids_boundary_outside A.inner.openDisk
    A.inner.openDisk_isConnected.isPreconnected hdis ⟨u,hu,huB⟩
  exact fun x hx => ⟨houter hx, fun h => hhole h hx⟩

/-- An ambient annular boundary point cannot be interior to a contained disk. -/
theorem JordanDisk.openDisk_subset_annulus_of_closedDisk
    {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G) (B : JordanDisk)
    (hB : B.closedDisk ⊆ A.closedRegion) :
    B.openDisk ⊆ A.openRegion := by
  rw [← B.interior_closedDisk_eq_openDisk]
  refine (interior_mono hB).trans ?_
  change interior (A.outer.closedDisk \ A.inner.openDisk) ⊆
    A.outer.openDisk \ A.inner.closedDisk
  rw [show A.outer.closedDisk \ A.inner.openDisk = A.outer.closedDisk ∩ A.inner.openDiskᶜ from rfl,
    interior_inter, A.outer.interior_closedDisk_eq_openDisk, interior_compl, A.inner.closure_openDisk]
  exact Subset.rfl

private theorem combingCut_cycle_ends {G : FiniteMultigraph} (c : GraphCycle G)
    (e : G.Edge) (he : e ∈ c.edgeSet) : G.src e ∈ c.vertexSet ∧ G.dst e ∈ c.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases c.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩

/-- An original local edge incident from the interior cannot escape the disk
of an actual drawn cycle. In particular this argument also permits loops. -/
theorem EmbeddedJordanCycle.edgeImage_subset_closed_of_incident_inside
    {G : FiniteMultigraph} {d : LocalDrawing G} (B : EmbeddedJordanCycle d)
    (e : G.Edge) (he : e ∈ d.localEdges) {v : G.Vertex} (hv : G.IncidentAt e v)
    (hin : d.vertexPoint v ∈ B.disk.openDisk) : d.edgeImage e ⊆ B.disk.closedDisk := by
  have hne : e ∉ B.cycle.edgeSet := by
    intro h
    have hends := combingCut_cycle_ends B.cycle e h
    have hvb : v ∈ B.cycle.vertexSet := hv.elim (· ▸ hends.1) (· ▸ hends.2)
    have hb := (B.mem_boundary_iff_vertex v).mpr hvb
    rw [B.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hin
  have hv' : d.vertexPoint v ∈ range (d.edgeArc e he) := by
    rcases hv with hs | ht
    · exact ⟨intervalZero,(d.arc_start e he).trans (congrArg d.vertexPoint hs)⟩
    · exact ⟨intervalOne,(d.arc_end e he).trans (congrArg d.vertexPoint ht)⟩
  rcases B.edge_open_side e he hne with hs | hs
  · have hR := d.edge_range_subset_of_open_subset_closed e he B.disk.closedDisk_isClosed
      (hs.trans (combing_openDisk_subset_closedDisk B.disk))
    intro x hx
    obtain ⟨hl,hh⟩ := mem_iUnion.mp hx
    exact hR hh
  · have hR := d.edge_range_subset_of_open_subset_closed e he B.disk.openDisk_isOpen.isClosed_compl
      (hs.trans (fun _ h h' => h (combing_openDisk_subset_closedDisk B.disk h')))
    exact (hR hv' hin).elim

/-- Restrict the annular drawing to actual edges contained in a closed disk. -/
def LocalDrawing.restrictClosedDisk {G : FiniteMultigraph} (d : LocalDrawing G) (D : JordanDisk) :
    LocalDrawing G where
  vertexPoint := d.vertexPoint
  vertex_injective := d.vertex_injective
  localEdges := {e | e ∈ d.localEdges ∧ d.edgeImage e ⊆ D.closedDisk}
  edgeArc := fun e he => d.edgeArc e he.1
  arc_continuous := fun e he => d.arc_continuous e he.1
  arc_start := fun e he => d.arc_start e he.1
  arc_end := fun e he => d.arc_end e he.1
  arc_simple := fun e he => d.arc_simple e he.1
  arc_avoids_vertices := fun e he => d.arc_avoids_vertices e he.1
  arcs_intersect_at_ends := fun e f he hf => d.arcs_intersect_at_ends e f he.1 hf.1

theorem LocalDrawing.restrictClosedDisk_edgeImage_eq {G : FiniteMultigraph}
    (d : LocalDrawing G) (D : JordanDisk) (e : G.Edge)
    (he : e ∈ (d.restrictClosedDisk D).localEdges) :
    (d.restrictClosedDisk D).edgeImage e = d.edgeImage e := by
  ext x
  constructor
  · intro hx
    obtain ⟨h,ht⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨h.1,ht⟩
  · intro hx
    obtain ⟨h,ht⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨he,ht⟩

/-- The local-disk restriction works on the actual multigraph and verifies
incidence completeness. No ambient planar embedding of exterior edges is used. -/
def LocalAnnulusEmbedding.restrictToDrawnDisk {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (B : EmbeddedJordanCycle A.drawing)
    (hB : B.disk.closedDisk ⊆ A.closedRegion) : LocalDiskEmbedding G where
  disk := B.disk
  drawing := A.drawing.restrictClosedDisk B.disk
  edges_in_disk := by
    intro e he
    rw [A.drawing.restrictClosedDisk_edgeImage_eq B.disk e he]
    exact he.2
  interior_complete := by
    intro v hv e hi
    have hloc := A.interior_complete v (B.disk.openDisk_subset_annulus_of_closedDisk A hB hv) e hi
    exact ⟨hloc,B.edgeImage_subset_closed_of_incident_inside e hloc hi hv⟩

private theorem restrict_cycleEdges {G : FiniteMultigraph} {d : LocalDrawing G}
    (C : EmbeddedJordanCycle d) (D : JordanDisk) (hC : C.disk.closedDisk ⊆ D.closedDisk) :
    C.cycle.edgeSet ⊆ (d.restrictClosedDisk D).localEdges := by
  intro e he
  refine ⟨C.edges_local he,fun x hx => hC ?_⟩
  have h : x ∈ d.cycleImage C.cycle := Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,hx⟩⟩)
  rw [C.image_eq_boundary,C.disk.boundary_eq_closed_sdiff_open] at h
  exact h.1

/-- Extracted cycles keep exactly the same boundary and supports in the
restricted local drawing. -/
def EmbeddedJordanCycle.restrictToClosedDisk {G : FiniteMultigraph}
    {d : LocalDrawing G} (C : EmbeddedJordanCycle d) (D : JordanDisk)
    (hC : C.disk.closedDisk ⊆ D.closedDisk) : EmbeddedJordanCycle (d.restrictClosedDisk D) where
  cycle := C.cycle
  disk := C.disk
  edges_local := restrict_cycleEdges C D hC
  image_eq_boundary := by
    rw [← C.image_eq_boundary]
    apply congrArg (d.vertexPoint '' C.cycle.vertexSet ∪ ·)
    apply Set.iUnion_congr
    intro e
    apply Set.iUnion_congr
    intro he
    exact d.restrictClosedDisk_edgeImage_eq D e (restrict_cycleEdges C D hC he)


private theorem combingCut_cycle_vertexSubset_of_edges {G : FiniteMultigraph} {S Q : GraphCycle G}
    (h : S.edgeSet ⊆ Q.edgeSet) : S.vertexSet ⊆ Q.vertexSet := by
  rintro _ ⟨i,rfl⟩
  have hq := combingCut_cycle_ends Q (S.edge i) (h ⟨i,rfl⟩)
  rcases S.incidence i with ⟨hs,_⟩ | ⟨_,ht⟩
  · exact hs ▸ hq.1
  · exact ht ▸ hq.2

/-- Step 2 contradiction after planar nesting has extracted actual drawn
cycles. The marker is a geometric point; it is never inserted as a vertex
in the invocation of local disk irrelevance. -/
theorem annular_cut_nested_cycles_contradict_spanning_unique
    (hdisk : LocalDiskIrrelevance) {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G)
    (B : EmbeddedJordanCycle A.drawing)
    (hboundary : B.disk.boundary ⊆ A.closedRegion) {u : Plane}
    (hu : u ∈ A.inner.openDisk) (huB : u ∉ B.disk.closedDisk)
    (T : Set G.Vertex) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (S : GraphCycle G) (hunique : UniqueSpanningCycle G T S)
    (r : ℕ) (hr : r > 7 * Nat.log 3 G.vertexCount + 8)
    (C : Fin r → EmbeddedJordanCycle A.drawing)
    (hCB : ∀ i, (C i).disk.closedDisk ⊆ B.disk.closedDisk)
    (hN : ∀ i j, i.val < j.val → (C i).disk.closedDisk ⊆ (C j).disk.openDisk)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i).cycle.vertexSet (C j).cycle.vertexSet)
    (v : G.Vertex)
    (hv : ∀ i : Fin r, i.val = 0 → A.drawing.vertexPoint v ∈ (C i).disk.openDisk) :
    False := by
  let hB := B.disk.closedDisk_subset_annulus_of_hole_marker A hboundary hu huB
  let D := A.restrictToDrawnDisk B hB
  let W : NestedJordanCycles D r :=
    ⟨fun i => (C i).restrictToClosedDisk B.disk (hCB i), hCB, hN, hdis⟩
  obtain ⟨Q,hQ,hvQ⟩ := hdisk G D T r W v hT
    (fun t ht hb => hTout t ht (hB hb)) hr hv ⟨S,hunique.1⟩
  have he := hunique.2.2 Q hQ
  exact hvQ (combingCut_cycle_vertexSubset_of_edges (ge_of_eq he) (hunique.2.1 ▸ mem_univ v))

/-- Path data extracted in the original graph, before any clipping. In
addition to the ordered paths we keep which cycle incidences they consume.
No cap bound, river count bound, or terminal retention is assumed here. -/
structure AnnularOriginalRivers {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (S : GraphCycle G) where
  work_fit : 4 ≤ a
  count : ℕ
  river : Fin count → GraphPath G
  positive : ∀ i, 0 < (river i).length
  vertices_in_source : ∀ i, (river i).vertexSet ⊆ S.vertexSet
  edges_in_source : ∀ i, (river i).edgeSet ⊆ S.edgeSet
  local_edges : ∀ i, (river i).edgeSet ⊆ A.drawing.localEdges
  outer_end : ∀ i, (river i).start ∈
    (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 work_fit)).cycle.vertexSet
  inner_end : ∀ i, (river i).finish ∈
    (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 work_fit)).cycle.vertexSet
  interior : ∀ i, A.drawing.pathInterior (river i) ⊆ R.toWeakRailedAnnulus.trimOpen 1 work_fit
  disjoint : ∀ i j, i ≠ j →
    Disjoint ((river i).vertexSet \ {(river i).start, (river i).finish})
      (river j).vertexSet
  incident_consumed : ∀ i v,
    v ∈ (river i).vertexSet \ {(river i).start, (river i).finish} →
    ∀ e ∈ S.edgeSet, G.IncidentAt e v → e ∈ (river i).edgeSet

private theorem trimOpen_subset_closedRegion {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : RailedAnnulus A a s)
    (b : ℕ) (h : 2 * b + 2 ≤ a) :
    R.toWeakRailedAnnulus.trimOpen b h ⊆ A.closedRegion := by
  let first : Fin a := ⟨0,by omega⟩
  let last : Fin a := ⟨a-1,by omega⟩
  let i := R.toWeakRailedAnnulus.trimOuterIndex b h
  let j := R.toWeakRailedAnnulus.trimInnerIndex b h
  have ho : (R.circle i).disk.closedDisk ⊆ A.outer.closedDisk := by
    rcases Nat.eq_zero_or_pos b with rfl | hp
    · exact (R.outer_boundary i rfl).le
    · have hlt : first.val < i.val := by dsimp [first,i,WeakRailedAnnulus.trimOuterIndex]; omega
      rw [← R.outer_boundary first rfl]
      exact (R.nested first i hlt).trans (combing_openDisk_subset_closedDisk _)
  have hi : A.inner.closedDisk ⊆ (R.circle j).disk.closedDisk := by
    rcases Nat.eq_zero_or_pos b with rfl | hp
    · exact (R.inner_boundary j (by dsimp [j,WeakRailedAnnulus.trimInnerIndex]; omega)).ge
    · have hlt : j.val < last.val := by dsimp [last,j,WeakRailedAnnulus.trimInnerIndex]; omega
      rw [← R.inner_boundary last (by dsimp [last]; omega)]
      exact (R.nested j last hlt).trans (combing_openDisk_subset_closedDisk _)
  exact fun _ hx => ⟨ho (combing_openDisk_subset_closedDisk _ hx.1),
    fun hh => hx.2 (hi (combing_openDisk_subset_closedDisk _ hh))⟩

/-- Step 3/4 bridge: once the cap estimate says that every deep point of the
source lies on one of these original river interiors, the retained graph
really misses the whole closed trim, including its isolated vertices. The
bound on the number of rivers is used separately. -/
theorem AnnularOriginalRivers.assemble
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {S : GraphCycle G} (P : AnnularOriginalRivers R S)
    {b : ℕ} (hfit : 2 * b + 2 ≤ a) (T : Set G.Vertex)
    (hS : TerminalCycle G T S)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (hcover : A.drawing.cycleImage S ∩ R.toWeakRailedAnnulus.trimClosed b hfit ⊆
      ⋃ i, A.drawing.pathInterior (P.river i)) :
    ∃ cut : AnnularRiverCut R S b hfit, cut.count = P.count ∧
      T ⊆ riverRetainedVertices S cut.river := by
  let V := riverRetainedVertices S P.river
  let E := riverRetainedEdges S P.river
  have hE (e : G.Edge) (he : e ∈ E) : G.src e ∈ V ∧ G.dst e ∈ V := by
    have hends := combingCut_cycle_ends S e he.1
    have hh (v : G.Vertex) (hv : v ∈ S.vertexSet) (hi : G.IncidentAt e v) : v ∈ V := by
      refine ⟨hv,?_⟩
      intro h
      obtain ⟨i,hi'⟩ := mem_iUnion.mp h
      exact he.2 (mem_iUnion.mpr ⟨i,P.incident_consumed i v hi' e he.1 hi⟩)
    exact ⟨hh _ hends.1 (Or.inl rfl),hh _ hends.2 (Or.inr rfl)⟩
  have hpathEnds (i : Fin P.count) (e : G.Edge) (he : e ∈ (P.river i).edgeSet) :
      G.src e ∈ (P.river i).vertexSet ∧ G.dst e ∈ (P.river i).vertexSet := by
    obtain ⟨j,rfl⟩ := he
    rcases (P.river i).incidence j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
    · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  have hsub : A.drawing.graphImage V E ⊆ A.drawing.cycleImage S := by
    rintro x (⟨v,hv,rfl⟩ | h)
    · exact Or.inl ⟨v,hv.1,rfl⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨he,h⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he.1,h⟩⟩)
  have hav : Disjoint (A.drawing.graphImage V E) (R.toWeakRailedAnnulus.trimClosed b hfit) := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ⟨hsub hx,hb⟩)
    have hEdis : Disjoint E (P.river i).edgeSet :=
      Set.disjoint_left.mpr fun _ he he' => he.2 (mem_iUnion.mpr ⟨i,he'⟩)
    have h := drawing_graphImage_inter_of_edge_disjoint A.drawing V (P.river i).vertexSet
      E (P.river i).edgeSet hEdis hE (hpathEnds i)
    have hh : x ∈ A.drawing.graphImage V E ∩ A.drawing.pathImage (P.river i) := ⟨hx,hi.1⟩
    change x ∈ A.drawing.graphImage V E ∩
      A.drawing.graphImage (P.river i).vertexSet (P.river i).edgeSet at hh
    rw [h] at hh
    obtain ⟨v,hv,rfl⟩ := hh
    have hni : v ∉ ({(P.river i).start, (P.river i).finish} : Set G.Vertex) := by
      rintro (h | h)
      · exact hi.2 (Or.inl (congrArg A.drawing.vertexPoint h))
      · exact hi.2 (Or.inr (congrArg A.drawing.vertexPoint h))
    exact hv.1.2 (mem_iUnion.mpr ⟨i,hv.2,hni⟩)
  refine ⟨⟨P.work_fit,P.count,P.river,P.positive,P.vertices_in_source,P.edges_in_source,
    P.local_edges,P.outer_end,P.inner_end,P.interior,P.disjoint,hav⟩,rfl,?_⟩
  intro t ht
  refine ⟨hS ht,?_⟩
  intro hh
  obtain ⟨i,hi⟩ := mem_iUnion.mp hh
  have htin : A.drawing.vertexPoint t ∈ A.drawing.pathInterior (P.river i) := by
    refine ⟨Or.inl ⟨t,hi.1,rfl⟩,?_⟩
    rintro (h | h)
    · exact hi.2 (Or.inl (A.drawing.vertex_injective h))
    · exact hi.2 (Or.inr (A.drawing.vertex_injective h))
  exact hTout t ht (trimOpen_subset_closedRegion R 1 P.work_fit (P.interior i htin))

/-- Exact composition back to the original parent once original pieces,
coverage after the cap exclusion, and the river bound have been established. -/
theorem annular_bounded_river_cut_compose
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (ha : 22 * tau N + 36 ≤ a)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hpieces : ∃ S : GraphCycle G, TerminalCycle G T S ∧
      ∃ P : AnnularOriginalRivers R S,
        P.count ≤ 2 * tau N + 2 ∧
        A.drawing.cycleImage S ∩
          R.toWeakRailedAnnulus.trimClosed (2*tau N+4) (combing_cut_fit N a ha) ⊆
          ⋃ i, A.drawing.pathInterior (P.river i)) :
    ∃ S : GraphCycle G, TerminalCycle G T S ∧
      ∃ cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha),
        cut.count ≤ 2 * tau N + 2 ∧
        T ⊆ riverRetainedVertices S cut.river := by
  obtain ⟨S,hS,P,hcount,hcover⟩ := hpieces
  obtain ⟨cut,heq,hretain⟩ := P.assemble (combing_cut_fit N a ha) T hS hTout hcover
  exact ⟨S,hS,cut,heq.symm ▸ hcount,hretain⟩

#print axioms annular_cut_nested_cycles_contradict_spanning_unique
#print axioms AnnularOriginalRivers.assemble
#print axioms annular_bounded_river_cut_compose
end Q23.Repair
