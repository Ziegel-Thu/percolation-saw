import RepairCombingCutRiverCounting
import RepairNormalizationData

open Set
namespace Q23.Repair
noncomputable section

variable {G : FiniteMultigraph}

/-- Real edge-identity restriction, with original vertex indices (including
isolated vertices) untouched. -/
@[implicit_reducible] def annularSectionEdgeFintype (G : FiniteMultigraph) (E : Set G.Edge) :
    Fintype {e : G.Edge // e ∈ E} := by
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  exact Fintype.ofFinite _

def annularSectionEdgeEquiv (G : FiniteMultigraph) (E : Set G.Edge) :
    @Fin (@Fintype.card _ (annularSectionEdgeFintype G E)) ≃ {e : G.Edge // e ∈ E} := by
  letI := annularSectionEdgeFintype G E
  exact (Fintype.equivFin _).symm

def FiniteMultigraph.annularSection (G : FiniteMultigraph) (E : Set G.Edge) : FiniteMultigraph :=
  ⟨G.vertexCount,@Fintype.card _ (annularSectionEdgeFintype G E),
    fun e => G.src (annularSectionEdgeEquiv G E e).val,
    fun e => G.dst (annularSectionEdgeEquiv G E e).val⟩

def FiniteMultigraph.annularSectionEdge (G : FiniteMultigraph) (E : Set G.Edge) :
    (G.annularSection E).Edge ≃ {e : G.Edge // e ∈ E} := annularSectionEdgeEquiv G E

@[simp] theorem FiniteMultigraph.annularSection_src (E : Set G.Edge) (e : (G.annularSection E).Edge) :
    (G.annularSection E).src e = G.src (G.annularSectionEdge E e).val := rfl

@[simp] theorem FiniteMultigraph.annularSection_dst (E : Set G.Edge) (e : (G.annularSection E).Edge) :
    (G.annularSection E).dst e = G.dst (G.annularSectionEdge E e).val := rfl

def GraphPath.inAnnularSection {E : Set G.Edge} (P : GraphPath G) (hl : P.edgeSet ⊆ E) :
    GraphPath (G.annularSection E) where
  length := P.length
  vertex := P.vertex
  edge := fun i => (G.annularSectionEdge E).symm ⟨P.edge i,hl ⟨i,rfl⟩⟩
  vertex_injective := P.vertex_injective
  incidence := by
    intro i
    simp only [FiniteMultigraph.Incident, FiniteMultigraph.annularSection_src,
      FiniteMultigraph.annularSection_dst,Equiv.apply_symm_apply]
    exact P.incidence i

@[simp] theorem GraphPath.inAnnularSection_vertexSet {E : Set G.Edge}
    (P : GraphPath G) (hl : P.edgeSet ⊆ E) : (P.inAnnularSection hl).vertexSet = P.vertexSet := rfl

def GraphCycle.inAnnularSection {E : Set G.Edge} (C : GraphCycle G) (hl : C.edgeSet ⊆ E) :
    GraphCycle (G.annularSection E) where
  length := C.length
  length_ge_two := C.length_ge_two
  vertex := C.vertex
  edge := fun i => (G.annularSectionEdge E).symm ⟨C.edge i,hl ⟨i,rfl⟩⟩
  vertex_injective := C.vertex_injective
  edge_injective := fun _ _ h => C.edge_injective
    (congrArg Subtype.val ((G.annularSectionEdge E).symm.injective h))
  incidence := by
    intro i
    simp only [FiniteMultigraph.Incident, FiniteMultigraph.annularSection_src,
      FiniteMultigraph.annularSection_dst,Equiv.apply_symm_apply]
    exact C.incidence i

@[simp] theorem GraphCycle.inAnnularSection_vertexSet {E : Set G.Edge}
    (C : GraphCycle G) (hl : C.edgeSet ⊆ E) : (C.inAnnularSection hl).vertexSet = C.vertexSet := rfl

def GraphCycle.fromAnnularSection {E : Set G.Edge} (C : GraphCycle (G.annularSection E)) :
    GraphCycle G where
  length := C.length
  length_ge_two := C.length_ge_two
  vertex := C.vertex
  edge := fun i => (G.annularSectionEdge E (C.edge i)).val
  vertex_injective := C.vertex_injective
  edge_injective := fun _ _ h => C.edge_injective ((G.annularSectionEdge E).injective (Subtype.ext h))
  incidence := C.incidence

@[simp] theorem GraphCycle.fromAnnularSection_vertexSet {E : Set G.Edge}
    (C : GraphCycle (G.annularSection E)) : C.fromAnnularSection.vertexSet = C.vertexSet := rfl

theorem GraphCycle.fromAnnularSection_edgeSet {E : Set G.Edge} (C : GraphCycle (G.annularSection E)) :
    C.fromAnnularSection.edgeSet ⊆ E := by
  rintro e ⟨i,rfl⟩
  exact (G.annularSectionEdge E (C.edge i)).property

/-- The same physical partial drawing, now retaining only selected drawn
edges. Every edge of the finite section is drawn, as needed for planar
graph input. No exterior edge is made planar. -/
def LocalDrawing.realizedAnnularSection (d : LocalDrawing G)
    (E : Set G.Edge) (hE : E ⊆ d.localEdges) :
    LocalDrawing (G.annularSection E) where
  vertexPoint := d.vertexPoint
  vertex_injective := d.vertex_injective
  localEdges := univ
  edgeArc := fun e _ => d.edgeArc (G.annularSectionEdge E e).val (hE (G.annularSectionEdge E e).property)
  arc_continuous := fun e _ => d.arc_continuous _ _
  arc_start := fun e _ => d.arc_start _ _
  arc_end := fun e _ => d.arc_end _ _
  arc_simple := fun e _ => d.arc_simple _ _
  arc_avoids_vertices := fun e _ => d.arc_avoids_vertices _ _
  arcs_intersect_at_ends := fun e f _ _ hn => d.arcs_intersect_at_ends _ _ _ _
    (fun h => hn ((G.annularSectionEdge E).injective (Subtype.ext h)))

theorem LocalDrawing.annularSection_edgeImage (d : LocalDrawing G)
    (E : Set G.Edge) (hE : E ⊆ d.localEdges) (e : (G.annularSection E).Edge) :
    (d.realizedAnnularSection E hE).edgeImage e = d.edgeImage (G.annularSectionEdge E e).val := by
  ext x
  constructor
  · intro h
    obtain ⟨hl,hx⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨hE (G.annularSectionEdge E e).property,hx⟩
  · intro h
    obtain ⟨hl,hx⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨mem_univ e,hx⟩

/-- A section cycle retains precisely its geometric image when its original
edge labels are restored. Paired edges and loops are not silently changed. -/
theorem LocalDrawing.annularSection_cycleImage (d : LocalDrawing G)
    (E : Set G.Edge) (hE : E ⊆ d.localEdges) (C : GraphCycle (G.annularSection E)) :
    (d.realizedAnnularSection E hE).cycleImage C = d.cycleImage C.fromAnnularSection := by
  ext x
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨⟨i,rfl⟩,hx⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨⟨i,rfl⟩,
        d.annularSection_edgeImage E hE (C.edge i) ▸ hx⟩⟩)
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨⟨i,rfl⟩,hx⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨C.edge i,mem_iUnion.mpr ⟨⟨i,rfl⟩,
        (d.annularSection_edgeImage E hE (C.edge i)).symm ▸ hx⟩⟩)

def EmbeddedJordanCycle.fromAnnularSection {d : LocalDrawing G}
    {E : Set G.Edge} {hE : E ⊆ d.localEdges}
    (C : EmbeddedJordanCycle (d.realizedAnnularSection E hE)) : EmbeddedJordanCycle d where
  cycle := C.cycle.fromAnnularSection
  disk := C.disk
  edges_local := C.cycle.fromAnnularSection_edgeSet.trans hE
  image_eq_boundary := (d.annularSection_cycleImage E hE C.cycle).symm.trans C.image_eq_boundary

/-- The exact r+1-cycle alternative needed from a planar marked extraction
theorem. Tightening is not part of this interface: LocalDiskIrrelevance
requires only the actual surrounding nested Jordan cycles. -/
structure AnnularMarkedNestedFamily {H : FiniteMultigraph} (d : LocalDrawing H)
    (r : ℕ) (u : Plane) where
  circle : Fin (r+1) → EmbeddedJordanCycle d
  nested : ∀ i j, i.val < j.val → (circle i).disk.closedDisk ⊆ (circle j).disk.openDisk
  disjoint : ∀ i j, i ≠ j → Disjoint (circle i).cycle.vertexSet (circle j).cycle.vertexSet
  excludes_marker : u ∉ (circle (Fin.last r)).disk.closedDisk

/-- Exact local section: all physically drawn edges. Vertices outside may
remain isolated, but the ambient exterior edges never enter this section. -/
abbrev AnnularLocalSection {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G) :=
  G.annularSection A.drawing.localEdges

/-- An extracted actual nested family in the local section contradicts the
normalized spanning uniqueness, using the normalized size in the depth bound.
This verifies the high-width alternative's complete geometric handoff. -/
theorem annular_marked_nested_section_contradiction
    (hdisk : LocalDiskIrrelevance) {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (T : Set G.Vertex) (S : GraphCycle G)
    (hunique : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (N : ℕ) (hGN : G.vertexCount ≤ N) (u : Plane) (hu : u ∈ A.inner.openDisk)
    (F : AnnularMarkedNestedFamily
      (A.drawing.realizedAnnularSection A.drawing.localEdges Subset.rfl) (diskDepth N) u) : False := by
  let r := diskDepth N
  let C (i : Fin (r+1)) := (F.circle i).fromAnnularSection
  let B := C (Fin.last r)
  have hB : B.disk.boundary ⊆ A.closedRegion := by
    rw [← B.image_eq_boundary]
    rintro x (⟨v,⟨i,rfl⟩,rfl⟩ | h)
    · let e := B.cycle.edge i
      have he := B.edges_local ⟨i,rfl⟩
      have hI : A.drawing.vertexPoint (B.cycle.vertex i) ∈ A.drawing.edgeImage e :=
        mem_iUnion.mpr ⟨he,(A.drawing.incident_ends_in_edge_range he (B.cycle.incidence i)).1⟩
      exact A.edges_in_annulus e he hI
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨he,hx⟩ := mem_iUnion.mp he
      exact A.edges_in_annulus e (B.edges_local he) hx
  have hr : r > 7 * Nat.log 3 G.vertexCount + 8 := by
    have hlog := Nat.log_mono_right (b := 3) hGN
    dsimp [r,diskDepth]
    omega
  let v := (C 0).cycle.vertex ⟨0,by have := (C 0).cycle.length_ge_two; omega⟩
  have hv : A.drawing.vertexPoint v ∈ (C 0).disk.closedDisk := by
    have h := ((C 0).mem_boundary_iff_vertex v).mpr
      ⟨⟨0,by have := (C 0).cycle.length_ge_two; omega⟩,rfl⟩
    exact ((C 0).disk.boundary_eq_closed_sdiff_open ▸ h).1
  refine annular_cut_nested_cycles_contradict_spanning_unique hdisk A B hB hu F.excludes_marker
    T hT hTout S hunique r hr (fun i => C i.succ) ?_ ?_ ?_ v ?_
  · intro i
    by_cases h : i.succ = Fin.last r
    · exact h ▸ Subset.rfl
    · have hlt : i.succ.val < (Fin.last r).val :=
        lt_of_le_of_ne (Nat.le_of_lt_succ i.succ.isLt) (fun he => h (Fin.ext he))
      exact (F.nested i.succ (Fin.last r) hlt).trans (combing_openDisk_subset_closedDisk _)
  · intro i j h
    exact F.nested i.succ j.succ (by simpa only [Fin.val_succ] using Nat.succ_lt_succ h)
  · intro i j hij
    exact F.disjoint i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
  · intro i _
    exact F.nested 0 i.succ (by simp) hv

/-- The precise (still to be formalized) Adler-type marked extraction
statement. It is given a true locally drawn planar section, not an
arbitrary ambient multigraph, and either yields genuine bags on that
section or actual nested original-edge contours avoiding the marker. -/
def AnnularMarkedPlanarExtraction : Prop :=
  ∀ {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G) (r : ℕ), 0 < r →
    ∀ u ∈ A.inner.openDisk,
      (∃ (N : Type) (_ : PartialOrder N), Nonempty (AnnularSectionBags
        (AnnularLocalSection A) (18*(r+1)+1) N)) ∨
      Nonempty (AnnularMarkedNestedFamily
        (A.drawing.realizedAnnularSection A.drawing.localEdges Subset.rfl) r u)

/-- The conversion of marked planar extraction to the required capacity
tau+1. Only the planar extraction itself is left as a named premise. -/
theorem annular_section_bags_of_marked_extraction
    (hplanar : AnnularMarkedPlanarExtraction) (hdisk : LocalDiskIrrelevance)
    {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G) (T : Set G.Vertex) (S : GraphCycle G)
    (hunique : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (N : ℕ) (hGN : G.vertexCount ≤ N) :
    ∃ (K : Type) (_ : PartialOrder K), Nonempty (AnnularSectionBags (AnnularLocalSection A) (tau N+1) K) := by
  obtain ⟨u,hu⟩ := A.inner.openDisk_isConnected.nonempty
  have hr : 0 < diskDepth N := by unfold diskDepth; omega
  rcases hplanar A (diskDepth N) hr u hu with h | hF
  · exact h
  · obtain ⟨F⟩ := hF
    exact (annular_marked_nested_section_contradiction hdisk A T S hunique hT hTout N hGN u hu F).elim

#print axioms LocalDrawing.annularSection_cycleImage
#print axioms annular_marked_nested_section_contradiction
#print axioms annular_section_bags_of_marked_extraction
end
end Q23.Repair
