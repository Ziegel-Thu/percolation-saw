import RepairCombingCutSectorWall
import Mathlib.Order.Interval.Set.Infinite

open Set Metric
namespace Q23.Repair
noncomputable section

variable {G : FiniteMultigraph}

/-- The auxiliary hole marker is a genuine extra isolated vertex. Original
edges retain their exact labels. -/
def FiniteMultigraph.addAnnularMarker (G : FiniteMultigraph) : FiniteMultigraph :=
  ⟨G.vertexCount+1,G.edgeCount,fun e => (G.src e).castSucc,fun e => (G.dst e).castSucc⟩

def FiniteMultigraph.annularMarker (G : FiniteMultigraph) : G.addAnnularMarker.Vertex :=
  Fin.last G.vertexCount

theorem FiniteMultigraph.annularMarker_isolated (G : FiniteMultigraph) (e : G.addAnnularMarker.Edge) :
    ¬ G.addAnnularMarker.IncidentAt e G.annularMarker := by
  rintro (h | h)
  · have h' := congrArg Fin.val h
    change (G.src e).val = G.vertexCount at h'
    exact (G.src e).isLt.ne h'
  · have h' := congrArg Fin.val h
    change (G.dst e).val = G.vertexCount at h'
    exact (G.dst e).isLt.ne h'

/-- There is a hole point fresh from the finite original vertex image. -/
theorem LocalAnnulusEmbedding.exists_fresh_hole_marker (A : LocalAnnulusEmbedding G) :
    ∃ u ∈ A.inner.openDisk, u ∉ range A.drawing.vertexPoint := by
  obtain ⟨z,hz⟩ := A.inner.openDisk_isConnected.nonempty
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp A.inner.openDisk_isOpen z hz
  let f : ℝ → Plane := fun t => (z.1+t,z.2)
  have hf : Function.Injective f := by
    intro p q h
    have hh := congrArg Prod.fst h
    change z.1+p=z.1+q at hh
    linarith
  have hInf : (f '' Ioo (0:ℝ) r).Infinite := (Ioo_infinite hr).image hf.injOn
  have hsub : f '' Ioo (0:ℝ) r ⊆ A.inner.openDisk := by
    rintro _ ⟨t,ht,rfl⟩
    apply hs
    rw [mem_ball,Prod.dist_eq]
    change max (dist (z.1+t) z.1) (dist z.2 z.2) < r
    rw [Real.dist_eq,show z.1+t-z.1=t by ring,abs_of_nonneg ht.1.le,dist_self,max_lt_iff]
    exact ⟨ht.2,hr⟩
  by_contra! h
  letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
  exact hInf ((Set.finite_range A.drawing.vertexPoint).subset (fun u hu => h u (hsub hu)))

private def annular_marker_point (d : LocalDrawing G) (u : Plane)
    (v : Fin (G.vertexCount+1)) : Plane :=
  Fin.lastCases (motive := fun _ => Plane) u d.vertexPoint v

@[simp] private theorem annular_marker_point_last (d : LocalDrawing G) (u : Plane) :
    annular_marker_point d u (Fin.last G.vertexCount) = u :=
  @Fin.lastCases_last G.vertexCount (fun _ => Plane) u d.vertexPoint

@[simp] private theorem annular_marker_point_castSucc (d : LocalDrawing G) (u : Plane)
    (v : Fin G.vertexCount) : annular_marker_point d u v.castSucc = d.vertexPoint v :=
  @Fin.lastCases_castSucc G.vertexCount (fun _ => Plane) u d.vertexPoint v

/-- Adding the fresh marker does not alter any physical arc or old vertex.
The hypothesis that no retained drawn edge reaches the hole is checked
using the actual closed annular domain, not graph nonincidence alone. -/
def LocalDrawing.withAnnularMarker (d : LocalDrawing G) (u : Plane)
    (hfresh : u ∉ range d.vertexPoint)
    (hedge : ∀ e ∈ d.localEdges, u ∉ d.edgeImage e) :
    LocalDrawing G.addAnnularMarker where
  vertexPoint := annular_marker_point d u
  vertex_injective := by
    intro v w h
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => rfl
      | cast w =>
        rw [annular_marker_point_last,annular_marker_point_castSucc] at h
        exact (hfresh ⟨w,h.symm⟩).elim
    | cast v =>
      induction w using Fin.lastCases with
      | last =>
        rw [annular_marker_point_castSucc,annular_marker_point_last] at h
        exact (hfresh ⟨v,h⟩).elim
      | cast w =>
        rw [annular_marker_point_castSucc,annular_marker_point_castSucc] at h
        exact congrArg Fin.castSucc (d.vertex_injective h)
  localEdges := d.localEdges
  edgeArc := d.edgeArc
  arc_continuous := d.arc_continuous
  arc_start := by
    intro e he
    change d.edgeArc e he intervalZero = annular_marker_point d u (G.src e).castSucc
    rw [annular_marker_point_castSucc]
    exact d.arc_start e he
  arc_end := by
    intro e he
    change d.edgeArc e he intervalOne = annular_marker_point d u (G.dst e).castSucc
    rw [annular_marker_point_castSucc]
    exact d.arc_end e he
  arc_simple := by
    intro e he t u h
    exact (d.arc_simple e he t u h).imp id (fun h => ⟨h.1,congrArg Fin.castSucc h.2⟩)
  arc_avoids_vertices := by
    intro e he t ht h't v h
    induction v using Fin.lastCases with
    | last =>
      rw [annular_marker_point_last] at h
      apply hedge e he
      exact mem_iUnion.mpr ⟨he,t,h⟩
    | cast v =>
      rw [annular_marker_point_castSucc] at h
      exact d.arc_avoids_vertices e he t ht h't v h
  arcs_intersect_at_ends := d.arcs_intersect_at_ends

/-- Exact embedding of the planar section augmented by a fresh hole
marker.  All edges of the section were already drawn in the annulus. -/
def LocalAnnulusEmbedding.markedSectionDrawing (A : LocalAnnulusEmbedding G) (u : Plane)
    (hu : u ∈ A.inner.openDisk) (hfresh : u ∉ range A.drawing.vertexPoint) :
    LocalDrawing (AnnularLocalSection A).addAnnularMarker :=
  let d := A.drawing.realizedAnnularSection A.drawing.localEdges Subset.rfl
  d.withAnnularMarker u hfresh (fun e _ hu' => by
    have he := (G.annularSectionEdge A.drawing.localEdges e).property
    have huOrig := (A.drawing.annularSection_edgeImage A.drawing.localEdges Subset.rfl e) ▸ hu'
    exact (A.edges_in_annulus _ he huOrig).2 hu)

@[simp] theorem LocalAnnulusEmbedding.markedSectionDrawing_marker (A : LocalAnnulusEmbedding G)
    (u : Plane) (hu : u ∈ A.inner.openDisk) (hfresh : u ∉ range A.drawing.vertexPoint) :
    (A.markedSectionDrawing u hu hfresh).vertexPoint (AnnularLocalSection A).annularMarker = u := by
  apply annular_marker_point_last

@[simp] theorem LocalAnnulusEmbedding.markedSectionDrawing_all_edges (A : LocalAnnulusEmbedding G)
    (u : Plane) (hu : u ∈ A.inner.openDisk) (hfresh : u ∉ range A.drawing.vertexPoint) :
    (A.markedSectionDrawing u hu hfresh).localEdges = univ := rfl

/-- An augmented acyclic marker never appears on a cycle of the actual
drawn graph. Removing that isolated vertex preserves cycle edge labels. -/
theorem GraphCycle.avoids_annular_marker (C : GraphCycle G.addAnnularMarker)
    (i : Fin C.length) : C.vertex i ≠ G.annularMarker := by
  intro h
  have hi : G.addAnnularMarker.IncidentAt (C.edge i) (C.vertex i) :=
    (C.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  exact G.annularMarker_isolated _ (h ▸ hi)

def GraphCycle.dropAnnularMarker (C : GraphCycle G.addAnnularMarker) : GraphCycle G where
  length := C.length
  length_ge_two := C.length_ge_two
  vertex := fun i => ⟨(C.vertex i).val,by
    have h := (C.vertex i).isLt
    have hn := C.avoids_annular_marker i
    have hne : (C.vertex i).val ≠ G.vertexCount := fun h => hn (Fin.ext h)
    change (C.vertex i).val < G.vertexCount + 1 at h
    omega⟩
  edge := C.edge
  vertex_injective := fun _ _ h => C.vertex_injective (Fin.ext (congrArg (fun x : G.Vertex => x.val) h))
  edge_injective := C.edge_injective
  incidence := by
    intro i
    rcases C.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨Fin.ext (congrArg (fun x : G.addAnnularMarker.Vertex => x.val) h₁),Fin.ext (congrArg (fun x : G.addAnnularMarker.Vertex => x.val) h₂)⟩
    · exact Or.inr ⟨Fin.ext (congrArg (fun x : G.addAnnularMarker.Vertex => x.val) h₁),Fin.ext (congrArg (fun x : G.addAnnularMarker.Vertex => x.val) h₂)⟩

@[simp] theorem GraphCycle.dropAnnularMarker_castSucc (C : GraphCycle G.addAnnularMarker)
    (i : Fin C.length) : (C.dropAnnularMarker.vertex i).castSucc = C.vertex i :=
  Fin.ext rfl

/-- Marker removal preserves the actual geometric contour, not merely
the abstract incidence relation. -/
theorem LocalDrawing.dropAnnularMarker_cycleImage (d : LocalDrawing G) (u : Plane)
    (hfresh : u ∉ range d.vertexPoint) (hedge : ∀ e ∈ d.localEdges, u ∉ d.edgeImage e)
    (C : GraphCycle G.addAnnularMarker) :
    (d.withAnnularMarker u hfresh hedge).cycleImage C = d.cycleImage C.dropAnnularMarker := by
  ext x
  constructor
  · rintro (⟨v,⟨i,rfl⟩,hv⟩ | he)
    · refine Or.inl ⟨C.dropAnnularMarker.vertex i,⟨i,rfl⟩,?_⟩
      change annular_marker_point d u (C.vertex i) = x at hv
      rw [← C.dropAnnularMarker_castSucc i,annular_marker_point_castSucc] at hv
      exact hv
    · change x ∈ ⋃ e ∈ C.edgeSet, d.edgeImage e at he
      exact Or.inr he
  · rintro (⟨v,⟨i,rfl⟩,hv⟩ | he)
    · refine Or.inl ⟨C.vertex i,⟨i,rfl⟩,?_⟩
      change annular_marker_point d u (C.vertex i) = x
      rw [← C.dropAnnularMarker_castSucc i,annular_marker_point_castSucc]
      exact hv
    · change x ∈ ⋃ e ∈ C.edgeSet, d.edgeImage e at he
      exact Or.inr he

def EmbeddedJordanCycle.dropAnnularMarker {d : LocalDrawing G} {u : Plane}
    {hfresh : u ∉ range d.vertexPoint}
    {hedge : ∀ e ∈ d.localEdges, u ∉ d.edgeImage e}
    (C : EmbeddedJordanCycle (d.withAnnularMarker u hfresh hedge)) : EmbeddedJordanCycle d where
  cycle := C.cycle.dropAnnularMarker
  disk := C.disk
  edges_local := C.edges_local
  image_eq_boundary := (d.dropAnnularMarker_cycleImage u hfresh hedge C.cycle).symm.trans C.image_eq_boundary

/-- Delete the isolated marker from every augmented bag. The capacity
does not increase, and all original vertex/edge traces are preserved. -/
def AnnularSectionBags.dropAnnularMarker {k : ℕ} {F : Type*} [PartialOrder F]
    (D : AnnularSectionBags G.addAnnularMarker k F) :
    AnnularSectionBags G k F where
  depth := D.depth
  depth_strict := D.depth_strict
  ancestors := D.ancestors
  bags := fun f => (D.bags f).preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_inj.mp h)
  capacity := by
    intro f
    apply le_trans (Finset.card_le_card_of_injOn Fin.castSucc ?_ (fun _ _ _ _ h => Fin.castSucc_inj.mp h)) (D.capacity f)
    intro x hx
    exact Finset.mem_preimage.mp hx
  vertex_support := by
    intro v
    have h := D.vertex_support v.castSucc
    simpa only [Finset.mem_preimage] using h
  edge_support := by
    intro e
    obtain ⟨f,hs,ht⟩ := D.edge_support e
    exact ⟨f,Finset.mem_preimage.mpr hs,Finset.mem_preimage.mpr ht⟩

theorem SimpleFiniteGraph.addAnnularMarker (h : SimpleFiniteGraph G) :
    SimpleFiniteGraph G.addAnnularMarker := by
  refine ⟨?_,?_⟩
  · intro e hEq
    exact h.1 e (Fin.castSucc_inj.mp hEq)
  · intro e f hInc
    apply h.2 e f
    rcases hInc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨Fin.castSucc_inj.mp h₁,Fin.castSucc_inj.mp h₂⟩
    · exact Or.inr ⟨Fin.castSucc_inj.mp h₁,Fin.castSucc_inj.mp h₂⟩

/-- The precise one-marked-vertex instance of planar nested extraction
needed here. The input is a genuine fully drawn simple graph plus one
actual distinguished vertex, as in the cited theorem. This is only a
proposition declaration, not a postulate. -/
def FiniteSimpleMarkedPlanarExtraction : Prop :=
  ∀ (H : FiniteMultigraph) (d : LocalDrawing H), SimpleFiniteGraph H → d.localEdges = univ →
    ∀ (r : ℕ), 0 < r → ∀ u : H.Vertex,
      (∃ (N : Type) (_ : PartialOrder N), Nonempty (AnnularSectionBags H (18*(r+1)+1) N)) ∨
      Nonempty (AnnularMarkedNestedFamily d r (d.vertexPoint u))

/-- With the exact planar theorem isolated, every embedding, normalized-size
threshold, loop/parallel restoration, marker transport, and high-width
irrelevance contradiction is now formally checked. -/
theorem annular_section_bags_of_finite_simple_marked_extraction
    (hplanar : FiniteSimpleMarkedPlanarExtraction) (hdisk : LocalDiskIrrelevance)
    {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G) (T : Set G.Vertex) (S : GraphCycle G)
    (hunique : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (N : ℕ) (hGN : G.vertexCount ≤ N) :
    ∃ (K : Type) (_ : PartialOrder K), Nonempty (AnnularSectionBags (AnnularLocalSection A) (tau N+1) K) := by
  obtain ⟨u,hu,hfresh⟩ := A.exists_fresh_hole_marker
  let E := annularSimpleEdgeRepresentatives A.drawing.localEdges
  have hE : E ⊆ A.drawing.localEdges := annularSimpleEdgeRepresentatives_subset _
  let H := G.annularSection E
  let d := A.drawing.realizedAnnularSection E hE
  have havoid (e : H.Edge) (_ : e ∈ d.localEdges) : u ∉ d.edgeImage e := by
    intro hh
    have he := hE ((G.annularSectionEdge E e).property)
    have heq := A.drawing.annularSection_edgeImage E hE e
    exact (A.edges_in_annulus _ he (heq ▸ hh)).2 hu
  let d' := d.withAnnularMarker u hfresh havoid
  have hmarker : d'.vertexPoint H.annularMarker = u := annular_marker_point_last d u
  have hr : 0 < diskDepth N := by unfold diskDepth; omega
  rcases hplanar H.addAnnularMarker d' (annularSimpleSection_simple _).addAnnularMarker
      rfl (diskDepth N) hr H.annularMarker with h | h
  · obtain ⟨K,hK,⟨D⟩⟩ := h
    letI : PartialOrder K := hK
    exact ⟨K,hK,⟨annularSectionBags_restore_parallel_loops _ D.dropAnnularMarker⟩⟩
  · obtain ⟨F⟩ := h
    have hdis (i j : Fin (diskDepth N + 1)) (hne : i ≠ j) :
        Disjoint ((F.circle i).cycle.dropAnnularMarker.vertexSet)
          ((F.circle j).cycle.dropAnnularMarker.vertexSet) := by
      apply Set.disjoint_left.mpr
      intro v hvi hvj
      obtain ⟨p,hp⟩ := hvi
      obtain ⟨q,hq⟩ := hvj
      have vi : v.castSucc ∈ (F.circle i).cycle.vertexSet := by
        refine ⟨p,?_⟩
        rw [← (F.circle i).cycle.dropAnnularMarker_castSucc p,hp]
      have vj : v.castSucc ∈ (F.circle j).cycle.vertexSet := by
        refine ⟨q,?_⟩
        rw [← (F.circle j).cycle.dropAnnularMarker_castSucc q,hq]
      exact Set.disjoint_left.mp (F.disjoint i j hne) vi vj
    have hEx : u ∉ (F.circle (Fin.last (diskDepth N))).disk.closedDisk := by
      intro hh
      apply F.excludes_marker
      exact Eq.mpr (congrArg (fun x : Plane => x ∈ (F.circle (Fin.last (diskDepth N))).disk.closedDisk) hmarker) hh
    let L : AnnularMarkedNestedFamily d (diskDepth N) u :=
      ⟨fun i => (F.circle i).dropAnnularMarker,F.nested,hdis,hEx⟩
    exact (annular_marked_nested_subsection_contradiction hdisk A T S hunique hT hTout N hGN u hu
      E hE L).elim

#print axioms LocalAnnulusEmbedding.exists_fresh_hole_marker
#print axioms LocalAnnulusEmbedding.markedSectionDrawing
#print axioms LocalDrawing.dropAnnularMarker_cycleImage
#print axioms AnnularSectionBags.dropAnnularMarker
#print axioms annular_section_bags_of_finite_simple_marked_extraction
end
end Q23.Repair
