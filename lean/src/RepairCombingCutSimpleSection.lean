import RepairCombingCutFaceBags

open Set
namespace Q23.Repair
noncomputable section
variable {G : FiniteMultigraph}

private theorem incident_trans_endpoints (e f g : G.Edge)
    (hf : G.Incident f (G.src e) (G.dst e)) (hg : G.Incident g (G.src f) (G.dst f)) :
    G.Incident g (G.src e) (G.dst e) := by
  rcases hf with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hg with ⟨c,d⟩ | ⟨c,d⟩
  · exact Or.inl ⟨c.trans a,d.trans b⟩
  · exact Or.inr ⟨c.trans b,d.trans a⟩
  · exact Or.inr ⟨c.trans a,d.trans b⟩
  · exact Or.inl ⟨c.trans b,d.trans a⟩

private theorem incident_symm_endpoints (e f : G.Edge)
    (hf : G.Incident f (G.src e) (G.dst e)) : G.Incident e (G.src f) (G.dst f) := by
  rcases hf with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨a.symm,b.symm⟩
  · exact Or.inr ⟨b.symm,a.symm⟩

/-- Keep the least original edge in each selected, nonloop endpoint fiber.
This is an actual subset of the embedded section, not a new drawing. -/
def annularSimpleEdgeRepresentatives (E : Set G.Edge) : Set G.Edge :=
  {e | e ∈ E ∧ G.src e ≠ G.dst e ∧
    ∀ f ∈ E, G.Incident f (G.src e) (G.dst e) → e.val ≤ f.val}

theorem annularSimpleEdgeRepresentatives_subset (E : Set G.Edge) :
    annularSimpleEdgeRepresentatives E ⊆ E := fun _ h => h.1

theorem annularSimpleEdgeRepresentatives_find (E : Set G.Edge)
    (e : G.Edge) (he : e ∈ E) (hne : G.src e ≠ G.dst e) :
    ∃ f ∈ annularSimpleEdgeRepresentatives E, G.Incident f (G.src e) (G.dst e) := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  let M : Finset G.Edge := Finset.univ.filter (fun f => f ∈ E ∧ G.Incident f (G.src e) (G.dst e))
  have hM (f : G.Edge) : f ∈ M ↔ f ∈ E ∧ G.Incident f (G.src e) (G.dst e) := by simp [M]
  obtain ⟨f,hf,hmin⟩ := Finset.exists_min_image M (fun g : G.Edge => g.val)
    ⟨e,(hM e).2 ⟨he,Or.inl ⟨rfl,rfl⟩⟩⟩
  obtain ⟨hfE,hfI⟩ := (hM f).1 hf
  refine ⟨f,⟨hfE,?_,?_⟩,hfI⟩
  · intro hh
    rcases hfI with ⟨a,b⟩ | ⟨a,b⟩
    · exact hne (a.symm.trans (hh.trans b))
    · exact hne (b.symm.trans (hh.symm.trans a))
  · intro g hg hgi
    exact hmin g ((hM g).2 ⟨hg,incident_trans_endpoints e f g hfI hgi⟩)

theorem annularSimpleSection_simple (E : Set G.Edge) :
    SimpleFiniteGraph (G.annularSection (annularSimpleEdgeRepresentatives E)) := by
  let F := annularSimpleEdgeRepresentatives E
  constructor
  · intro e
    exact (G.annularSectionEdge F e).property.2.1
  · intro e f h
    let e' := (G.annularSectionEdge F e).val
    let f' := (G.annularSectionEdge F f).val
    have he : e' ∈ F := (G.annularSectionEdge F e).property
    have hf : f' ∈ F := (G.annularSectionEdge F f).property
    have h' : G.Incident e' (G.src f') (G.dst f') := h
    have he' := he.2.2 f' hf.1 (incident_symm_endpoints f' e' h')
    have hf' := hf.2.2 e' he.1 h'
    exact (G.annularSectionEdge F).injective (Subtype.ext (Fin.ext (le_antisymm he' hf')))

/-- Restoring parallel original edges and loops does not enlarge one bag.
The representative's bag covers all parallel copies; for loops, a bag
containing the single vertex suffices. -/
def annularSectionBags_restore_parallel_loops {K : Type*} [PartialOrder K] {k : ℕ}
    (E : Set G.Edge)
    (D : AnnularSectionBags (G.annularSection (annularSimpleEdgeRepresentatives E)) k K) :
    AnnularSectionBags (G.annularSection E) k K where
  depth := D.depth
  depth_strict := D.depth_strict
  ancestors := D.ancestors
  bags := D.bags
  capacity := D.capacity
  vertex_support := D.vertex_support
  edge_support := by
    intro e
    let e' := (G.annularSectionEdge E e).val
    have he : e' ∈ E := (G.annularSectionEdge E e).property
    change ∃ n, G.src e' ∈ D.bags n ∧ G.dst e' ∈ D.bags n
    by_cases hr : G.src e' = G.dst e'
    · obtain ⟨n,hn,_,_⟩ := D.vertex_support (G.src e')
      exact ⟨n,hn,hr ▸ hn⟩
    · obtain ⟨f,hf,hi⟩ := annularSimpleEdgeRepresentatives_find E e' he hr
      let j := (G.annularSectionEdge (annularSimpleEdgeRepresentatives E)).symm ⟨f,hf⟩
      obtain ⟨n,hn,hm⟩ := D.edge_support j
      have hs : (G.annularSection (annularSimpleEdgeRepresentatives E)).src j = G.src f := by
        simp [j]
      have ht : (G.annularSection (annularSimpleEdgeRepresentatives E)).dst j = G.dst f := by
        simp [j]
      rw [hs] at hn
      rw [ht] at hm
      rcases hi with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact ⟨n,h₁ ▸ hn,h₂ ▸ hm⟩
      · exact ⟨n,h₂ ▸ hm,h₁ ▸ hn⟩

/-- Any fully drawn subsection can supply the nested-cycle alternative:
the untouched normalized ambient graph still provides LocalDiskIrrelevance
and spanning uniqueness. -/
theorem annular_marked_nested_subsection_contradiction
    (hdisk : LocalDiskIrrelevance) {G : FiniteMultigraph}
    (A : LocalAnnulusEmbedding G) (T : Set G.Vertex) (S : GraphCycle G)
    (hunique : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (N : ℕ) (hGN : G.vertexCount ≤ N) (u : Plane) (hu : u ∈ A.inner.openDisk)
    (E : Set G.Edge) (hE : E ⊆ A.drawing.localEdges)
    (F : AnnularMarkedNestedFamily
      (A.drawing.realizedAnnularSection E hE) (diskDepth N) u) : False := by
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

/-- The exact unformalized PLANAR theorem on the simple drawn section.
A marked point in the actual hole represents the extra isolated vertex in
the paper. Capacity counts bag vertices, not width minus one. -/
def AnnularSimpleMarkedPlanarExtraction : Prop :=
  ∀ {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G) (r : ℕ), 0 < r →
    ∀ u ∈ A.inner.openDisk,
      let E := annularSimpleEdgeRepresentatives A.drawing.localEdges
      (∃ (N : Type) (_ : PartialOrder N), Nonempty (AnnularSectionBags
        (G.annularSection E) (18*(r+1)+1) N)) ∨
      Nonempty (AnnularMarkedNestedFamily
        (A.drawing.realizedAnnularSection E
          (annularSimpleEdgeRepresentatives_subset A.drawing.localEdges)) r u)

/-- Either outcome of an Adler-type theorem on the simple graph suffices:
nested cycles go back to the same physical multigraph and contradict local
disk irrelevance, or the bags preserve width when parallel edges and loops
of the section are restored. -/
theorem annular_section_bags_of_simple_marked_extraction
    (hplanar : AnnularSimpleMarkedPlanarExtraction) (hdisk : LocalDiskIrrelevance)
    {G : FiniteMultigraph} (A : LocalAnnulusEmbedding G) (T : Set G.Vertex) (S : GraphCycle G)
    (hunique : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (N : ℕ) (hGN : G.vertexCount ≤ N) :
    ∃ (K : Type) (_ : PartialOrder K), Nonempty (AnnularSectionBags (AnnularLocalSection A) (tau N+1) K) := by
  obtain ⟨u,hu⟩ := A.inner.openDisk_isConnected.nonempty
  have hr : 0 < diskDepth N := by unfold diskDepth; omega
  rcases hplanar A (diskDepth N) hr u hu with h | hF
  · obtain ⟨K,hK,⟨D⟩⟩ := h
    letI : PartialOrder K := hK
    exact ⟨K,hK,⟨annularSectionBags_restore_parallel_loops _ D⟩⟩
  · obtain ⟨F⟩ := hF
    exact (annular_marked_nested_subsection_contradiction hdisk A T S hunique hT hTout N hGN u hu
      _ (annularSimpleEdgeRepresentatives_subset A.drawing.localEdges) F).elim

#print axioms annularSimpleSection_simple
#print axioms annularSectionBags_restore_parallel_loops
#print axioms annular_section_bags_of_simple_marked_extraction
end
end Q23.Repair
