import RepairCombingCutUniformSubdivisionParameters

open Set Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair

local notation "E" => Schoenflies.Plane
abbrev IndexedSliceEdge {β : Type*} (G : Graph E β) (n : ℕ) := ↑E(G) × Fin n

noncomputable def indexedSliceArc {β : Type*} {G : Graph E β} (n : ℕ)
    (a : β → ℝ → E) (q : IndexedSliceEdge G n) (t : ℝ) : E :=
  a q.1.val (indexedSplitTime n q.2 t)

noncomputable def indexedSliceGraph {β : Type*} (G : Graph E β) (n : ℕ) (a : β → ℝ → E) :
    Graph E (IndexedSliceEdge G n) where
  vertexSet := V(G) ∪ (range (fun e => indexedSliceArc n a e 0) ∪ range (fun e => indexedSliceArc n a e 1))
  IsLink e x y := (x = indexedSliceArc n a e 0 ∧ y = indexedSliceArc n a e 1) ∨
    (x = indexedSliceArc n a e 1 ∧ y = indexedSliceArc n a e 0)
  isLink_symm := by
    intro e _
    constructor
    intro x y h
    exact h.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h h'
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  left_mem_of_isLink := by
    intro e x y h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨_,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,rfl⟩)

theorem indexedSliceGraph_edgeSet {β : Type*} (G : Graph E β) (n : ℕ)
    (a : β → ℝ → E) : E(indexedSliceGraph G n a) = univ := by
  ext e
  exact iff_of_true ⟨_,_,Or.inl ⟨rfl,rfl⟩⟩ trivial

theorem indexedSliceArc_subset {β : Type*} {G : Graph E β} {n : ℕ} {a : β → ℝ → E}
    (q : IndexedSliceEdge G n) :
    Graph.edgeArc (indexedSliceArc n a) q ⊆ Graph.edgeArc a q.1.val := by
  rintro p ⟨t,ht,rfl⟩
  exact ⟨_,indexedSplitTime_mem q.2 ht,rfl⟩

private theorem indexedSlice_inj {β : Type*} {G : Graph E β} {n : ℕ} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) (q : IndexedSliceEdge G n) :
    InjOn (indexedSliceArc n a q) I := by
  intro t ht u hu eq
  have e := (h.edge_param q.1.property).2.1 (indexedSplitTime_mem q.2 ht)
    (indexedSplitTime_mem q.2 hu) eq
  rcases indexedSplitTime_eq_cases q.2 q.2 ht hu e with h|h|h
  · exact h.2
  · omega
  · omega

private theorem indexedSlice_endpoint_of_old_vertex {β : Type*}
    {G : Graph E β} {n : ℕ} {a : β → ℝ → E} (h : Graph.IsDrawing G a)
    (q : IndexedSliceEdge G n) {t : ℝ} (ht : t ∈ I)
    (pv : indexedSliceArc n a q t ∈ V(G)) : t = 0 ∨ t = 1 := by
  have hor := h.edge_param q.1.property
  have he : indexedSliceArc n a q t ∈ Graph.edgeArc a q.1.val :=
    indexedSliceArc_subset q ⟨t,ht,rfl⟩
  rcases h.vertex_mem_edgeArc hor.2.2 pv he with e|e
  · exact Or.inl (indexedSplitTime_eq_zero q.2 ht
      (hor.2.1 (indexedSplitTime_mem q.2 ht) zero_mem_I e))
  · exact Or.inr (indexedSplitTime_eq_one q.2 ht
      (hor.2.1 (indexedSplitTime_mem q.2 ht) one_mem_I e))

private theorem indexedSlices_inter_endpoint {β : Type*} {G : Graph E β} {n : ℕ} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) {q r : IndexedSliceEdge G n} (hqr : q ≠ r)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (e : indexedSliceArc n a q t = indexedSliceArc n a r s) :
    (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1) := by
  rcases q with ⟨b,i⟩
  rcases r with ⟨c,j⟩
  by_cases hbc : b = c
  · subst c
    have hij : i ≠ j := fun ee => hqr (ee ▸ rfl)
    have h' := (h.edge_param b.property).2.1 (indexedSplitTime_mem i ht) (indexedSplitTime_mem j hs) e
    rcases indexedSplitTime_eq_cases i j ht hs h' with he|he|he
    · exact (hij he.1).elim
    · exact ⟨Or.inr he.2.1,Or.inl he.2.2⟩
    · exact ⟨Or.inl he.2.1,Or.inr he.2.2⟩
  · have hb : b.val ≠ c.val := fun ee => hbc (Subtype.ext ee)
    have h1 := indexedSliceArc_subset (a := a) (n := n) (b,i) ⟨t,ht,rfl⟩
    have h2 := indexedSliceArc_subset (a := a) (n := n) (c,j) ⟨s,hs,rfl⟩
    have hv := (h.edge_inter b.property c.property hb h1 (e.symm ▸ h2)).1
    exact ⟨indexedSlice_endpoint_of_old_vertex h (b,i) ht hv,
      indexedSlice_endpoint_of_old_vertex h (c,j) hs (e ▸ hv)⟩

/-- A strict interior point of an indexed slice identifies that exact
label in any union of slice arcs, even when the two pieces share ends. -/
theorem indexedSliceInterior_unique {β : Type*} {G : Graph E β} {n : ℕ} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) {q r : IndexedSliceEdge G n} {t : ℝ} (ht : t ∈ I)
    (h0 : t ≠ 0) (h1 : t ≠ 1)
    (hm : indexedSliceArc n a q t ∈ Graph.edgeArc (indexedSliceArc n a) r) :
    q = r := by
  obtain ⟨s,hs,e⟩ := hm
  by_contra hne
  exact (indexedSlices_inter_endpoint h hne ht hs e.symm).1.elim h0 h1

/-- Uniformly cut every real drawn edge without redrawing it. A slice is
labelled by its original edge and integer slot, and only true endpoints
can coincide in the resulting plane graph. -/
theorem indexedSliceGraph_isDrawing {β : Type*} {G : Graph E β} {n : ℕ} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) : Graph.IsDrawing (indexedSliceGraph G n a) (indexedSliceArc n a) := by
  constructor
  · intro q _
    refine ⟨(h.edge_param q.1.property).1.comp ?_ (fun _ ht => indexedSplitTime_mem q.2 ht),
      indexedSlice_inj h q, Or.inl ⟨rfl,rfl⟩⟩
    unfold indexedSplitTime
    fun_prop
  · intro q x y p hxy hp he
    obtain ⟨t,ht,rfl⟩ := he
    have key (r : IndexedSliceEdge G n) {s : ℝ} (hs : s ∈ I)
        (e : indexedSliceArc n a r s = indexedSliceArc n a q t) (endS : s = 0 ∨ s = 1) :
        t = 0 ∨ t = 1 := by
      by_cases eq : q = r
      · subst r
        rwa [← indexedSlice_inj h q hs ht e]
      · exact (indexedSlices_inter_endpoint h eq ht hs e.symm).1
    have hT : t = 0 ∨ t = 1 := by
      rcases hp with old|⟨r,e⟩|⟨r,e⟩
      · exact indexedSlice_endpoint_of_old_vertex h q ht old
      · exact key r zero_mem_I e (Or.inl rfl)
      · exact key r one_mem_I e (Or.inr rfl)
    change (_ ∧ _ ∨ _ ∧ _) at hxy
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hT with rfl|rfl <;> simp
  · intro q r _ _ hqr p hp hq
    obtain ⟨t,ht,rfl⟩ := hp
    obtain ⟨s,hs,e⟩ := hq
    obtain ⟨t0,s0⟩ := indexedSlices_inter_endpoint h hqr ht hs e.symm
    have inc (b : IndexedSliceEdge G n) {u : ℝ} (hu : u = 0 ∨ u = 1) :
        (indexedSliceGraph G n a).Inc b (indexedSliceArc n a b u) := by
      rcases hu with rfl|rfl
      · exact ⟨_,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,Or.inr ⟨rfl,rfl⟩⟩
    exact ⟨(inc q t0).vertex_mem,inc q t0,e ▸ inc r s0⟩

/-- The uniform labelled subdivision occupies exactly the same old carrier. -/
theorem indexedSliceGraph_pointSet_eq {β : Type*} {G : Graph E β}
    {n : ℕ} (hn : 0 < n) (a : β → ℝ → E) :
    Graph.pointSet (indexedSliceGraph G n a) (indexedSliceArc n a) = Graph.pointSet G a := by
  ext p
  constructor
  · intro hp
    have carrier (q : IndexedSliceEdge G n) {t : ℝ} (ht : t ∈ I) :
        indexedSliceArc n a q t ∈ Graph.pointSet G a :=
      Graph.edgeArc_subset_pointSet q.1.property (indexedSliceArc_subset q ⟨t,ht,rfl⟩)
    rcases hp with (old|⟨r,rfl⟩|⟨r,rfl⟩)|edges
    · exact Graph.vertexSet_subset_pointSet old
    · exact carrier r zero_mem_I
    · exact carrier r one_mem_I
    · obtain ⟨q,_,t,ht,rfl⟩ := Set.mem_iUnion₂.mp edges
      exact carrier q ht
  · intro hp
    rcases hp with old|edges
    · exact Or.inl (Or.inl old)
    · obtain ⟨e,he,t,ht,rfl⟩ := Set.mem_iUnion₂.mp edges
      obtain ⟨j,s,hs,eq⟩ := indexedSplitTime_surj_onto hn ht
      apply Graph.edgeArc_subset_pointSet
        (show (⟨e,he⟩,j) ∈ E(indexedSliceGraph G n a) by rw [indexedSliceGraph_edgeSet]; exact mem_univ _)
      exact ⟨s,hs,congrArg (a e) eq⟩

end Q23.Repair
#print axioms Q23.Repair.indexedSliceGraph_isDrawing
#print axioms Q23.Repair.indexedSliceGraph_pointSet_eq
