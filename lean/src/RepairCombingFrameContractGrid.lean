import RepairCombingFrameContractSpec

namespace Q23.Repair.CombingSwitch

open Set

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}
variable (F : Frame R b hroom S selected) (Q : FramePhysicalQuotient F)

/-- The subdivision is a pathwise image, with no overwritten edge labels. -/
structure FrameLabelledGrid where
  grid : Grid43Subdivision Q.graph
  vertices : ∀ seg, (grid.segment seg).vertexSet = Q.q '' (F.segment seg).vertexSet
  starts : ∀ seg, (grid.segment seg).start = Q.q (F.segment seg).start
  finishes : ∀ seg, (grid.segment seg).finish = Q.q (F.segment seg).finish
  edges : ∀ seg e, e ∈ (grid.segment seg).edgeSet ↔ Q.edgeLabel e ∈ (F.segment seg).edgeSet

private theorem path_incident_mem (P : GraphPath G) (e : G.Edge) (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with h | h
  · exact ⟨⟨i.castSucc,h.1.symm⟩,⟨i.succ,h.2.symm⟩⟩
  · exact ⟨⟨i.succ,h.1.symm⟩,⟨i.castSucc,h.2.symm⟩⟩

private theorem path_edge_ne (P : GraphPath G) (e : G.Edge) (he : e ∈ P.edgeSet) :
    G.src e ≠ G.dst e := by
  obtain ⟨i,rfl⟩ := he
  have hne : P.vertex i.castSucc ≠ P.vertex i.succ := by
    intro h
    have h' := congrArg Fin.val (P.vertex_injective h)
    simp at h'
  rcases P.incidence i with h | h
  · intro he
    exact hne (h.1.symm.trans (he.trans h.2))
  · intro he
    exact hne (h.2.symm.trans (he.symm.trans h.1))

private theorem path_vertex_incident (P : GraphPath G) (hp : 0 < P.length)
    (v : G.Vertex) (hv : v ∈ P.vertexSet) :
    ∃ e ∈ P.edgeSet, v ∈ ({G.src e, G.dst e} : Set G.Vertex) := by
  obtain ⟨i,rfl⟩ := hv
  by_cases hi : i.val < P.length
  · let j : Fin P.length := ⟨i.val,hi⟩
    have hj : j.castSucc = i := Fin.ext rfl
    rcases P.incidence j with h | h
    · exact ⟨_,⟨j,rfl⟩,Or.inl (h.1.trans (congrArg P.vertex hj)).symm⟩
    · exact ⟨_,⟨j,rfl⟩,Or.inr (h.2.trans (congrArg P.vertex hj)).symm⟩
  · let j : Fin P.length := ⟨P.length-1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rcases P.incidence j with h | h
    · exact ⟨_,⟨j,rfl⟩,Or.inr (h.2.trans (congrArg P.vertex hj)).symm⟩
    · exact ⟨_,⟨j,rfl⟩,Or.inl (h.1.trans (congrArg P.vertex hj)).symm⟩

private theorem cycle_edge_ne (e : G.Edge) (he : e ∈ S.edgeSet) :
    G.src e ≠ G.dst e := by
  obtain ⟨i,rfl⟩ := he
  have hne : S.vertex i ≠ S.vertex (cycleNext S.length (by have := S.length_ge_two; omega) i) := by
    intro h
    have hi := congrArg Fin.val (S.vertex_injective h)
    simp only [cycleNext] at hi
    have hb := i.isLt
    have hlen := S.length_ge_two
    by_cases hh : i.val+1 < S.length
    · rw [Nat.mod_eq_of_lt hh] at hi
      omega
    · have heq : i.val+1 = S.length := by omega
      rw [heq,Nat.mod_self] at hi
      omega
  rcases S.incidence i with h | h
  · intro he
    exact hne (h.1.symm.trans (he.trans h.2))
  · intro he
    exact hne (h.2.symm.trans (he.symm.trans h.1))

private theorem segment_edge_not_contact (seg : Grid43Segment)
    (e : G.Edge) (he : e ∈ (F.segment seg).edgeSet) : e ∉ contactEdges F := by
  intro hc
  obtain ⟨n,hn⟩ := mem_iUnion.mp hc
  exact disjoint_left.mp (F.contact_segment_edge_disjoint n seg) hn he

private theorem labelled_edge_union {E : Set Q.graph.Edge} {L : Set G.Edge}
    (hl : ∀ e, e ∈ E ↔ Q.edgeLabel e ∈ L)
    (hs : ∀ e ∈ L, e ∉ contactEdges F ∧ G.src e ≠ G.dst e) :
    (⋃ f ∈ E, (Q.model.route f).edgeSet) = L := by
  ext e
  simp only [mem_iUnion, Q.route_edges, mem_singleton_iff]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (hl f).mp hf
  · intro he
    obtain ⟨f,hf⟩ := (Q.edge_survives e).mpr (hs e he)
    exact ⟨f,(hl f).mpr (hf.symm ▸ he),hf.symm⟩

private theorem labelled_vertex_union {E : Set Q.graph.Edge} {L : Set G.Edge}
    (hl : ∀ e, e ∈ E ↔ Q.edgeLabel e ∈ L)
    (hs : ∀ e ∈ L, e ∉ contactEdges F ∧ G.src e ≠ G.dst e) :
    (⋃ f ∈ E, (Q.model.route f).vertexSet) =
      {v | ∃ e ∈ L, v ∈ ({G.src e, G.dst e} : Set G.Vertex)} := by
  ext v
  simp only [mem_iUnion, Q.route_vertices, mem_setOf_eq]
  constructor
  · rintro ⟨f,hf,hv⟩
    exact ⟨Q.edgeLabel f,(hl f).mp hf,hv⟩
  · rintro ⟨e,he,hv⟩
    obtain ⟨f,hf⟩ := (Q.edge_survives e).mpr (hs e he)
    exact ⟨f,(hl f).mpr (hf.symm ▸ he),hf.symm ▸ hv⟩

theorem frame_grid_image_of_labelled (B : FrameLabelledGrid F Q) :
    Nonempty (FrameGridImage F Q) := by
  refine ⟨⟨B.grid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨hx,seg,hseg⟩
      rw [B.vertices] at hseg
      obtain ⟨v,hv,rfl⟩ := hseg
      have hS := (Q.source_vertex_iff v).mp hx
      cases seg with
      | vertical r c => exact ⟨r,c,(B.vertices _).symm ▸ ⟨v,hv,rfl⟩⟩
      | horizontal r c =>
        let p := F.segment (.horizontal r c)
        have h : v ∈ ({p.start,p.finish} : Set G.Vertex) := by
          have hv' : v ∈ S.vertexSet ∩ p.vertexSet := ⟨hS,hv⟩
          rw [show S.vertexSet ∩ p.vertexSet = {p.start,p.finish} from
            F.source_segment_vertices (.horizontal r c)] at hv'
          exact hv' 
        have hn (n : Grid43Node) : ∃ r' : Fin 3,
            B.grid.node n ∈ (B.grid.segment (.vertical r' n.2)).vertexSet := by
          obtain ⟨i,j⟩ := n
          fin_cases i
          all_goals
            first
            | exact ⟨0,⟨0,B.grid.segment_start _⟩⟩
            | exact ⟨1,⟨0,B.grid.segment_start _⟩⟩
            | exact ⟨2,⟨0,B.grid.segment_start _⟩⟩
            | exact ⟨2,⟨Fin.last _,B.grid.segment_finish _⟩⟩
        have hmem : ∀ w, w = p.start ∨ w = p.finish → Q.q w ∈ B.grid.columnVertices := by
          intro w hw
          rcases hw with hw | hw
          · subst w
            rw [← B.starts, B.grid.segment_start]
            obtain ⟨i,hi⟩ := hn (Grid43Segment.first (.horizontal r c))
            exact ⟨i,_,hi⟩
          · subst w
            rw [← B.finishes, B.grid.segment_finish]
            obtain ⟨i,hi⟩ := hn (Grid43Segment.last (.horizontal r c))
            exact ⟨i,_,hi⟩
        exact hmem _ (by simpa using h)
    · rintro ⟨r,c,hx⟩
      refine ⟨?_,.vertical r c,hx⟩
      rw [B.vertices] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      apply (Q.source_vertex_iff v).mpr
      have h : v ∈ S.vertexSet ∩ (F.segment (.vertical r c)).vertexSet := by
        rw [F.source_segment_vertices]
        exact hv
      exact h.1
  · ext e
    constructor
    · rintro ⟨he,seg,hs⟩
      have hS := (Q.source_edge_iff e).mp he
      have hseg := (B.edges seg e).mp hs
      cases seg with
      | vertical r c => exact ⟨r,c,hs⟩
      | horizontal r c =>
        have h : Q.edgeLabel e ∈ S.edgeSet ∩ (F.segment (.horizontal r c)).edgeSet :=
          ⟨hS,hseg⟩
        rw [F.source_segment_edges] at h
        exact h.elim
    · rintro ⟨r,c,he⟩
      refine ⟨(Q.source_edge_iff e).mpr ?_,.vertical r c,he⟩
      have h : Q.edgeLabel e ∈ S.edgeSet ∩ (F.segment (.vertical r c)).edgeSet := by
        rw [F.source_segment_edges]
        exact (B.edges _ _).mp he
      exact h.1
  · rintro x ⟨seg,hx⟩
    rw [B.vertices] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨v,Or.inr (mem_iUnion.mpr ⟨seg,hv⟩),rfl⟩
  · intro seg
    have hs (e : G.Edge) (he : e ∈ (F.segment seg).edgeSet) :
        e ∉ contactEdges F ∧ G.src e ≠ G.dst e :=
      ⟨segment_edge_not_contact F seg e he,path_edge_ne _ e he⟩
    rw [labelled_vertex_union F Q (B.edges seg) hs]
    ext v
    constructor
    · rintro ⟨e,he,hv⟩
      have h := path_incident_mem _ e he
      rcases hv with hv | hv
      · exact (show v = G.src e from hv) ▸ h.1
      · exact (show v = G.dst e from hv) ▸ h.2
    · exact path_vertex_incident _ (F.segment_positive seg) v
  · intro seg
    exact labelled_edge_union F Q (B.edges seg) (fun e he =>
      ⟨segment_edge_not_contact F seg e he,path_edge_ne _ e he⟩)
  · have hl (e : Q.graph.Edge) :
        e ∈ Q.source.edgeSet \ B.grid.edges ↔ Q.edgeLabel e ∈ F.exteriorEdges := by
      rw [Frame.exteriorEdges, mem_diff, mem_diff, Q.source_edge_iff]
      have h : e ∈ B.grid.edges ↔ ∃ i, Q.edgeLabel e ∈ (F.segment i).edgeSet := by
        change (∃ i, e ∈ (B.grid.segment i).edgeSet) ↔ _
        simp only [B.edges]
      change (Q.edgeLabel e ∈ S.edgeSet ∧ ¬ e ∈ B.grid.edges) ↔ _
      rw [h]
      simp only [Frame.edges, mem_union, mem_iUnion, not_or]
      exact and_congr_right fun _ => ⟨fun h => ⟨by
        simpa [contactEdges, not_exists] using ((Q.edge_survives _).mp ⟨e,rfl⟩).1,h⟩,
        fun h => h.2⟩
    rw [labelled_vertex_union F Q hl (fun e he =>
      ⟨fun hc => he.2 (Or.inl hc),cycle_edge_ne e he.1⟩)]
    ext v
    constructor
    · rintro ⟨e,he,hv | hv⟩
      · exact ⟨e,he,Or.inl hv.symm⟩
      · exact ⟨e,he,Or.inr hv.symm⟩
    · rintro ⟨e,he,hv | hv⟩
      · exact ⟨e,he,Or.inl hv.symm⟩
      · exact ⟨e,he,Or.inr hv.symm⟩
  · have hl (e : Q.graph.Edge) :
        e ∈ Q.source.edgeSet \ B.grid.edges ↔ Q.edgeLabel e ∈ F.exteriorEdges := by
      rw [Frame.exteriorEdges, mem_diff, mem_diff, Q.source_edge_iff]
      have h : e ∈ B.grid.edges ↔ ∃ i, Q.edgeLabel e ∈ (F.segment i).edgeSet := by
        change (∃ i, e ∈ (B.grid.segment i).edgeSet) ↔ _
        simp only [B.edges]
      change (Q.edgeLabel e ∈ S.edgeSet ∧ ¬ e ∈ B.grid.edges) ↔ _
      rw [h]
      simp only [Frame.edges, mem_union, mem_iUnion, not_or]
      exact and_congr_right fun _ => ⟨fun h => ⟨by
        simpa [contactEdges, not_exists] using ((Q.edge_survives _).mp ⟨e,rfl⟩).1,h⟩,
        fun h => h.2⟩
    exact labelled_edge_union F Q hl (fun e he =>
      ⟨fun hc => he.2 (Or.inl hc),cycle_edge_ne e he.1⟩)

end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.frame_grid_image_of_labelled
