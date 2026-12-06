import RepairDryWellPreparationPendantInput
import RepairPathOps

open Set
namespace Q23.Repair
namespace PendantGraphInput

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {I : Type} [Finite I]
variable (P : PendantGraphInput D I)

private theorem oldVertex_eq_iff (v w : InteriorVertices D) :
    P.oldVertex v = P.oldVertex w ↔ v.val = w.val :=
  ⟨fun h => congrArg Subtype.val (P.oldVertex_injective h),
    fun h => congrArg P.oldVertex (Subtype.ext h)⟩

theorem leafVertex_injective : Function.Injective P.leafVertex := by
  intro i j h
  exact Sum.inr.inj ((vertexCode (D:=D) (I:=I)).injective h)

noncomputable def liftOldPath (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected)
    (hV : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk) : GraphPath P.graph where
  length := Q.length
  vertex i := P.oldVertex ⟨Q.vertex i,hV _ ⟨i,rfl⟩⟩
  edge i := P.oldEdge ⟨Q.edge i,hE ⟨i,rfl⟩⟩
  vertex_injective := fun _ _ h => Q.vertex_injective ((P.oldVertex_eq_iff _ _).mp h)
  incidence := by
    intro i
    unfold FiniteMultigraph.Incident
    rw [P.src_old,P.dst_old]
    rcases Q.incidence i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨congrArg P.oldVertex (Subtype.ext h₁),congrArg P.oldVertex (Subtype.ext h₂)⟩
    · exact Or.inr ⟨congrArg P.oldVertex (Subtype.ext h₁),congrArg P.oldVertex (Subtype.ext h₂)⟩

@[simp] theorem liftOldPath_start (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected) (hV) :
    (P.liftOldPath Q hE hV).start = P.oldVertex ⟨Q.start,hV _ ⟨0,rfl⟩⟩ := rfl
@[simp] theorem liftOldPath_finish (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected) (hV) :
    (P.liftOldPath Q hE hV).finish = P.oldVertex ⟨Q.finish,hV _ ⟨Fin.last _,rfl⟩⟩ := rfl

theorem liftOldPath_vertices (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected) (hV) :
    (P.liftOldPath Q hE hV).vertexSet = P.oldVertex '' {v | v.val ∈ Q.vertexSet} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Q.vertex i,hV _ ⟨i,rfl⟩⟩,⟨i,rfl⟩,rfl⟩
  · rintro ⟨v,⟨i,hi⟩,rfl⟩
    exact ⟨i, congrArg P.oldVertex (Subtype.ext hi)⟩

theorem liftOldPath_edges (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected) (hV) :
    (P.liftOldPath Q hE hV).edgeSet = P.oldEdge '' {e | e.val ∈ Q.edgeSet} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Q.edge i,hE ⟨i,rfl⟩⟩,⟨i,rfl⟩,rfl⟩
  · rintro ⟨v,⟨i,hi⟩,rfl⟩
    exact ⟨i, congrArg P.oldEdge (Subtype.ext hi)⟩

private theorem onePath_exists {F : FiniteMultigraph} (e : F.Edge) (v w : F.Vertex)
    (hvw : v ≠ w) (he : F.Incident e v w) :
    ∃ R : GraphPath F, R.start = v ∧ R.finish = w ∧
      R.vertexSet = {v,w} ∧ R.edgeSet = {e} := by
  let R : GraphPath F := {
    length := 1
    vertex := ![v,w]
    edge := fun _ => e
    vertex_injective := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    incidence := by
      intro i
      fin_cases i
      exact he
  }
  refine ⟨R,rfl,rfl,?_,?_⟩
  · ext z
    change (∃ j : Fin 2, ![v,w] j = z) ↔ z ∈ ({v,w} : Set F.Vertex)
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · intro hz
      rcases (show z = v ∨ z = w by simpa using hz) with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  · ext e'
    change (∃ _ : Fin 1, e = e') ↔ e' ∈ ({e} : Set F.Edge)
    simp [eq_comm]

/-- Add the actual two chosen degree-one edges to a branch; preserves
the entire old path, including when it is the original singleton. -/
theorem exists_extendOldPath (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected) (hV)
    (i j : I) (hij : i ≠ j) (hi : P.base i = Q.start) (hj : P.base j = Q.finish) :
    ∃ R : GraphPath P.graph, R.start = P.leafVertex i ∧ R.finish = P.leafVertex j ∧
      R.vertexSet = (P.liftOldPath Q hE hV).vertexSet ∪ {P.leafVertex i, P.leafVertex j} ∧
      R.edgeSet = (P.liftOldPath Q hE hV).edgeSet ∪ {P.leafEdge i, P.leafEdge j} := by
  let H := P.liftOldPath Q hE hV
  have hsi : P.graph.src (P.leafEdge i) = H.start := by
    rw [P.src_leaf,P.liftOldPath_start]
    exact congrArg P.oldVertex (Subtype.ext hi)
  have hsj : P.graph.src (P.leafEdge j) = H.finish := by
    rw [P.src_leaf,P.liftOldPath_finish]
    exact congrArg P.oldVertex (Subtype.ext hj)
  have oldNotLeaf (k : I) : P.leafVertex k ∉ H.vertexSet := by
    rw [P.liftOldPath_vertices]
    rintro ⟨v,_,he⟩
    exact P.old_ne_leaf v k he
  obtain ⟨U,hU0,hU1,hUV,hUE⟩ :=
    onePath_exists (P.leafEdge i) (P.leafVertex i) H.start
      (by rw [← hsi,P.src_leaf]; exact (P.old_ne_leaf _ _).symm)
      (Or.inr ⟨hsi,P.dst_leaf i⟩)
  obtain ⟨V,hV0,hV1,hVV,hVE⟩ :=
    onePath_exists (P.leafEdge j) H.finish (P.leafVertex j)
      (by rw [← hsj,P.src_leaf]; exact P.old_ne_leaf _ _)
      (Or.inl ⟨hsj,P.dst_leaf j⟩)
  have hstart : H.start ∈ H.vertexSet := ⟨0,rfl⟩
  have hend : H.finish ∈ H.vertexSet := ⟨Fin.last _,rfl⟩
  have hUH : U.vertexSet ∩ H.vertexSet = {U.finish} := by
    rw [hU1,hUV]
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl|rfl,h⟩
      · exact (oldNotLeaf i h).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl,hstart⟩
  obtain ⟨M,_,hM0,hM1,hMV,hME⟩ := graphPath_concat_exists U H hU1 hUH
  have hMVinter : M.vertexSet ∩ V.vertexSet = {M.finish} := by
    rw [hMV,hVV,hM1,hUV]
    ext z
    simp only [mem_union, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz,rfl|rfl⟩
      · rfl
      · rcases hz with (hh|hh)|hh
        · exact (hij (P.leafVertex_injective hh.symm)).elim
        · exact (oldNotLeaf j (hh.symm ▸ hstart)).elim
        · exact (oldNotLeaf j hh).elim
    · rintro rfl
      exact ⟨Or.inr hend,Or.inl rfl⟩
  obtain ⟨R,_,hR0,hR1,hRV,hRE⟩ :=
    graphPath_concat_exists M V (hM1.trans hV0.symm) hMVinter
  refine ⟨R,hR0.trans (hM0.trans hU0),hR1.trans hV1,?_,?_⟩
  · rw [hRV,hMV,hUV,hVV]
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    have hs : z = H.start → z ∈ H.vertexSet := fun h => h.symm ▸ hstart
    have he : z = H.finish → z ∈ H.vertexSet := fun h => h.symm ▸ hend
    tauto
  · rw [hRE,hME,hUE,hVE]
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto

#print axioms liftOldPath
#print axioms exists_extendOldPath
end PendantGraphInput
end Q23.Repair
