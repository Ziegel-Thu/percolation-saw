import RepairDryWellPreparationPendantAssembly
import RepairLinkageCostData
import RepairDrawingPathInclusion

open Set
namespace Q23.Repair
namespace PendantGraphInput

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {I : Type} [Finite I]
variable (P : PendantGraphInput D I)

private def oldBase (i : I) : InteriorVertices D :=
  ⟨P.base i,boundary_closed (P.anchor i)⟩

private theorem leaf_other {i : I} {e : P.graph.Edge} {v : P.graph.Vertex}
    (h : P.graph.Incident e (P.leafVertex i) v) :
    e = P.leafEdge i ∧ v = P.oldVertex (P.oldBase i) := by
  have he : e = P.leafEdge i := (P.leafVertex_only_incident i e).1
    (h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  subst e
  rw [FiniteMultigraph.Incident,P.src_leaf,P.dst_leaf] at h
  exact ⟨rfl,h.elim (fun h => (P.old_ne_leaf _ _ h.1).elim) (fun h => h.1.symm)⟩

private theorem project_incident_symm {F : FiniteMultigraph} {e : F.Edge} {a b : F.Vertex}
    (h : F.Incident e a b) : F.Incident e b a :=
  h.elim Or.inr Or.inl

private theorem leaf_free_internal (R : GraphPath P.graph)
    (t : Fin (R.length+1)) (hpos : 0 < t.val) (hlt : t.val < R.length) :
    ∃ v, R.vertex t = P.oldVertex v := by
  let E : InteriorVertices D ⊕ I ≃ Fin P.graph.vertexCount := vertexCode
  cases he : E.symm (R.vertex t) with
  | inl v => exact ⟨v,(E.apply_symm_apply _).symm.trans (congrArg E he)⟩
  | inr i =>
    have hleaf : R.vertex t = P.leafVertex i :=
      (E.apply_symm_apply _).symm.trans (congrArg E he)
    let a : Fin R.length := ⟨t.val-1,by omega⟩
    let b : Fin R.length := ⟨t.val,hlt⟩
    have hat : a.succ = t := Fin.ext (by simp [a]; omega)
    have hbt : b.castSucc = t := Fin.ext rfl
    have hl := (P.leaf_other (project_incident_symm (by
      simpa only [hat,hleaf] using R.incidence a))).2
    have hr := (P.leaf_other (by simpa only [hbt,hleaf] using R.incidence b)).2
    have hh := congrArg Fin.val (R.vertex_injective (hl.trans hr.symm))
    change t.val-1 = t.val+1 at hh
    omega

private theorem old_between_old {e : P.graph.Edge} {v w : InteriorVertices D}
    (h : P.graph.Incident e (P.oldVertex v) (P.oldVertex w)) :
    ∃ f, e = P.oldEdge f := by
  cases he : P.edgeCode.symm e with
  | inl f => exact ⟨f,(P.edgeCode.apply_symm_apply e).symm.trans (congrArg P.edgeCode he)⟩
  | inr i =>
    have hh : e = P.leafEdge i :=
      (P.edgeCode.apply_symm_apply e).symm.trans (congrArg P.edgeCode he)
    subst e
    rw [FiniteMultigraph.Incident,P.dst_leaf] at h
    exact (h.elim (fun h => P.old_ne_leaf _ _ h.2.symm)
      (fun h => P.old_ne_leaf _ _ h.2.symm)).elim

/-- A path with specified distinct pendant endpoints consists of the two
prescribed leaf edges and an old path between their attachment vertices.
The old path can be a singleton; all support identities are exact. -/
theorem exists_projectPendantPath
    (A : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val))
    (R : GraphPath P.graph) (i j : I) (hij : i ≠ j)
    (hs : R.start = P.leafVertex i) (ht : R.finish = P.leafVertex j) :
    ∃ (Q : GraphPath G) (hE : Q.edgeSet ⊆ P.selected)
      (hV : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk),
      Q.start = P.base i ∧ Q.finish = P.base j ∧ Q.length + 2 = R.length ∧
      R.vertexSet = (P.liftOldPath Q hE hV).vertexSet ∪ {P.leafVertex i,P.leafVertex j} ∧
      R.edgeSet = (P.liftOldPath Q hE hV).edgeSet ∪ {P.leafEdge i,P.leafEdge j} ∧
      (P.drawing A).pathImage R ∩ D.disk.closedDisk = D.drawing.pathImage Q := by
  classical
  have hpos : 0 < R.length := by
    by_contra! hn
    have hlast : Fin.last R.length = 0 := Fin.ext (by simp; omega)
    have hEq : R.finish = R.start := congrArg R.vertex hlast
    exact hij (P.leafVertex_injective (hs.symm.trans (hEq.symm.trans ht)))
  let e₀ : Fin R.length := ⟨0,hpos⟩
  let e₁ : Fin R.length := ⟨R.length-1,by omega⟩
  have hE₀ : e₀.castSucc = 0 := Fin.ext rfl
  have hE₁ : e₁.succ = Fin.last R.length := Fin.ext (by simp [e₁]; omega)
  have left := P.leaf_other (i:=i) (by
    simpa only [hE₀,show R.vertex 0 = P.leafVertex i from hs] using R.incidence e₀)
  have right := P.leaf_other (i:=j) (project_incident_symm (by
    simpa only [hE₁,show R.vertex (Fin.last R.length) = P.leafVertex j from ht]
      using R.incidence e₁))
  have htwo : 2 ≤ R.length := by
    by_contra! hn
    have he : e₀.succ = Fin.last R.length := Fin.ext (by simp [e₀]; omega)
    exact P.old_ne_leaf _ _ (left.2.symm.trans ((congrArg R.vertex he).trans ht))
  let h := R.length-2
  let vIdx : Fin (h+1) → Fin (R.length+1) := fun k => ⟨k.val+1,by
    have := k.isLt
    dsimp [h] at *
    omega⟩
  let eIdx : Fin h → Fin R.length := fun k => ⟨k.val+1,by
    have := k.isLt
    dsimp [h] at *
    omega⟩
  have vOld (k : Fin (h+1)) : ∃ v, R.vertex (vIdx k) = P.oldVertex v := by
    apply P.leaf_free_internal
    · dsimp [vIdx]; omega
    · have := k.isLt
      dsimp [vIdx,h] at *
      omega
  choose V hV using vOld
  have edgeEndpoints (k : Fin h) :
      vIdx k.castSucc = (eIdx k).castSucc ∧ vIdx k.succ = (eIdx k).succ :=
    ⟨Fin.ext rfl,Fin.ext (by simp [vIdx,eIdx])⟩
  have eOld (k : Fin h) : ∃ e, R.edge (eIdx k) = P.oldEdge e := by
    have hr := R.incidence (eIdx k)
    rw [← (edgeEndpoints k).1,← (edgeEndpoints k).2,hV k.castSucc,hV k.succ] at hr
    exact P.old_between_old hr
  choose E hE using eOld
  let U : GraphPath P.graph := {
    length := h
    vertex := R.vertex ∘ vIdx
    edge := R.edge ∘ eIdx
    vertex_injective := R.vertex_injective.comp (by
      intro a b hab
      have hh := congrArg Fin.val hab
      apply Fin.ext
      change a.val+1 = b.val+1 at hh
      omega)
    incidence := by
      intro k
      change P.graph.Incident (R.edge (eIdx k)) (R.vertex (vIdx k.castSucc)) (R.vertex (vIdx k.succ))
      rw [(edgeEndpoints k).1,(edgeEndpoints k).2]
      exact R.incidence _ }
  have hUc : (P.drawing A).pathImage U ⊆ D.disk.closedDisk := by
    intro z hz
    rcases hz with ⟨_,⟨k,rfl⟩,rfl⟩ | hz
    · change (P.drawing A).vertexPoint (R.vertex (vIdx k)) ∈ D.disk.closedDisk
      rw [hV k]
      change P.point A (P.oldVertex _) ∈ D.disk.closedDisk
      rw [P.point_old]
      exact (V k).property
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨heU,hz⟩ := mem_iUnion.mp he
      obtain ⟨k,rfl⟩ := heU
      change z ∈ (P.drawing A).edgeImage (R.edge (eIdx k)) at hz
      rw [hE k,P.drawing_edgeImage_old A] at hz
      exact D.edges_in_disk _ (P.selected_local (E k).property) hz
  obtain ⟨Q,hQE,hQV,hLen,hQs,hQt,hQvs,hQes,hQim⟩ := P.exists_projectOldPath A U hUc
  have hvs : R.vertexSet = U.vertexSet ∪ {P.leafVertex i,P.leafVertex j} := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      by_cases hk0 : k.val = 0
      · have he : k = 0 := Fin.ext hk0
        exact Or.inr (Or.inl ((congrArg R.vertex he).trans hs))
      by_cases hkl : k.val = R.length
      · have he : k = Fin.last _ := Fin.ext hkl
        exact Or.inr (Or.inr ((congrArg R.vertex he).trans ht))
      · left
        have := k.isLt
        let s : Fin (h+1) := ⟨k.val-1,by dsimp [h]; omega⟩
        exact ⟨s,congrArg R.vertex (Fin.ext (by simp [vIdx,s]; omega))⟩
    · rintro (⟨k,rfl⟩ | hz)
      · exact ⟨vIdx k,rfl⟩
      · rcases (show z = P.leafVertex i ∨ z = P.leafVertex j from hz) with h|h
        · exact ⟨0,hs.trans h.symm⟩
        · exact ⟨Fin.last _,ht.trans h.symm⟩
  have hes : R.edgeSet = U.edgeSet ∪ {P.leafEdge i,P.leafEdge j} := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      by_cases hk0 : k.val = 0
      · have he : k = e₀ := Fin.ext hk0
        exact Or.inr (Or.inl ((congrArg R.edge he).trans left.1))
      by_cases hkl : k.val = R.length-1
      · have he : k = e₁ := Fin.ext hkl
        exact Or.inr (Or.inr ((congrArg R.edge he).trans right.1))
      · left
        have := k.isLt
        let s : Fin h := ⟨k.val-1,by dsimp [h]; omega⟩
        exact ⟨s,congrArg R.edge (Fin.ext (by simp [eIdx,s]; omega))⟩
    · rintro (⟨k,rfl⟩ | hz)
      · exact ⟨eIdx k,rfl⟩
      · rcases (show z = P.leafEdge i ∨ z = P.leafEdge j from hz) with h|h
        · exact ⟨e₀,left.1.trans h.symm⟩
        · exact ⟨e₁,right.1.trans h.symm⟩
  have hs' : Q.start = P.base i := by
    change P.oldVertex _ = U.start at hQs
    have he : U.start = R.vertex e₀.succ := congrArg R.vertex (Fin.ext rfl)
    exact congrArg Subtype.val (P.oldVertex_injective (hQs.trans (he.trans left.2)))
  have hf' : Q.finish = P.base j := by
    change P.oldVertex _ = U.finish at hQt
    have he : U.finish = R.vertex e₁.castSucc := congrArg R.vertex (Fin.ext (by
      simp [U,vIdx,h,e₁]
      omega))
    exact congrArg Subtype.val (P.oldVertex_injective (hQt.trans (he.trans right.2)))
  rw [← hQvs] at hvs
  rw [← hQes] at hes
  refine ⟨Q,hQE,hQV,hs',hf',?_,hvs,hes,?_⟩
  · change Q.length = h at hLen
    dsimp [h] at hLen
    omega
  · exact P.extendedPath_clip_eq A Q hQE hQV (hQim ▸ hUc)
      i j hs'.symm hf'.symm R hvs hes

#print axioms exists_projectPendantPath

variable {r : ℕ} {C : NestedJordanCycles D r} {S : GraphCycle G}

/-- Projection remembers the original branch order, with total endpoint and
physical-edge bookkeeping for every arbitrary same-pairing replacement. -/
structure ReplacementProjection (Y : ActualConvexInputs C S)
    (K : PathLinkage Y.input.graph) where
  index : Fin Y.branches.count ≃ Fin K.count
  path : Fin Y.branches.count → GraphPath G
  disjoint_paths : ∀ i j, i ≠ j → Disjoint (path i).vertexSet (path j).vertexSet
  start_eq : ∀ i, (path i).start = (Y.branches.path i).start
  finish_eq : ∀ i, (path i).finish = (Y.branches.path i).finish
  edge_selected : ∀ i, (path i).edgeSet ⊆ Y.input.selected
  all_vertices_closed : ∀ i v, v ∈ (path i).vertexSet → D.drawing.vertexPoint v ∈ D.disk.closedDisk
  vertex_support : ∀ i, (K.path (index i)).vertexSet =
    (Y.input.liftOldPath (path i) (edge_selected i) (all_vertices_closed i)).vertexSet ∪
      {Y.input.leafVertex (i,false),Y.input.leafVertex (i,true)}
  edge_support : ∀ i, (K.path (index i)).edgeSet =
    (Y.input.liftOldPath (path i) (edge_selected i) (all_vertices_closed i)).edgeSet ∪
      {Y.input.leafEdge (i,false),Y.input.leafEdge (i,true)}
  clip_eq : ∀ i, Y.ambient.drawing.pathImage (K.path (index i)) ∩ D.disk.closedDisk =
    D.drawing.pathImage (path i)

def ReplacementProjection.toLinkage {Y : ActualConvexInputs C S}
    {K : PathLinkage Y.input.graph} (R : ReplacementProjection Y K) : PathLinkage G :=
  ⟨Y.branches.count,R.path,R.disjoint_paths⟩

theorem ReplacementProjection.samePairing {Y : ActualConvexInputs C S}
    {K : PathLinkage Y.input.graph} (R : ReplacementProjection Y K) :
    SameLinkagePairing Y.branches R.toLinkage :=
  ⟨Equiv.refl _,fun i => Or.inl ⟨(R.start_eq i).symm,(R.finish_eq i).symm⟩⟩

theorem ReplacementProjection.old_edge_mem_iff {Y : ActualConvexInputs C S}
    {K : PathLinkage Y.input.graph} (R : ReplacementProjection Y K)
    (i : Fin Y.branches.count) (e : Y.input.selected) :
    Y.input.oldEdge e ∈ (K.path (R.index i)).edgeSet ↔ e.val ∈ (R.path i).edgeSet := by
  rw [R.edge_support,Y.input.liftOldPath_edges]
  constructor
  · rintro (⟨f,hf,he⟩ | h)
    · have he' := Sum.inl.inj (Y.input.edgeCode.injective he)
      exact he' ▸ hf
    · rcases h with h|h
      · cases Y.input.edgeCode.injective (show Y.input.oldEdge e = Y.input.leafEdge (i,false) from h)
      · cases Y.input.edgeCode.injective (show Y.input.oldEdge e = Y.input.leafEdge (i,true) from h)
  · intro h
    exact Or.inl ⟨e,h,rfl⟩

/-- Any auxiliary linkage retaining the original leaf pairing projects,
after possible reorientation, to a disjoint linkage in original branch order. -/
theorem ActualConvexInputs.exists_replacementProjection (Y : ActualConvexInputs C S)
    (K : PathLinkage Y.input.graph) (hpair : SameLinkagePairing Y.linkage K) :
    Nonempty (ReplacementProjection Y K) := by
  obtain ⟨σ,hσ⟩ := hpair
  let τ := Y.index.trans σ
  have per_branch (i : Fin Y.branches.count) :
      ∃ (Q : GraphPath G) (hE : Q.edgeSet ⊆ Y.input.selected)
        (hV : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk),
        Q.start = (Y.branches.path i).start ∧ Q.finish = (Y.branches.path i).finish ∧
        (K.path (τ i)).vertexSet = (Y.input.liftOldPath Q hE hV).vertexSet ∪
          {Y.input.leafVertex (i,false),Y.input.leafVertex (i,true)} ∧
        (K.path (τ i)).edgeSet = (Y.input.liftOldPath Q hE hV).edgeSet ∪
          {Y.input.leafEdge (i,false),Y.input.leafEdge (i,true)} ∧
        Y.ambient.drawing.pathImage (K.path (τ i)) ∩ D.disk.closedDisk =
          D.drawing.pathImage Q := by
    let P := Y.input
    let Z := K.path (τ i)
    have hne : (i,false) ≠ (i,true) := fun h => Bool.false_ne_true (congrArg Prod.snd h)
    have hs : P.base (i,false) = (Y.branches.path i).start := rfl
    have hf : P.base (i,true) = (Y.branches.path i).finish := rfl
    have orient : (Z.start = P.leafVertex (i,false) ∧ Z.finish = P.leafVertex (i,true)) ∨
        (Z.finish = P.leafVertex (i,false) ∧ Z.start = P.leafVertex (i,true)) := by
      have h := hσ (Y.index i)
      rcases h with ⟨hs',hf'⟩|⟨hs',hf'⟩
      · exact Or.inl ⟨hs'.symm.trans (Y.has_leaves i).1,hf'.symm.trans (Y.has_leaves i).2⟩
      · exact Or.inr ⟨hs'.symm.trans (Y.has_leaves i).1,hf'.symm.trans (Y.has_leaves i).2⟩
    have project (U : GraphPath Y.input.graph)
        (huS : U.start = P.leafVertex (i,false)) (huF : U.finish = P.leafVertex (i,true))
        (huV : U.vertexSet = Z.vertexSet) (huE : U.edgeSet = Z.edgeSet) :
        ∃ (Q : GraphPath G) (hE : Q.edgeSet ⊆ Y.input.selected)
          (hV : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk),
          Q.start = (Y.branches.path i).start ∧ Q.finish = (Y.branches.path i).finish ∧
          Z.vertexSet = (Y.input.liftOldPath Q hE hV).vertexSet ∪
            {Y.input.leafVertex (i,false),Y.input.leafVertex (i,true)} ∧
          Z.edgeSet = (Y.input.liftOldPath Q hE hV).edgeSet ∪
            {Y.input.leafEdge (i,false),Y.input.leafEdge (i,true)} ∧
          Y.ambient.drawing.pathImage Z ∩ D.disk.closedDisk = D.drawing.pathImage Q := by
      obtain ⟨Q,hQE,hQV,hQS,hQF,_,hU₁,hU₂,hU₃⟩ :=
        P.exists_projectPendantPath Y.arcs U (i,false) (i,true) hne huS huF
      refine ⟨Q,hQE,hQV,hQS.trans hs,hQF.trans hf,huV.symm.trans hU₁,huE.symm.trans hU₂,?_⟩
      rw [Y.drawing_eq]
      unfold LocalDrawing.pathImage at hU₃ ⊢
      rw [huV,huE] at hU₃
      exact hU₃
    rcases orient with ⟨hZ₁,hZ₂⟩|⟨hZ₁,hZ₂⟩
    · exact project Z hZ₁ hZ₂ rfl rfl
    · obtain ⟨U,_,hU₁,hU₂,hU₃,hU₄⟩ := graphPath_reverse_exists Z
      exact project U (hU₁.trans hZ₁) (hU₂.trans hZ₂) hU₃ hU₄
  choose Q hE hV hS hF hVs hEs hClip using per_branch
  have disj (i j : Fin Y.branches.count) (hij : i ≠ j) :
      Disjoint (Q i).vertexSet (Q j).vertexSet := by
    refine disjoint_left.mpr fun v hi hj => ?_
    let u : InteriorVertices D := ⟨v,hV i v hi⟩
    have hvI : Y.input.oldVertex u ∈ (K.path (τ i)).vertexSet := by
      rw [hVs,Y.input.liftOldPath_vertices]
      exact Or.inl ⟨u,hi,rfl⟩
    have hvJ : Y.input.oldVertex u ∈ (K.path (τ j)).vertexSet := by
      rw [hVs,Y.input.liftOldPath_vertices]
      exact Or.inl ⟨u,hj,rfl⟩
    exact disjoint_left.mp (K.disjoint_vertices _ _ (fun h => hij (τ.injective h))) hvI hvJ
  exact ⟨⟨τ,Q,disj,hS,hF,hE,hV,hVs,hEs,hClip⟩⟩

theorem ReplacementProjection.all_old_edges_mem_iff {Y : ActualConvexInputs C S}
    {K : PathLinkage Y.input.graph} (R : ReplacementProjection Y K) (e : Y.input.selected) :
    (∃ i, Y.input.oldEdge e ∈ (K.path i).edgeSet) ↔ ∃ i, e.val ∈ (R.path i).edgeSet := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := R.index.surjective i
    exact ⟨j,(R.old_edge_mem_iff j e).mp hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨R.index i,(R.old_edge_mem_iff i e).mpr hi⟩

#print axioms ReplacementProjection.old_edge_mem_iff
#print axioms ActualConvexInputs.exists_replacementProjection
#print axioms ReplacementProjection.all_old_edges_mem_iff

private theorem all_leaf_edges_present {Y : ActualConvexInputs C S}
    {K : PathLinkage Y.input.graph} (R : ReplacementProjection Y K)
    (j : Fin Y.branches.count × Bool) :
    ∃ i, Y.input.leafEdge j ∈ (K.path i).edgeSet := by
  obtain ⟨i,b⟩ := j
  refine ⟨R.index i,?_⟩
  rw [R.edge_support]
  cases b
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem project_original_edgeSet_eq {Y : ActualConvexInputs C S}
    (R : ReplacementProjection Y Y.linkage)
    (hi : R.index = Y.index) (i : Fin Y.branches.count) :
    (R.path i).edgeSet = (Y.branches.path i).edgeSet := by
  have hclip := R.clip_eq i
  rw [hi,Y.clips] at hclip
  apply Subset.antisymm
  · exact (D.drawing.path_support_subset_of_image_subset _ _
      ((R.edge_selected i).trans Y.input.selected_local) (le_of_eq hclip.symm)).2
  · exact (D.drawing.path_support_subset_of_image_subset _ _
      ((Y.branch_on_cycle i).trans inter_subset_right) (le_of_eq hclip)).2

/-- The projection of the original auxiliary linkage simply recovers its
original graph branches, and uses precisely the prescribed branch order. -/
theorem ActualConvexInputs.exists_originalProjection (Y : ActualConvexInputs C S) :
    ∃ R : ReplacementProjection Y Y.linkage, R.index = Y.index ∧
      ∀ i, (R.path i).edgeSet = (Y.branches.path i).edgeSet := by
  let P := Y.input
  have per_branch (i : Fin Y.branches.count) :
      ∃ (Q : GraphPath G) (hE : Q.edgeSet ⊆ Y.input.selected)
        (hV : ∀ v ∈ Q.vertexSet, D.drawing.vertexPoint v ∈ D.disk.closedDisk),
        Q.start = (Y.branches.path i).start ∧ Q.finish = (Y.branches.path i).finish ∧
        (Y.linkage.path (Y.index i)).vertexSet = (Y.input.liftOldPath Q hE hV).vertexSet ∪
          {Y.input.leafVertex (i,false),Y.input.leafVertex (i,true)} ∧
        (Y.linkage.path (Y.index i)).edgeSet = (Y.input.liftOldPath Q hE hV).edgeSet ∪
          {Y.input.leafEdge (i,false),Y.input.leafEdge (i,true)} ∧
        Y.ambient.drawing.pathImage (Y.linkage.path (Y.index i)) ∩ D.disk.closedDisk =
          D.drawing.pathImage Q := by
    have hne : (i,false) ≠ (i,true) := fun h => Bool.false_ne_true (congrArg Prod.snd h)
    obtain ⟨Q,hE,hV,hS,hF,_,hVS,hES,hClip⟩ := P.exists_projectPendantPath Y.arcs
      (Y.linkage.path (Y.index i)) (i,false) (i,true) hne
      (Y.has_leaves i).1 (Y.has_leaves i).2
    refine ⟨Q,hE,hV,hS,hF,hVS,hES,?_⟩
    rw [Y.drawing_eq]
    exact hClip
  choose Q hE hV hS hF hVs hEs hClip using per_branch
  have disj (i j : Fin Y.branches.count) (hij : i ≠ j) :
      Disjoint (Q i).vertexSet (Q j).vertexSet := by
    refine disjoint_left.mpr fun v hi hj => ?_
    let u : InteriorVertices D := ⟨v,hV i v hi⟩
    have hvI : Y.input.oldVertex u ∈ (Y.linkage.path (Y.index i)).vertexSet := by
      rw [hVs,Y.input.liftOldPath_vertices]
      exact Or.inl ⟨u,hi,rfl⟩
    have hvJ : Y.input.oldVertex u ∈ (Y.linkage.path (Y.index j)).vertexSet := by
      rw [hVs,Y.input.liftOldPath_vertices]
      exact Or.inl ⟨u,hj,rfl⟩
    exact disjoint_left.mp (Y.linkage.disjoint_vertices _ _
      (fun h => hij (Y.index.injective h))) hvI hvJ
  let R : ReplacementProjection Y Y.linkage := ⟨Y.index,Q,disj,hS,hF,hE,hV,hVs,hEs,hClip⟩
  exact ⟨R,rfl,project_original_edgeSet_eq R rfl⟩

/-- Recover equality of the *auxiliary* support from equality of the old
physical support. Pendant edges need no cost cancellation, since every
same-pairing linkage uses the identical full collection of those edges. -/
theorem ReplacementProjection.same_auxiliary_support_of_old_support
    {Y : ActualConvexInputs C S} {K : PathLinkage Y.input.graph} (R : ReplacementProjection Y K)
    (h : {e | ∃ i, e ∈ (R.path i).edgeSet} =
      {e | ∃ i, e ∈ (Y.branches.path i).edgeSet}) :
    {e | ∃ i, e ∈ (K.path i).edgeSet} = {e | ∃ i, e ∈ (Y.linkage.path i).edgeSet} := by
  obtain ⟨R₀,_,h₀⟩ := Y.exists_originalProjection
  ext e
  cases he : Y.input.edgeCode.symm e with
  | inl f =>
    have hE : Y.input.oldEdge f = e :=
      (congrArg Y.input.edgeCode he).symm.trans (Y.input.edgeCode.apply_symm_apply _)
    subst e
    change (∃ i, Y.input.oldEdge f ∈ (K.path i).edgeSet) ↔
      (∃ i, Y.input.oldEdge f ∈ (Y.linkage.path i).edgeSet)
    refine (R.all_old_edges_mem_iff f).trans (Iff.trans ?_ (R₀.all_old_edges_mem_iff f).symm)
    simp only [h₀]
    exact Set.ext_iff.mp h f.val
  | inr i =>
    have hE : Y.input.leafEdge i = e :=
      (congrArg Y.input.edgeCode he).symm.trans (Y.input.edgeCode.apply_symm_apply _)
    subst e
    exact ⟨fun _ => all_leaf_edges_present R₀ i,fun _ => all_leaf_edges_present R i⟩

/-- Exact cost equality once a uniqueness splice fixes projected support. -/
theorem ReplacementProjection.same_cost_of_old_support
    {Y : ActualConvexInputs C S} {K : PathLinkage Y.input.graph} (R : ReplacementProjection Y K)
    (h : {e | ∃ i, e ∈ (R.path i).edgeSet} =
      {e | ∃ i, e ∈ (Y.branches.path i).edgeSet}) :
    linkageOffCircleCost Y.cycles K = linkageOffCircleCost Y.cycles Y.linkage := by
  have hE := R.same_auxiliary_support_of_old_support h
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_congr_left' (Set.ext_iff.mp hE e)

#print axioms ActualConvexInputs.exists_originalProjection
#print axioms ReplacementProjection.same_auxiliary_support_of_old_support
#print axioms ReplacementProjection.same_cost_of_old_support
end PendantGraphInput
end Q23.Repair
