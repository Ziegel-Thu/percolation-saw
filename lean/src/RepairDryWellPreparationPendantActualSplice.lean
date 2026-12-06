import RepairDryWellPreparationPendantExterior

open Set
namespace Q23.Repair
namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private theorem cycle_has_two_distinct_incident_edges (S : GraphCycle G) (v : G.Vertex)
    (hv : v ∈ S.vertexSet) :
    ∃ e ∈ S.edgeSet, ∃ f ∈ S.edgeSet,
      e ≠ f ∧ G.IncidentAt e v ∧ G.IncidentAt f v := by
  obtain ⟨i,rfl⟩ := hv
  let p : Fin S.length := ⟨if i.val = 0 then S.length-1 else i.val-1, by
    have hi := i.isLt
    have hn := S.length_ge_two
    split <;> omega⟩
  have hprev : cycleNext S.length (by have := S.length_ge_two; omega) p = i := by
    apply Fin.ext
    change (p.val+1)%S.length = i.val
    have hi := i.isLt
    have hn := S.length_ge_two
    by_cases h : i.val = 0
    · have hp : p.val+1 = S.length := by simp [p,h]; omega
      rw [hp,Nat.mod_self,h]
    · have hp : p.val+1 = i.val := by simp [p,h]; omega
      rw [hp,Nat.mod_eq_of_lt hi]
  refine ⟨S.edge i,⟨i,rfl⟩,S.edge p,⟨p,rfl⟩,?_,?_,?_⟩
  · intro he
    have hi := congrArg Fin.val (S.edge_injective he)
    have hn := S.length_ge_two
    change i.val = (if i.val = 0 then S.length-1 else i.val-1) at hi
    split at hi <;> omega
  · exact (S.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  · rw [← hprev]
    exact (S.incidence p).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

theorem omitted_edges_of_exterior_vertex
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk) :
    ∃ e ∈ S.edgeSet \ D.drawing.localEdges,
      ∃ f ∈ S.edgeSet \ D.drawing.localEdges, e ≠ f := by
  obtain ⟨v,hv,hout⟩ := hExt
  obtain ⟨e,he,f,hf,hn,hei,hfi⟩ := cycle_has_two_distinct_incident_edges S v hv
  have hnot (a : G.Edge) (hi : G.IncidentAt a v) : a ∉ D.drawing.localEdges := by
    intro hl
    apply hout (D.edges_in_disk a hl ?_)
    refine mem_iUnion.mpr ⟨hl,?_⟩
    rcases hi with h|h
    · exact ⟨intervalZero,(D.drawing.arc_start a hl).trans (congrArg D.drawing.vertexPoint h)⟩
    · exact ⟨intervalOne,(D.drawing.arc_end a hl).trans (congrArg D.drawing.vertexPoint h)⟩
  exact ⟨e,⟨he,hnot e hei⟩,f,⟨hf,hnot f hfi⟩,hn⟩

/-- Compose arbitrary disjoint old replacements, with the actual oriented
whole-disc endpoints, with exactly the old exterior seams of S. Every
original exterior terminal survives on its original vertex identity. -/
theorem ActualConvexInputs.spliceOldReplacements (Y : ActualConvexInputs C S)
    (T : Set G.Vertex) (hTS : TerminalCycle G T S)
    (hT : T.Nonempty) (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (Q : Fin Y.branches.count → GraphPath G)
    (hends : ∀ i, (Q i).start = (Y.branches.path i).start ∧
      (Q i).finish = (Y.branches.path i).finish)
    (hdis : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet)
    (hc : ∀ i v, v ∈ (Q i).vertexSet → D.drawing.vertexPoint v ∈ D.disk.closedDisk)
    (hE : ∀ i, (Q i).edgeSet ⊆ D.drawing.localEdges) :
    ∃ R : GraphCycle G, TerminalCycle G T R ∧
      R.edgeSet = ({e | ∃ i, e ∈ (Q i).edgeSet} ∪ (S.edgeSet \ D.drawing.localEdges)) := by
  classical
  have hext : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk := by
    obtain ⟨t,ht⟩ := hT
    exact ⟨t,hTS ht,hout t ht⟩
  obtain ⟨O⟩ := exists_spliceOrder Y.oldPartition (omitted_edges_of_exterior_vertex hext)
  let old := Y.oldPartition
  let R := Y.splicePieces Q
  have matchEnds (i : Fin Y.spliceLabel.card) :
      (R i).start = (old.branch i).start ∧ (R i).finish = (old.branch i).finish := by
    change (Y.splicePieces Q i).start = (Y.splicePieces Y.branches.path i).start ∧
      (Y.splicePieces Q i).finish = (Y.splicePieces Y.branches.path i).finish
    unfold splicePieces
    cases h : Y.spliceCode i
    · exact hends _
    · exact ⟨rfl,rfl⟩
  have oriented (i : Fin old.count) : ∃ p : GraphPath G,
      p.start = O.start i ∧ p.finish = O.finish i ∧
      p.vertexSet = (R (O.order i)).vertexSet ∧ p.edgeSet = (R (O.order i)).edgeSet := by
    have hm := matchEnds (O.order i)
    rcases O.orient i with ⟨hs,hf⟩|⟨hf,hs⟩
    · exact ⟨_,hm.1.trans hs,hm.2.trans hf,rfl,rfl⟩
    · obtain ⟨p,_,hps,hpf,hvs,hes⟩ := graphPath_reverse_exists (R (O.order i))
      exact ⟨p,hps.trans (hm.2.trans hf),hpf.trans (hm.1.trans hs),hvs,hes⟩
  choose p hpstart hpfinish hv he using oriented
  let F : SpliceSkeleton (G:=G) old.count := {
    geTwo := O.geTwo
    branch := p
    seam := O.seam
    seam_injective := O.seam_injective
    disjoint_branches := fun i j hn => by
      rw [hv,hv]
      exact Y.splicePieces_disjoint Q hdis hc _ _ (O.order.injective.ne hn)
    seam_incident := fun i => by rw [hpfinish,hpstart]; exact O.seam_incident i
    seam_not_branch := by
      intro i j hh
      have hr : O.seam i ∈ range O.seam := ⟨i,rfl⟩
      rw [O.exact_seams] at hr
      rw [he] at hh
      change O.seam i ∈ (Y.splicePieces Q (O.order j)).edgeSet at hh
      unfold splicePieces at hh
      cases h : Y.spliceCode (O.order j) with
      | inl k =>
        rw [h] at hh
        exact hr.2 (hE k hh)
      | inr t =>
        rw [h] at hh
        obtain ⟨q,_⟩ := hh
        exact Fin.elim0 q
  }
  have hTv : ∀ t ∈ T, ∃ i, t ∈ (F.branch i).vertexSet := by
    intro t ht
    let w : OutsideCycleVertex D S := ⟨t,hTS ht,hout t ht⟩
    let j := Y.spliceCode.symm (Sum.inr w)
    obtain ⟨i,hi⟩ := O.order.surjective j
    refine ⟨i,?_⟩
    change t ∈ (p i).vertexSet
    rw [hv i,hi]
    change t ∈ (Y.splicePieces Q j).vertexSet
    unfold splicePieces
    rw [Y.spliceCode.apply_symm_apply]
    exact ⟨0,rfl⟩
  obtain ⟨U,hUT,_,hUE⟩ := F.assemble T hTv
  refine ⟨U,hUT,?_⟩
  change U.edgeSet = ({e | ∃ i, e ∈ (p i).edgeSet} ∪ range O.seam) at hUE
  rw [hUE,O.exact_seams]
  congr 1
  ext e
  constructor
  · rintro ⟨i,hi⟩
    rw [he i] at hi
    change e ∈ (Y.splicePieces Q (O.order i)).edgeSet at hi
    unfold splicePieces at hi
    cases h : Y.spliceCode (O.order i) with
    | inl k =>
      rw [h] at hi
      exact ⟨k,hi⟩
    | inr w =>
      rw [h] at hi
      obtain ⟨q,_⟩ := hi
      exact Fin.elim0 q
  · rintro ⟨i,hi⟩
    let j := Y.spliceCode.symm (Sum.inl i)
    obtain ⟨k,hk⟩ := O.order.surjective j
    refine ⟨k,?_⟩
    rw [he k,hk]
    change e ∈ (Y.splicePieces Q j).edgeSet
    unfold splicePieces
    rw [Y.spliceCode.apply_symm_apply]
    exact hi

/-- The replacement old edges are exactly the original closed-disc S edges,
not just bounded in number. This uses genuine global uniqueness, after the
verified splice has restored all terminals. -/
theorem ActualConvexInputs.oldReplacement_edge_support (Y : ActualConvexInputs C S)
    (T : Set G.Vertex) (hS : UniqueSpanningCycle G T S)
    (hT : T.Nonempty) (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (Q : Fin Y.branches.count → GraphPath G)
    (hends : ∀ i, (Q i).start = (Y.branches.path i).start ∧
      (Q i).finish = (Y.branches.path i).finish)
    (hdis : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet)
    (hc : ∀ i v, v ∈ (Q i).vertexSet → D.drawing.vertexPoint v ∈ D.disk.closedDisk)
    (hE : ∀ i, (Q i).edgeSet ⊆ D.drawing.localEdges) :
    {e | ∃ i, e ∈ (Q i).edgeSet} = S.edgeSet ∩ D.drawing.localEdges := by
  obtain ⟨R,hRT,hRE⟩ := Y.spliceOldReplacements T hS.1 hT hout Q hends hdis hc hE
  have hEq := hS.2.2 R hRT
  rw [hRE] at hEq
  ext e
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨hEq ▸ Or.inl ⟨i,hi⟩,hE i hi⟩
  · rintro ⟨hS,hL⟩
    rcases (hEq.symm ▸ hS) with hr|hr
    · exact hr
    · exact (hr.2 hL).elim

#print axioms ActualConvexInputs.spliceOldReplacements
#print axioms ActualConvexInputs.oldReplacement_edge_support
end PendantGraphInput
end Q23.Repair
