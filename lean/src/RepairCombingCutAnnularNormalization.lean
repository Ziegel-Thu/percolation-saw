import RepairCombingCutCapShortcut
import RepairDryWellPreparationPendantActualSplice
import RepairDisjointArcSupport
import RepairZeroReductionArcChart
import RepairLinkageClip

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
  {a s : ℕ} {S : GraphCycle G}

private theorem annular_work_edge_local (R : RailedAnnulus A a s) :
    annularWorkZeroEdges R ⊆ A.drawing.localEdges := by
  intro e he
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  obtain ⟨_,he⟩ := mem_iUnion.mp hi
  exact (R.circle i).edges_local he

private theorem annular_two_incident (S : GraphCycle G) (v : G.Vertex)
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

/-- A terminal outside the closed region certifies two genuinely positive
source edges, even if it is in the inner hole rather than the outer component. -/
theorem annular_two_positive_seams (R : RailedAnnulus A a s)
    (T : Set G.Vertex) (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion) :
    ∃ e ∈ S.edgeSet \ annularWorkZeroEdges R,
      ∃ f ∈ S.edgeSet \ annularWorkZeroEdges R, e ≠ f := by
  obtain ⟨v,hv⟩ := hT
  obtain ⟨e,he,f,hf,hn,hei,hfi⟩ := annular_two_incident S v (hST hv)
  have hnot (g : G.Edge) (hi : G.IncidentAt g v) : g ∉ annularWorkZeroEdges R := by
    intro hz
    have hl := annular_work_edge_local R hz
    apply hout v hv (A.edges_in_annulus g hl ?_)
    refine mem_iUnion.mpr ⟨hl,?_⟩
    rcases hi with h|h
    · exact ⟨intervalZero,(A.drawing.arc_start g hl).trans (congrArg A.drawing.vertexPoint h)⟩
    · exact ⟨intervalOne,(A.drawing.arc_end g hl).trans (congrArg A.drawing.vertexPoint h)⟩
  exact ⟨e,⟨he,hnot e hei⟩,f,⟨hf,hnot f hfi⟩,hn⟩

namespace ClosedEdgeBranchPartition

variable {Z : Set G.Edge} (B : ClosedEdgeBranchPartition Z S)

theorem annular_branch_eq {v : G.Vertex} {i j : Fin B.count}
    (hi : v ∈ (B.branch i).vertexSet) (hj : v ∈ (B.branch j).vertexSet) : i = j := by
  by_contra h
  exact disjoint_left.mp (B.vertex_disjoint i j h) hi hj

noncomputable def annularBranchAt (v : G.Vertex) (h : v ∈ S.vertexSet) : Fin B.count :=
  (B.cover_vertices v h).choose

theorem annularBranchAt_mem (v : G.Vertex) (h : v ∈ S.vertexSet) :
    v ∈ (B.branch (B.annularBranchAt v h)).vertexSet := (B.cover_vertices v h).choose_spec

/-- Keep the old finite edge type verbatim. Old loops survive as edges of
this graph; later bag arguments may forget loops without dropping vertices. -/
noncomputable def annularQuotient (hspan : S.vertexSet = univ) : FiniteMultigraph where
  vertexCount := B.count
  edgeCount := G.edgeCount
  src e := B.annularBranchAt (G.src e) (hspan.symm ▸ mem_univ _)
  dst e := B.annularBranchAt (G.dst e) (hspan.symm ▸ mem_univ _)

theorem annularQuotient_src (hspan : S.vertexSet = univ)
    (e : G.Edge) (i : Fin B.count) :
    (B.annularQuotient hspan).src e = i ↔ G.src e ∈ (B.branch i).vertexSet := by
  constructor
  · rintro rfl
    exact B.annularBranchAt_mem (G.src e) (hspan.symm ▸ mem_univ _)
  · exact B.annular_branch_eq (B.annularBranchAt_mem (G.src e) (hspan.symm ▸ mem_univ _))

theorem annularQuotient_dst (hspan : S.vertexSet = univ)
    (e : G.Edge) (i : Fin B.count) :
    (B.annularQuotient hspan).dst e = i ↔ G.dst e ∈ (B.branch i).vertexSet := by
  constructor
  · rintro rfl
    exact B.annularBranchAt_mem (G.dst e) (hspan.symm ▸ mem_univ _)
  · exact B.annular_branch_eq (B.annularBranchAt_mem (G.dst e) (hspan.symm ▸ mem_univ _))

noncomputable def annularQuotientSource (hspan : S.vertexSet = univ)
    (O : PendantGraphInput.SpliceOrder B) : GraphCycle (B.annularQuotient hspan) where
  length := B.count
  length_ge_two := O.geTwo
  vertex i := O.order i
  edge i := O.seam i
  vertex_injective := O.order.injective
  edge_injective := O.seam_injective
  incidence := by
    intro i
    have hstart (i) : O.start i ∈ (B.branch (O.order i)).vertexSet := by
      rcases O.orient i with ⟨h,_⟩|⟨h,_⟩
      · exact ⟨0,h⟩
      · exact ⟨Fin.last _,h⟩
    have hfinish (i) : O.finish i ∈ (B.branch (O.order i)).vertexSet := by
      rcases O.orient i with ⟨_,h⟩|⟨_,h⟩
      · exact ⟨Fin.last _,h⟩
      · exact ⟨0,h⟩
    rcases O.seam_incident i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨(B.annularQuotient_src hspan _ _).mpr (h₁.symm ▸ hfinish i),
        (B.annularQuotient_dst hspan _ _).mpr (h₂.symm ▸ hstart _)⟩
    · exact Or.inr ⟨(B.annularQuotient_src hspan _ _).mpr (h₁.symm ▸ hstart _),
        (B.annularQuotient_dst hspan _ _).mpr (h₂.symm ▸ hfinish i)⟩

theorem annularQuotientSource_spanning (hspan : S.vertexSet = univ)
    (O : PendantGraphInput.SpliceOrder B) :
    (B.annularQuotientSource hspan O).vertexSet = univ := by
  ext i
  exact ⟨fun _ => mem_univ _, fun _ => O.order.surjective i⟩

theorem annularQuotientSource_edges (hspan : S.vertexSet = univ)
    (O : PendantGraphInput.SpliceOrder B) :
    (B.annularQuotientSource hspan O).edgeSet = S.edgeSet \ Z := O.exact_seams

end ClosedEdgeBranchPartition

theorem annular_contact_partition_exists (R : RailedAnnulus A a s)
    (T : Set G.Vertex) (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion) :
    ∃ B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S,
      Nonempty (PendantGraphInput.SpliceOrder B) := by
  have hm := annular_two_positive_seams R T hT hST hout
  obtain ⟨e,he,_,_,_⟩ := (show _ from hm)
  obtain ⟨i,hi⟩ := he.1
  obtain ⟨B⟩ := closedEdgeBranchPartition_of_omittedEdge _ S i (hi.symm ▸ he.2)
  exact ⟨B,PendantGraphInput.exists_spliceOrder B hm⟩

end Q23.Repair

#print axioms Q23.Repair.annular_contact_partition_exists
#print axioms Q23.Repair.ClosedEdgeBranchPartition.annularQuotientSource_spanning
#print axioms Q23.Repair.ClosedEdgeBranchPartition.annularQuotientSource_edges
