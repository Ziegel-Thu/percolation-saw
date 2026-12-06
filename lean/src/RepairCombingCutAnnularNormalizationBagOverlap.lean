import RepairCombingCutAnnularNormalizationBagTrace
import RepairCombingCutContactBounds

open Set
namespace Q23.Repair
namespace ClosedEdgeBranchPartition
variable {G : FiniteMultigraph} {S : GraphCycle G} {Z : Set G.Edge}

private theorem path_edge_ends {P : GraphPath G} {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with h|h <;> exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

/-- Off both endpoint fibers, an old source subpath either misses an entire
zero branch or includes it in full. This is the incidence fact needed to
prevent new interior/interior bramble overlaps after normalization. -/
theorem branch_subset_source_path_of_internal_contact (B : ClosedEdgeBranchPartition Z S)
    (P : GraphPath G) (hV : P.vertexSet ⊆ S.vertexSet) (hE : P.edgeSet ⊆ S.edgeSet)
    (i : Fin B.count) (hs : P.start ∉ (B.branch i).vertexSet)
    (hf : P.finish ∉ (B.branch i).vertexSet)
    {v : G.Vertex} (hP : v ∈ P.vertexSet) (hB : v ∈ (B.branch i).vertexSet) :
    (B.branch i).vertexSet ⊆ P.vertexSet := by
  let Q := B.branch i
  have hstep (k : Fin Q.length) : Q.vertex k.castSucc ∈ P.vertexSet ↔
      Q.vertex k.succ ∈ P.vertexSet := by
    have hE' : Q.edge k ∈ S.edgeSet := (B.edges_on_cycle i ⟨k,rfl⟩).1
    have hn (t : Fin (Q.length+1)) : Q.vertex t ∉ ({P.start,P.finish} : Set G.Vertex) := by
      rintro (h|h)
      · exact hs (h ▸ (show Q.vertex t ∈ Q.vertexSet from ⟨t,rfl⟩))
      · exact hf ((mem_singleton_iff.mp h) ▸ (show Q.vertex t ∈ Q.vertexSet from ⟨t,rfl⟩))
    constructor
    · intro hk
      have hi : G.IncidentAt (Q.edge k) (Q.vertex k.castSucc) :=
        (Q.incidence k).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      have he := P.consumes_cycle_incidence_at_inner_vertex S hV hE ⟨hk,hn _⟩ _ hE' hi
      have hh := path_edge_ends he
      rcases Q.incidence k with h|h
      · exact h.2 ▸ hh.2
      · exact h.1 ▸ hh.1
    · intro hk
      have hi : G.IncidentAt (Q.edge k) (Q.vertex k.succ) :=
        (Q.incidence k).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
      have he := P.consumes_cycle_incidence_at_inner_vertex S hV hE ⟨hk,hn _⟩ _ hE' hi
      have hh := path_edge_ends he
      rcases Q.incidence k with h|h
      · exact h.1 ▸ hh.1
      · exact h.2 ▸ hh.2
  have hall (k : Fin (Q.length+1)) : Q.start ∈ P.vertexSet ↔ Q.vertex k ∈ P.vertexSet := by
    induction k using Fin.induction with
    | zero => exact Iff.rfl
    | succ k ih => exact ih.trans (hstep k)
  obtain ⟨k,hk⟩ := hB
  rintro _ ⟨l,rfl⟩
  exact (hall l).mp ((hall k).mpr (hk.symm ▸ hP))

theorem disjoint_source_interiors_no_new_branch_overlap (B : ClosedEdgeBranchPartition Z S)
    (P Q : GraphPath G) 
    (hQV : Q.vertexSet ⊆ S.vertexSet) (hQE : Q.edgeSet ⊆ S.edgeSet)
    (hd : Disjoint (P.vertexSet \ {P.start,P.finish}) (Q.vertexSet \ {Q.start,Q.finish}))
    (i : Fin B.count) (hs₁ : P.start ∉ (B.branch i).vertexSet)
    (hf₁ : P.finish ∉ (B.branch i).vertexSet) (hs₂ : Q.start ∉ (B.branch i).vertexSet)
    (hf₂ : Q.finish ∉ (B.branch i).vertexSet) :
    ¬ ((P.vertexSet ∩ (B.branch i).vertexSet).Nonempty ∧
       (Q.vertexSet ∩ (B.branch i).vertexSet).Nonempty) := by
  rintro ⟨⟨v,hv,hvB⟩,⟨w,hw,hwB⟩⟩
  have h := B.branch_subset_source_path_of_internal_contact Q hQV hQE i hs₂ hf₂ hw hwB hvB
  apply disjoint_left.mp hd (show v ∈ P.vertexSet \ {P.start,P.finish} from ⟨hv,?_⟩)
    (show v ∈ Q.vertexSet \ {Q.start,Q.finish} from ⟨h,?_⟩)
  · rintro (h|h)
    · exact hs₁ (h ▸ hvB)
    · exact hf₁ ((mem_singleton_iff.mp h) ▸ hvB)
  · rintro (h|h)
    · exact hs₂ (h ▸ hvB)
    · exact hf₂ ((mem_singleton_iff.mp h) ▸ hvB)


/-- A normalized contact branch has only two incident paid SOURCE edges.
This holds also for singleton branches and parallel source seams. -/
theorem no_three_paid_source_edges_at_branch (B : ClosedEdgeBranchPartition Z S)
    (hspan : S.vertexSet = univ) (O : PendantGraphInput.SpliceOrder B) (i : Fin B.count)
    (e f g : G.Edge) (he : e ∈ S.edgeSet \ Z) (hf : f ∈ S.edgeSet \ Z) (hg : g ∈ S.edgeSet \ Z)
    (hei : G.src e ∈ (B.branch i).vertexSet ∨ G.dst e ∈ (B.branch i).vertexSet)
    (hfi : G.src f ∈ (B.branch i).vertexSet ∨ G.dst f ∈ (B.branch i).vertexSet)
    (hgi : G.src g ∈ (B.branch i).vertexSet ∨ G.dst g ∈ (B.branch i).vertexSet) :
    e = f ∨ e = g ∨ f = g := by
  let Q := B.annularQuotientSource hspan O
  obtain ⟨j,hj⟩ := O.order.surjective i
  have one (d : G.Edge) (hd : d ∈ S.edgeSet \ Z)
      (hdi : G.src d ∈ (B.branch i).vertexSet ∨ G.dst d ∈ (B.branch i).vertexSet) :
      d = Q.edge j ∨ d = Q.edge (cyclePrevious Q.length (by have := Q.length_ge_two; omega) j) := by
    have hm : d ∈ Q.edgeSet := (B.annularQuotientSource_edges hspan O).symm ▸ hd
    have hi : (B.annularQuotient hspan).IncidentAt d (Q.vertex j) := by
      change (B.annularQuotient hspan).IncidentAt d (O.order j)
      rw [hj]
      exact hdi.imp ((B.annularQuotient_src hspan d i).mpr) ((B.annularQuotient_dst hspan d i).mpr)
    have h := graphCycle_incident_edge_is_prev_or_next Q j d hm hi
    exact h
  have h₁ := one e he hei
  have h₂ := one f hf hfi
  have h₃ := one g hg hgi
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    first | exact Or.inl (h₁.trans h₂.symm) | exact Or.inr (Or.inl (h₁.trans h₃.symm)) |
      exact Or.inr (Or.inr (h₂.trans h₃.symm))


theorem paid_of_incident_outside_branch (B : ClosedEdgeBranchPartition Z S)
    (i : Fin B.count) (e : G.Edge) (heS : e ∈ S.edgeSet)
    (hei : G.src e ∈ (B.branch i).vertexSet ∨ G.dst e ∈ (B.branch i).vertexSet)
    (heB : e ∉ (B.branch i).edgeSet) : e ∈ S.edgeSet \ Z := by
  refine ⟨heS,?_⟩
  intro hz
  obtain ⟨j,hj⟩ := B.cover_edges e ⟨heS,hz⟩
  have hends := path_edge_ends hj
  have he : i = j := hei.elim (fun h => B.annular_branch_eq h hends.1)
    (fun h => B.annular_branch_eq h hends.2)
  exact heB (he.symm ▸ hj)

theorem source_path_contact_supplies_paid_edge (B : ClosedEdgeBranchPartition Z S)
    (i : Fin B.count) (P : GraphPath G) (hpos : 0 < P.length)
    (hP : P.edgeSet ⊆ S.edgeSet) (hd : Disjoint P.edgeSet (B.branch i).edgeSet)
    {v : G.Vertex} (hv : v ∈ P.vertexSet) (hB : v ∈ (B.branch i).vertexSet) :
    ∃ e ∈ P.edgeSet, e ∈ S.edgeSet \ Z ∧
      (G.src e ∈ (B.branch i).vertexSet ∨ G.dst e ∈ (B.branch i).vertexSet) := by
  obtain ⟨j,rfl⟩ := hv
  have hh : ∃ e ∈ P.edgeSet, G.IncidentAt e (P.vertex j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · let k : Fin P.length := ⟨0,hpos⟩
      exact ⟨P.edge k,⟨k,rfl⟩,(P.incidence k).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
    · exact ⟨P.edge k,⟨k,rfl⟩,(P.incidence k).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩
  obtain ⟨e,he,hi⟩ := hh
  have hei := hi.elim (fun h => Or.inl (h.symm ▸ hB)) (fun h => Or.inr (h.symm ▸ hB))
  exact ⟨e,he,B.paid_of_incident_outside_branch i e (hP he) hei (disjoint_left.mp hd he),hei⟩

end ClosedEdgeBranchPartition
end Q23.Repair
#print axioms Q23.Repair.ClosedEdgeBranchPartition.branch_subset_source_path_of_internal_contact
#print axioms Q23.Repair.ClosedEdgeBranchPartition.disjoint_source_interiors_no_new_branch_overlap
#print axioms Q23.Repair.ClosedEdgeBranchPartition.no_three_paid_source_edges_at_branch
#print axioms Q23.Repair.ClosedEdgeBranchPartition.source_path_contact_supplies_paid_edge
