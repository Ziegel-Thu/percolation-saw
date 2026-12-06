import RepairDryWellPreparationContactShortcut

open Set
namespace Q23.Repair.Normalization
noncomputable section
open Q23.Repair.PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
variable {r s : ℕ} {C : NestedJordanCycles D r} {F : NestedJordanCycles D s} {S : GraphCycle G}

private theorem physical_cycle_endpoints (R : GraphCycle G) {e : G.Edge} (he : e ∈ R.edgeSet) :
    G.src e ∈ R.vertexSet ∧ G.dst e ∈ R.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases R.incidence i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩

private theorem not_all_circle_edges_on_spanning (J : EmbeddedJordanCycle D.drawing)
    (hD : J.disk.closedDisk ⊆ D.disk.closedDisk)
    (hExt : ∃ t ∈ S.vertexSet, D.drawing.vertexPoint t ∉ D.disk.closedDisk) :
    ∃ e ∈ J.cycle.edgeSet, e ∉ S.edgeSet := by
  by_contra! hall
  have he := graphCycle_edgeSet_eq_of_edgeSet_subset J.cycle S hall
  obtain ⟨t,⟨i,rfl⟩,hout⟩ := hExt
  have hE : S.edge i ∈ J.cycle.edgeSet := he.symm ▸ ⟨i,rfl⟩
  have hEnd := physical_cycle_endpoints J.cycle hE
  have hv : S.vertex i ∈ J.cycle.vertexSet := (S.incidence i).elim
    (fun h => h.1 ▸ hEnd.1) (fun h => h.2 ▸ hEnd.2)
  have hp := (J.mem_boundary_iff_vertex _).mpr hv
  rw [J.disk.boundary_eq_closed_sdiff_open] at hp
  exact hout (hD hp.1)

private theorem closed_branch_of_physicalBranch (Y : ActualConvexInputs C S)
    (P : PhysicalPiecePartition F S) (j : P.quotientGraph.Vertex) (k : Fin s)
    (hContact : (P.branch j).vertexSet ⊆ (F.circle k).cycle.vertexSet) :
    ∃ i, (P.branch j).vertexSet ⊆ (Y.branches.path i).vertexSet := by
  let Q := P.branch j
  let T := D.drawing.cycleImage S ∩ D.disk.closedDisk
  let x := D.drawing.vertexPoint Q.start
  have hQinside : D.drawing.pathImage Q ⊆ T := by
    intro p hp
    rcases hp with ⟨v,hv,rfl⟩|hp
    · refine ⟨Or.inl ⟨_,P.branch_in_S _ hv,rfl⟩,?_⟩
      have hb := ((F.circle k).mem_boundary_iff_vertex v).mpr (hContact hv)
      rw [(F.circle k).disk.boundary_eq_closed_sdiff_open] at hb
      exact F.disks_in_disk k hb.1
    · obtain ⟨e,he⟩ := mem_iUnion.mp hp
      obtain ⟨hQ,hp⟩ := mem_iUnion.mp he
      have hs := P.branch_zero j hQ
      exact ⟨Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hs.1,hp⟩⟩),
        D.edges_in_disk e (P.physicalBranch_edgesLocal j hQ) hp⟩
  have hxQ : x ∈ D.drawing.pathImage Q := Or.inl ⟨_,⟨0,rfl⟩,rfl⟩
  have hpre : IsPreconnected (D.drawing.pathImage Q) := by
    by_cases hp : 0 < Q.length
    · obtain ⟨f,_,hf⟩ := D.drawing.drawn_path_arc Q hp (P.physicalBranch_edgesLocal j)
      rw [← hf]
      exact isPreconnected_range f.continuous
    · rw [D.drawing.pathImage_eq_singleton_of_length_zero Q (by omega)]
      exact isPreconnected_singleton
  have hT : connectedComponentIn T x ∈ diskSegments (D.drawing.cycleImage S) D.disk :=
    ⟨x,hQinside hxQ,rfl⟩
  rw [Y.components] at hT
  obtain ⟨i,hi⟩ := hT
  have hsub := hpre.subset_connectedComponentIn hxQ hQinside
  rw [← hi] at hsub
  exact ⟨i,fun v hv => (D.drawing.vertex_mem_pathImage_iff _ _).mp
    (hsub ((D.drawing.vertex_mem_pathImage_iff _ _).mpr hv))⟩

/-- Each retained circle has at least two actual quotient contact vertices.
Any non-S circle edge joining the same physical zero branch could shortcut
its old closed-disc branch; the true splice would retain every terminal
and contradict global uniqueness. -/
theorem two_contact_branches_from_unique (Y : ActualConvexInputs C S)
    (P : PhysicalPiecePartition F S) (T : Set G.Vertex)
    (hS : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk) (k : Fin s) :
    ∃ x y : P.quotientGraph.Vertex, x ≠ y ∧
      (P.branch x).vertexSet ⊆ (F.circle k).cycle.vertexSet ∧
      (P.branch y).vertexSet ⊆ (F.circle k).cycle.vertexSet := by
  classical
  have hExt : ∃ t ∈ S.vertexSet, D.drawing.vertexPoint t ∉ D.disk.closedDisk := by
    obtain ⟨t,ht⟩ := hT
    exact ⟨t,hS.1 ht,hout t ht⟩
  obtain ⟨e,he,heS⟩ := not_all_circle_edges_on_spanning (F.circle k) (F.disks_in_disk k) hExt
  let u := G.src e
  let v := G.dst e
  have huv : u ≠ v := by
    obtain ⟨i,rfl⟩ := he
    have hk := (F.circle k).cycle.length_ge_two
    have hNext : i ≠ cycleNext (F.circle k).cycle.length (by omega) i := by
      intro hh
      have hv := congrArg Fin.val hh
      change i.val = (i.val+1) % (F.circle k).cycle.length at hv
      have hi' := i.isLt
      by_cases h : i.val+1 < (F.circle k).cycle.length
      · rw [Nat.mod_eq_of_lt h] at hv
        omega
      · rw [show i.val+1=(F.circle k).cycle.length by omega,Nat.mod_self] at hv
        omega
    intro hu
    rcases (F.circle k).cycle.incidence i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact hNext ((F.circle k).cycle.vertex_injective (h₁.symm.trans (hu.trans h₂)))
    · exact hNext ((F.circle k).cycle.vertex_injective (h₂.symm.trans (hu.symm.trans h₁)))
  have huS : u ∈ S.vertexSet := hS.2.1 ▸ mem_univ u
  have hvS : v ∈ S.vertexSet := hS.2.1 ▸ mem_univ v
  let a := P.branchAt u huS
  let b := P.branchAt v hvS
  have hua : u ∈ (P.branch a).vertexSet := P.branchAt_mem u huS
  have hvb : v ∈ (P.branch b).vertexSet := P.branchAt_mem v hvS
  have hUV := physical_cycle_endpoints (F.circle k).cycle he
  have ha := P.branch_in_circle_of_contact a k hua hUV.1
  have hb := P.branch_in_circle_of_contact b k hvb hUV.2
  refine ⟨a,b,?_,ha,hb⟩
  intro hab
  have hva : v ∈ (P.branch a).vertexSet := hab.symm ▸ hvb
  obtain ⟨i,hI⟩ := closed_branch_of_physicalBranch Y P a k ha
  obtain ⟨α,hα⟩ := hI hua
  obtain ⟨β,hβ⟩ := hI hva
  have hn : α ≠ β := fun h => huv (hα.symm.trans ((congrArg (Y.branches.path i).vertex h).trans hβ))
  have hShortcut : ∃ Q : GraphPath G, Q.start = (Y.branches.path i).start ∧
      Q.finish = (Y.branches.path i).finish ∧ Q.vertexSet ⊆ (Y.branches.path i).vertexSet ∧
      Q.edgeSet ⊆ (Y.branches.path i).edgeSet ∪ {e} ∧ e ∈ Q.edgeSet := by
    rcases lt_or_gt_of_ne hn with h|h
    · apply (Y.branches.path i).exists_contactShortcut α β h e
      rw [hα,hβ]
      exact Or.inl ⟨rfl,rfl⟩
    · apply (Y.branches.path i).exists_contactShortcut β α h e
      rw [hα,hβ]
      exact Or.inr ⟨rfl,rfl⟩
  obtain ⟨Q,hQs,hQf,hQv,hQe,heQ⟩ := hShortcut
  let R := fun j => if j = i then Q else Y.branches.path j
  have hRi : R i = Q := by simp [R]
  have hRends (j) : (R j).start = (Y.branches.path j).start ∧
      (R j).finish = (Y.branches.path j).finish := by
    by_cases h : j = i
    · subst j
      rw [hRi]
      exact ⟨hQs,hQf⟩
    · simp [R,h]
  have hRV (j) : (R j).vertexSet ⊆ (Y.branches.path j).vertexSet := by
    by_cases h : j = i
    · subst j
      rwa [hRi]
    · simp [R,h]
  have hRlocal (j) : (R j).edgeSet ⊆ D.drawing.localEdges := by
    by_cases h : j = i
    · subst j
      rw [hRi]
      exact hQe.trans (union_subset ((Y.branch_on_cycle i).trans inter_subset_right)
        (singleton_subset_iff.mpr ((F.circle k).edges_local he)))
    · exact (by simpa [R,h] using ((Y.branch_on_cycle j).trans inter_subset_right :
        (Y.branches.path j).edgeSet ⊆ D.drawing.localEdges))
  have hExact := Y.oldReplacement_edge_support T hS hT hout R hRends
    (fun j k hj => (Y.branches.disjoint_vertices j k hj).mono (hRV j) (hRV k))
    (fun i v hv => Y.branch_closed i ((D.drawing.vertex_mem_pathImage_iff _ _).mpr (hRV i hv))) hRlocal
  have heR : e ∈ {e | ∃ j, e ∈ (R j).edgeSet} := ⟨i,hRi.symm ▸ heQ⟩
  rw [hExact] at heR
  exact heS heR.1

/-- Actual closed-disc contact collapse with no center vertex assumption.
The retained inner circle family is arbitrary as long as it is strictly
inside the working disk; all genuine overlap branches are contracted. -/
theorem exists_actualInternalContactCollapse (Y : ActualConvexInputs C S)
    (F : NestedJordanCycles D s) (T : Set G.Vertex)
    (hS : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hG : SimpleFiniteGraph G)
    (hStrict : ∀ i, (F.circle i).disk.closedDisk ⊆ D.disk.openDisk) :
    ∃ (P : PhysicalPiecePartition F S) (A : SpanningSeams P)
      (K : ∀ i, CircleOrderCertificate P i), Nonempty (InternalContactCollapse P T hS.1 A K) := by
  classical
  have hExt : ∃ t ∈ S.vertexSet, D.drawing.vertexPoint t ∉ D.disk.closedDisk := by
    obtain ⟨t,ht⟩ := hT
    exact ⟨t,hS.1 ht,hout t ht⟩
  obtain ⟨P⟩ := exists_physicalPartition_spanning (C:=F) hS.2.1 hG hExt
  obtain ⟨A⟩ := exists_spanningSeams_without_center P hExt
  let K i := Classical.choice (circle_order_of_two_branches P i
    (two_contact_branches_from_unique Y P T hS hT hout i))
  exact ⟨P,A,K,exists_internalContactCollapse P A K T hS hout hStrict⟩

#print axioms two_contact_branches_from_unique
#print axioms exists_actualInternalContactCollapse
end
end Q23.Repair.Normalization
