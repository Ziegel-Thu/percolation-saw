import RepairDryWellPreparationInternalCollapse
import RepairDryWellPreparationPendantActualSplice

open Set
namespace Q23.Repair.Normalization
noncomputable section

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private def singlePhysicalPath (e : G.Edge) (h : G.src e ≠ G.dst e) : GraphPath G where
  length := 1
  vertex := ![G.src e,G.dst e]
  edge := fun _ => e
  vertex_injective := by
    intro v w hv
    fin_cases v <;> fin_cases w <;> simp_all
  incidence := by
    intro i
    fin_cases i
    exact Or.inl ⟨rfl,rfl⟩

private theorem singlePhysicalPath_edges (e : G.Edge) (h : G.src e ≠ G.dst e) :
    (singlePhysicalPath e h).edgeSet = {e} := by
  ext f
  change (∃ _ : Fin 1, e = f) ↔ f ∈ ({e} : Set G.Edge)
  simp [eq_comm]

/-- When S spans, every uncontracted old physical edge already has both
ends on S. No longer circle-only suppression route is necessary. The
exact model is built from the maximal zero S runs and actual singleton
edges, without asking for an impossible protected graph center. -/
theorem exists_physicalPartition_spanning (hspan : S.vertexSet = univ)
    (hSimple : SimpleFiniteGraph G)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk) :
    Nonempty (PhysicalPiecePartition C S) := by
  classical
  obtain ⟨t,ht,hot⟩ := hExt
  obtain ⟨B⟩ := original_contact_branch_partition C S t ht hot
  let R := {e : G.Edge // e ∈ retainedEdges C S \ (S.edgeSet ∩ circleEdges C)}
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  letI : Fintype R := Fintype.ofFinite R
  let F : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let p := fun i => singlePhysicalPath (F i).val (hSimple.1 (F i).val)
  have hp (i : Fin (Fintype.card R)) : (p i).edgeSet = {(F i).val} :=
    singlePhysicalPath_edges _ _
  refine ⟨B.withRoutes _ p (fun _ => by change 0 < (1 : ℕ); omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i e he
    rw [hp,mem_singleton_iff] at he
    exact he.symm ▸ (F i).property.1
  · intro i
    rw [hspan]
    exact mem_univ _
  · intro i
    rw [hspan]
    exact mem_univ _
  · intro i j hj
    have h₁ : 0 < j.val := hj.1
    have h₂ : j.val < 1 := hj.2
    omega
  · intro i j _ k hk
    have h₁ : 0 < k.val := hk.1
    have h₂ : k.val < 1 := hk.2
    omega
  · intro i e he
    rw [hp,mem_singleton_iff] at he
    exact he.symm ▸ (F i).property.2
  · intro e he
    let x : R := ⟨e,he⟩
    refine ⟨F.symm x,?_,?_⟩
    · change e ∈ (p (F.symm x)).edgeSet
      rw [hp,F.apply_symm_apply]
      exact mem_singleton _
    · intro k hk
      change e ∈ (p k).edgeSet at hk
      rw [hp,mem_singleton_iff] at hk
      apply F.injective
      rw [F.apply_symm_apply]
      exact Subtype.ext hk.symm

private def PhysicalPiecePartition.contactBranchPartition
    (P : PhysicalPiecePartition C S) : ClosedEdgeBranchPartition (circleEdges C) S where
  count := P.branchCount
  branch := P.branch
  vertices_on_cycle := P.branch_in_S
  edges_on_cycle := P.branch_zero
  vertex_disjoint := P.branch_disjoint
  cover_vertices := P.covers_S
  cover_edges := by
    intro e he
    obtain ⟨k,hk,_⟩ := P.edge_owner e (Or.inl he.1)
    cases k with
    | inl x => exact ⟨x,hk⟩
    | inr f => exact (P.route_contains_no_contact_edge f e hk he).elim

/-- Same physical cyclic seam order, now for the true internal contact
collapse. A nonempty exterior supplies two distinct omitted cycle edges. -/
theorem exists_spanningSeams_without_center (P : PhysicalPiecePartition C S)
    (hExt : ∃ v ∈ S.vertexSet, D.drawing.vertexPoint v ∉ D.disk.closedDisk) :
    Nonempty (SpanningSeams P) := by
  obtain ⟨e,he,f,hf,hn⟩ := PendantGraphInput.omitted_edges_of_exterior_vertex hExt
  have hLocal : circleEdges C ⊆ D.drawing.localEdges := by
    intro g hg
    obtain ⟨i,hi⟩ := mem_iUnion.mp hg
    exact (C.circle i).edges_local hi
  have hm : ∃ e ∈ S.edgeSet \ circleEdges C, ∃ f ∈ S.edgeSet \ circleEdges C, e ≠ f :=
    ⟨e,⟨he.1,fun h => he.2 (hLocal h)⟩,f,⟨hf.1,fun h => hf.2 (hLocal h)⟩,hn⟩
  obtain ⟨O⟩ := PendantGraphInput.exists_spliceOrder P.contactBranchPartition hm
  refine ⟨⟨P.branchCount,O.geTwo,O.order,O.seam,O.seam_injective,O.exact_seams,?_⟩⟩
  intro i
  have htwo : 2 ≤ P.branchCount := O.geTwo
  let j := cycleNext P.branchCount (by omega) i
  have hv (i : Fin P.branchCount) : O.start i ∈ (P.branch (O.order i)).vertexSet := by
    rcases O.orient i with ⟨h,_⟩|⟨h,_⟩
    · exact h ▸ (show (P.branch (O.order i)).start ∈ _ from ⟨0,rfl⟩)
    · exact h ▸ (show (P.branch (O.order i)).finish ∈ _ from ⟨Fin.last _,rfl⟩)
  have hw (i : Fin P.branchCount) : O.finish i ∈ (P.branch (O.order i)).vertexSet := by
    rcases O.orient i with ⟨_,h⟩|⟨_,h⟩
    · exact h ▸ (show (P.branch (O.order i)).finish ∈ _ from ⟨Fin.last _,rfl⟩)
    · exact h ▸ (show (P.branch (O.order i)).start ∈ _ from ⟨0,rfl⟩)
  rcases O.seam_incident i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁.symm ▸ hw i,h₂.symm ▸ hv j⟩
  · exact Or.inr ⟨h₁.symm ▸ hv j,h₂.symm ▸ hw i⟩

#print axioms exists_physicalPartition_spanning
#print axioms exists_spanningSeams_without_center
end
end Q23.Repair.Normalization
