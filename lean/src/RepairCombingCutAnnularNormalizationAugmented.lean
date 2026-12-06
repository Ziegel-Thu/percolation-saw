import RepairCombingCutAnnularNormalizationUnique

open Set
namespace Q23.Repair
namespace ClosedEdgeBranchPartition
noncomputable section

variable {G : FiniteMultigraph} {S : GraphCycle G} {Z : Set G.Edge}
  (B : ClosedEdgeBranchPartition Z S)

abbrev AugKey := Fin B.count ⊕ {v : G.Vertex // v ∉ S.vertexSet}

instance : Fintype B.AugKey := by
  classical
  unfold AugKey
  letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
  letI : Fintype {v : G.Vertex // v ∉ S.vertexSet} := Fintype.ofFinite _
  infer_instance

def augEquiv : B.AugKey ≃ Fin (Fintype.card B.AugKey) := Fintype.equivFin _

def augKey (v : G.Vertex) : B.AugKey := by
  classical
  exact if h : v ∈ S.vertexSet then .inl (B.annularBranchAt v h) else .inr ⟨v,h⟩

theorem augKey_eq_inl {v : G.Vertex} {i : Fin B.count} :
    B.augKey v = Sum.inl i ↔ v ∈ (B.branch i).vertexSet := by
  classical
  unfold augKey
  split_ifs with hv
  · exact ⟨fun h => (Sum.inl.inj h) ▸ B.annularBranchAt_mem v hv,
      fun h => congrArg Sum.inl (B.annular_branch_eq (B.annularBranchAt_mem v hv) h)⟩
  · exact ⟨fun h => h.elim,fun h => (hv (B.vertices_on_cycle i h)).elim⟩

theorem augKey_eq_inr {v : G.Vertex} {w : {v : G.Vertex // v ∉ S.vertexSet}} :
    B.augKey v = Sum.inr w ↔ v = w.val := by
  classical
  unfold augKey
  split_ifs with hv
  · exact ⟨fun h => h.elim,fun h => (w.property (h ▸ hv)).elim⟩
  · exact ⟨fun h => congrArg Subtype.val (Sum.inr.inj h),
      fun h => congrArg Sum.inr (Subtype.ext h)⟩

/-- Same old edge indices, with actual zero runs plus singleton off-source
vertices. No graph spanning premise and no synthetic vertex. -/
abbrev augGraph : FiniteMultigraph where
  vertexCount := Fintype.card B.AugKey
  edgeCount := G.edgeCount
  src e := B.augEquiv (B.augKey (G.src e))
  dst e := B.augEquiv (B.augKey (G.dst e))

def augVertex (v : G.Vertex) : B.augGraph.Vertex := B.augEquiv (B.augKey v)

theorem augVertex_in_source_iff (v : G.Vertex) :
    (∃ i : Fin B.count, B.augVertex v = B.augEquiv (Sum.inl i)) ↔ v ∈ S.vertexSet := by
  constructor
  · rintro ⟨i,hi⟩
    exact B.vertices_on_cycle i (B.augKey_eq_inl.mp (B.augEquiv.injective hi))
  · intro h
    exact ⟨B.annularBranchAt v h,congrArg B.augEquiv
      (B.augKey_eq_inl.mpr (B.annularBranchAt_mem v h))⟩

theorem augVertex_surjective : Function.Surjective B.augVertex := by
  intro x
  obtain ⟨q,rfl⟩ := B.augEquiv.surjective x
  cases q with
  | inl i =>
    exact ⟨(B.branch i).start,congrArg B.augEquiv (B.augKey_eq_inl.mpr ⟨0,rfl⟩)⟩
  | inr v => exact ⟨v.val,congrArg B.augEquiv (B.augKey_eq_inr.mpr rfl)⟩

theorem augVertex_fibers (x : B.augGraph.Vertex) :
    (∃ i : Fin B.count, B.augVertex ⁻¹' {x} = (B.branch i).vertexSet) ∨
      (Disjoint (B.augVertex ⁻¹' {x}) S.vertexSet ∧ (B.augVertex ⁻¹' {x}).Subsingleton) := by
  obtain ⟨w,rfl⟩ := B.augEquiv.surjective x
  cases w with
  | inl i =>
    left
    refine ⟨i,?_⟩
    ext v
    change B.augEquiv (B.augKey v) = B.augEquiv (Sum.inl i) ↔ _
    exact B.augEquiv.injective.eq_iff.trans B.augKey_eq_inl
  | inr w =>
    right
    let y : B.augGraph.Vertex := B.augEquiv (Sum.inr w)
    change Disjoint (B.augVertex ⁻¹' {y}) S.vertexSet ∧ (B.augVertex ⁻¹' {y}).Subsingleton
    have h : B.augVertex ⁻¹' {y} = {w.val} := by
      ext v
      change B.augEquiv (B.augKey v) = B.augEquiv (Sum.inr w) ↔ v = w.val
      exact B.augEquiv.injective.eq_iff.trans B.augKey_eq_inr
    rw [h]
    exact ⟨disjoint_left.mpr (fun v hv h => w.property ((mem_singleton_iff.mp hv) ▸ h)),
      subsingleton_singleton⟩

/-- The paid source survives on exactly the old source branches. Off-source
singletons are deliberately not included in its vertex set. -/
def augSource (O : PendantGraphInput.SpliceOrder B) : GraphCycle B.augGraph where
  length := B.count
  length_ge_two := O.geTwo
  vertex i := B.augEquiv (Sum.inl (O.order i))
  edge i := O.seam i
  vertex_injective := B.augEquiv.injective.comp (Sum.inl_injective.comp O.order.injective)
  edge_injective := O.seam_injective
  incidence := by
    intro i
    have hstart (i) : B.augKey (O.start i) = Sum.inl (O.order i) := by
      apply B.augKey_eq_inl.mpr
      rcases O.orient i with ⟨h,_⟩|⟨h,_⟩
      · exact ⟨0,h⟩
      · exact ⟨Fin.last _,h⟩
    have hfinish (i) : B.augKey (O.finish i) = Sum.inl (O.order i) := by
      apply B.augKey_eq_inl.mpr
      rcases O.orient i with ⟨_,h⟩|⟨_,h⟩
      · exact ⟨Fin.last _,h⟩
      · exact ⟨0,h⟩
    rcases O.seam_incident i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨congrArg B.augEquiv ((congrArg B.augKey h₁).trans (hfinish i)),
        congrArg B.augEquiv ((congrArg B.augKey h₂).trans (hstart _))⟩
    · exact Or.inr ⟨congrArg B.augEquiv ((congrArg B.augKey h₁).trans (hstart _)),
        congrArg B.augEquiv ((congrArg B.augKey h₂).trans (hfinish i))⟩

theorem augSource_edges (O : PendantGraphInput.SpliceOrder B) :
    (B.augSource O).edgeSet = (show Set G.Edge from S.edgeSet \ Z) := O.exact_seams

theorem augSource_vertex_iff (O : PendantGraphInput.SpliceOrder B) (v : G.Vertex) :
    B.augVertex v ∈ (B.augSource O).vertexSet ↔ v ∈ S.vertexSet := by
  rw [← B.augVertex_in_source_iff v]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨O.order i,hi.symm⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := O.order.surjective i
    exact ⟨j,(congrArg (fun i => B.augEquiv (Sum.inl i)) hj).trans hi.symm⟩

end
end ClosedEdgeBranchPartition
end Q23.Repair
#print axioms Q23.Repair.ClosedEdgeBranchPartition.augVertex_surjective
#print axioms Q23.Repair.ClosedEdgeBranchPartition.augSource_edges
#print axioms Q23.Repair.ClosedEdgeBranchPartition.augSource_vertex_iff

#print axioms Q23.Repair.ClosedEdgeBranchPartition.augVertex_fibers
