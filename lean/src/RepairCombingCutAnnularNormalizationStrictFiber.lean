import RepairCombingCutAnnularNormalizationActiveMultiplicity

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s} {hw : 4 ≤ a}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}

theorem annular_fiber_subset_intersected_row (i : Fin B.count) (j : Fin a)
    (h : ((R.circle j).cycle.vertexSet ∩ (B.branch i).vertexSet).Nonempty) :
    (B.branch i).vertexSet ⊆ (R.circle j).cycle.vertexSet := by
  obtain ⟨v,hv,hv'⟩ := h
  by_cases hi : 0 < (B.branch i).length
  · obtain ⟨l,_,hV,_⟩ := annular_work_branch_circle R B i hi
    have hl : l = j := by
      by_contra h
      exact disjoint_left.mp (R.circle_vertices_disjoint l j h) (hV hv') hv
    exact hl ▸ hV
  · obtain ⟨k,hk⟩ := hv'
    rintro _ ⟨l,rfl⟩
    have he : l = k := Fin.ext (by have := k.isLt; have := l.isLt; omega)
    rw [he,hk]
    exact hv

theorem annular_strict_fiber_active_unique (i : Fin B.count) (j : Fin a)
    (hj₁ : j ≠ R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
    (hj₂ : j ≠ R.toWeakRailedAnnulus.trimInnerIndex 1 hw)
    (h : ((R.circle j).cycle.vertexSet ∩ (B.branch i).vertexSet).Nonempty)
    (P Q : AnnularActivePiece R hw S)
    (hP : ((P.val.path S).vertexSet ∩ (B.branch i).vertexSet).Nonempty)
    (hQ : ((Q.val.path S).vertexSet ∩ (B.branch i).vertexSet).Nonempty) : P = Q := by
  by_contra hn
  have hV := annular_fiber_subset_intersected_row i j h
  have h₁ := active_endpoints_not_in_other_row P j hj₁ hj₂
  have h₂ := active_endpoints_not_in_other_row Q j hj₁ hj₂
  exact B.disjoint_source_interiors_no_new_branch_overlap _ _ (Q.val.path_vertexSet_subset S)
    (Q.val.path_edgeSet_subset S)
    ((P.val.interiors_disjoint S Q.val (fun h => hn (Subtype.ext h))).mono_right sdiff_subset) i
    (fun h => h₁.1 (hV h)) (fun h => h₁.2 (hV h))
    (fun h => h₂.1 (hV h)) (fun h => h₂.2 (hV h)) ⟨hP,hQ⟩

theorem annular_fiber_row_unique (i : Fin B.count) (j k : Fin a)
    (hj : ((R.circle j).cycle.vertexSet ∩ (B.branch i).vertexSet).Nonempty)
    (hk : ((R.circle k).cycle.vertexSet ∩ (B.branch i).vertexSet).Nonempty) : j = k := by
  by_contra hn
  obtain ⟨v,hv,hB⟩ := hk
  exact disjoint_left.mp (R.circle_vertices_disjoint _ _ hn)
    (annular_fiber_subset_intersected_row i j hj hB) hv

end Q23.Repair
#print axioms Q23.Repair.annular_strict_fiber_active_unique
#print axioms Q23.Repair.annular_fiber_row_unique
