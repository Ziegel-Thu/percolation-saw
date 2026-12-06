import RepairCombingCutAnnularNormalizationBagOverlap
import RepairCombingCutPhysicalPieces

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s} {hw : 4 ≤ a}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}

private theorem active_path_edges_disjoint (P Q : AnnularActivePiece R hw S)
    (h : P ≠ Q) : Disjoint (P.val.path S).edgeSet (Q.val.path S).edgeSet := by
  apply disjoint_left.mpr
  intro e hp hq
  rw [(P.val.path_spec S).2.2.2.2.2] at hp
  rw [(Q.val.path_spec S).2.2.2.2.2] at hq
  obtain ⟨i,hi,hip⟩ := hp
  obtain ⟨j,hj,hjq⟩ := hq
  have hij := S.edge_injective (hi.symm.trans hj)
  exact h (Subtype.ext (P.val.edge_unique Q.val hip (hij.symm ▸ hjq)))

private theorem active_path_avoids_boundary_edges
    (P : AnnularActivePiece R hw S) (j : Fin a)
    (hj : j = R.toWeakRailedAnnulus.trimOuterIndex 1 hw ∨
      j = R.toWeakRailedAnnulus.trimInnerIndex 1 hw) :
    Disjoint (P.val.path S).edgeSet (R.circle j).cycle.edgeSet := by
  apply disjoint_left.mpr
  intro e he hrow
  let t : UnitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have hloc := (P.geometry R hw S).1 he
  have h₀ : t ≠ intervalZero := fun h => by
    have hh := congrArg Subtype.val h
    norm_num [t,intervalZero] at hh
  have h₁ : t ≠ intervalOne := fun h => by
    have hh := congrArg Subtype.val h
    norm_num [t,intervalOne] at hh
  have harc : A.drawing.edgeArc e hloc t ∈ A.drawing.edgeImage e :=
    mem_iUnion.mpr ⟨hloc,t,rfl⟩
  have horig : A.drawing.edgeArc e hloc t ∈ A.drawing.pathInterior (P.val.path S) := by
    refine ⟨Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,harc⟩⟩),?_⟩
    rintro (h|h)
    · exact A.drawing.arc_avoids_vertices e hloc t h₀ h₁ _ h
    · exact A.drawing.arc_avoids_vertices e hloc t h₀ h₁ _ (mem_singleton_iff.mp h)
  have hwork := (P.geometry R hw S).2 horig
  have hb : A.drawing.edgeArc e hloc t ∈ (R.circle j).disk.boundary := by
    rw [← (R.circle j).image_eq_boundary]
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hrow,harc⟩⟩)
  rw [(R.circle j).disk.boundary_eq_closed_sdiff_open] at hb
  rcases hj with rfl|rfl
  · exact hb.2 hwork.1
  · exact hwork.2 hb.1

theorem active_endpoints_not_in_other_row
    (P : AnnularActivePiece R hw S) (j : Fin a)
    (hj₁ : j ≠ R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
    (hj₂ : j ≠ R.toWeakRailedAnnulus.trimInnerIndex 1 hw) :
    (P.val.path S).start ∉ (R.circle j).cycle.vertexSet ∧
      (P.val.path S).finish ∉ (R.circle j).cycle.vertexSet := by
  constructor <;> intro h
  · rw [(P.val.path_spec S).2.2.1] at h
    rcases P.val.property.1 with hO|hI
    · exact disjoint_left.mp (R.circle_vertices_disjoint _ _ hj₁) h hO
    · exact disjoint_left.mp (R.circle_vertices_disjoint _ _ hj₂) h hI
  · rw [(P.val.path_spec S).2.2.2.1] at h
    rcases P.val.property.2.1 with hO|hI
    · exact disjoint_left.mp (R.circle_vertices_disjoint _ _ hj₁) h hO
    · exact disjoint_left.mp (R.circle_vertices_disjoint _ _ hj₂) h hI

/-- At most two concrete active old pieces meet one normalized zero fiber.
A boundary fiber only sees its two paid source incidences; a strictly
interior fiber cannot create any overlap of two distinct active interiors. -/
theorem annular_active_normalized_fiber_multiplicity (hspan : S.vertexSet = univ)
    (O : PendantGraphInput.SpliceOrder B) (i : Fin B.count)
    (P Q U : AnnularActivePiece R hw S)
    (hP : ((P.val.path S).vertexSet ∩ (B.branch i).vertexSet).Nonempty)
    (hQ : ((Q.val.path S).vertexSet ∩ (B.branch i).vertexSet).Nonempty)
    (hU : ((U.val.path S).vertexSet ∩ (B.branch i).vertexSet).Nonempty) :
    P = Q ∨ P = U ∨ Q = U := by
  by_contra! hne
  have hgeneric (hd : ∀ W : AnnularActivePiece R hw S,
      Disjoint (W.val.path S).edgeSet (B.branch i).edgeSet) : False := by
    have one (W : AnnularActivePiece R hw S)
        (hW : ((W.val.path S).vertexSet ∩ (B.branch i).vertexSet).Nonempty) :
        ∃ e ∈ (W.val.path S).edgeSet, e ∈ S.edgeSet \ annularWorkZeroEdges R ∧
          (G.src e ∈ (B.branch i).vertexSet ∨ G.dst e ∈ (B.branch i).vertexSet) := by
      obtain ⟨v,hv,hv'⟩ := hW
      exact B.source_path_contact_supplies_paid_edge i _ (W.val.path_spec S).2.1
        (W.val.path_edgeSet_subset S) (hd W) hv hv'
    obtain ⟨e,he,heP,hei⟩ := one P hP
    obtain ⟨f,hf,hfP,hfi⟩ := one Q hQ
    obtain ⟨g,hg,hgP,hgi⟩ := one U hU
    rcases B.no_three_paid_source_edges_at_branch hspan O i e f g heP hfP hgP hei hfi hgi with h|h|h
    · exact disjoint_left.mp (active_path_edges_disjoint P Q hne.1) he (h.symm ▸ hf)
    · exact disjoint_left.mp (active_path_edges_disjoint P U hne.2.1) he (h.symm ▸ hg)
    · exact disjoint_left.mp (active_path_edges_disjoint Q U hne.2.2) hf (h.symm ▸ hg)
  by_cases hi : 0 < (B.branch i).length
  · obtain ⟨j,_,hV,hE⟩ := annular_work_branch_circle R B i hi
    by_cases hj : j = R.toWeakRailedAnnulus.trimOuterIndex 1 hw ∨
        j = R.toWeakRailedAnnulus.trimInnerIndex 1 hw
    · exact hgeneric (fun W => (active_path_avoids_boundary_edges W j hj).mono_right hE)
    · have hn₁ : j ≠ R.toWeakRailedAnnulus.trimOuterIndex 1 hw := fun h => hj (Or.inl h)
      have hn₂ : j ≠ R.toWeakRailedAnnulus.trimInnerIndex 1 hw := fun h => hj (Or.inr h)
      have h₁ := active_endpoints_not_in_other_row P j hn₁ hn₂
      have h₂ := active_endpoints_not_in_other_row Q j hn₁ hn₂
      exact B.disjoint_source_interiors_no_new_branch_overlap _ _ (Q.val.path_vertexSet_subset S)
        (Q.val.path_edgeSet_subset S)
        ((P.val.interiors_disjoint S Q.val (fun h => hne.1 (Subtype.ext h))).mono_right sdiff_subset) i
        (fun h => h₁.1 (hV h)) (fun h => h₁.2 (hV h))
        (fun h => h₂.1 (hV h)) (fun h => h₂.2 (hV h)) ⟨hP,hQ⟩
  · apply hgeneric
    intro W
    apply disjoint_left.mpr
    rintro e _ ⟨k,rfl⟩
    have := k.isLt
    omega

end Q23.Repair
#print axioms Q23.Repair.annular_active_normalized_fiber_multiplicity
