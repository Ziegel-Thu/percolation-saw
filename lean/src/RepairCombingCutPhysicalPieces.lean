import RepairCombingCutContactPartition
import RepairPathOps

open Set
namespace Q23.Repair
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}

/-- Work markers are actual vertex contacts of the original cycle. -/
def annularWorkMarkers (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G) :
    Set (Fin S.length) :=
  {i | S.vertex i ∈ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet ∨
    S.vertex i ∈ (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).cycle.vertexSet}

variable (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G)

local notation "O" => R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
local notation "I" => R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)
local notation "W" => R.toWeakRailedAnnulus.trimOpen 1 hw
local notation "d" => A.drawing

/-- An active interval passes physically through work; abstract excursions
outside the ambient annulus are excluded. -/
def AnnularActivePiece :=
  {P : AnnularContactInterval (annularWorkMarkers R hw S) //
    ((d).pathInterior (P.path S) ∩ W).Nonempty}

private theorem annular_marker_not_work {j : Fin S.length}
    (h : j ∈ annularWorkMarkers R hw S) : (d).vertexPoint (S.vertex j) ∉ W := by
  intro hx
  rcases h with hO | hI
  · have hb := ((O).mem_boundary_iff_vertex _).mpr hO
    rw [(O).disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hx.1
  · have hb := ((I).mem_boundary_iff_vertex _).mpr hI
    rw [(I).disk.boundary_eq_closed_sdiff_open] at hb
    exact hx.2 hb.1

/-- Every point of the original cycle in the open work annulus is covered by
a finite concrete active piece, including vertices as well as arc points. -/
theorem annular_cycle_work_covered_by_active_pieces
    (hm : ∃ i ∈ annularWorkMarkers R hw S, ∃ j ∈ annularWorkMarkers R hw S, i ≠ j) :
    (d).cycleImage S ∩ W ⊆ ⋃ P : AnnularActivePiece R hw S, (d).pathInterior (P.val.path S) := by
  intro x hx
  have add (P : AnnularContactInterval (annularWorkMarkers R hw S))
      (h : x ∈ (d).pathImage (P.path S)) :
      x ∈ ⋃ P : AnnularActivePiece R hw S, (d).pathInterior (P.val.path S) := by
    have hp : x ∈ (d).pathInterior (P.path S) := by
      refine ⟨h,?_⟩
      intro hn
      have hs := P.path_spec S
      rcases hn with hs' | ht'
      · apply annular_marker_not_work R hw S (j := P.left) P.property.1
        rw [← hs.2.2.1,← (show x = _ from hs')]
        exact hx.2
      · apply annular_marker_not_work R hw S (j := P.right) P.property.2.1
        rw [← hs.2.2.2.1,← mem_singleton_iff.mp ht']
        exact hx.2
    exact mem_iUnion.mpr ⟨⟨P,x,hp,hx.2⟩,hp⟩
  rcases hx.1 with ⟨v,⟨j,rfl⟩,rfl⟩ | h
  · obtain ⟨P,hP⟩ := AnnularContactInterval.exists_interval_of_edge hm j
    apply add P
    refine Or.inl ⟨S.vertex j,?_ ,rfl⟩
    rw [(P.path_spec S).2.2.2.2.1]
    exact ⟨j,rfl,hP.le⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp h
    have hp : ∃ (_ : e ∈ S.edgeSet), x ∈ (d).edgeImage e := mem_iUnion.mp he
    obtain ⟨⟨j,rfl⟩,hxE⟩ := hp
    obtain ⟨P,hP⟩ := AnnularContactInterval.exists_interval_of_edge hm j
    apply add P
    have he : S.edge j ∈ (P.path S).edgeSet := by
      rw [(P.path_spec S).2.2.2.2.2]
      exact ⟨j,rfl,hP⟩
    exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨he,hxE⟩⟩)

theorem AnnularActivePiece.geometry (P : AnnularActivePiece R hw S) :
    (P.val.path S).edgeSet ⊆ (d).localEdges ∧ (d).pathInterior (P.val.path S) ⊆ W := by
  apply annular_consecutive_contact_path_in_work R hw _ ?_ P.property
  intro j hj hk
  have hv : (P.val.path S).vertex j ∈ (P.val.path S).vertexSet \
      {(P.val.path S).start,(P.val.path S).finish} := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro (h | h)
    · have he := congrArg Fin.val ((P.val.path S).vertex_injective h)
      change j.val = 0 at he
      omega
    · have he := congrArg Fin.val ((P.val.path S).vertex_injective h)
      change j.val = (P.val.path S).length at he
      omega
  obtain ⟨q,hq,hinner⟩ := P.val.path_inner_vertex S hv
  have hm := P.val.inner_vertex_is_not_marker hinner
  rw [hq]
  exact ⟨fun h => hm (Or.inl h),fun h => hm (Or.inr h)⟩

/-- A physical piece is transverse precisely when its marked endpoints belong
to different work boundaries. -/
def AnnularActivePiece.transverse (P : AnnularActivePiece R hw S) : Prop :=
  ((P.val.path S).start ∈ (O).cycle.vertexSet ∧ (P.val.path S).finish ∈ (I).cycle.vertexSet) ∨
  ((P.val.path S).start ∈ (I).cycle.vertexSet ∧ (P.val.path S).finish ∈ (O).cycle.vertexSet)

def AnnularActivePiece.cap (P : AnnularActivePiece R hw S) : Prop :=
  ((P.val.path S).start ∈ (O).cycle.vertexSet ∧ (P.val.path S).finish ∈ (O).cycle.vertexSet) ∨
  ((P.val.path S).start ∈ (I).cycle.vertexSet ∧ (P.val.path S).finish ∈ (I).cycle.vertexSet)

theorem AnnularActivePiece.transverse_or_cap (P : AnnularActivePiece R hw S) :
    P.transverse R hw S ∨ P.cap R hw S := by
  have h₁ := P.val.property.1
  have h₂ := P.val.property.2.1
  change S.vertex P.val.left ∈ (O).cycle.vertexSet ∨ S.vertex P.val.left ∈ (I).cycle.vertexSet at h₁
  change S.vertex P.val.right ∈ (O).cycle.vertexSet ∨ S.vertex P.val.right ∈ (I).cycle.vertexSet at h₂
  rw [← (P.val.path_spec S).2.2.1] at h₁
  rw [← (P.val.path_spec S).2.2.2.1] at h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
  · exact Or.inl (Or.inl ⟨h₁,h₂⟩)
  · exact Or.inl (Or.inr ⟨h₁,h₂⟩)
  · exact Or.inr (Or.inr ⟨h₁,h₂⟩)

def AnnularTransversePiece :=
  {P : AnnularActivePiece R hw S // P.transverse R hw S}

instance : Finite (AnnularTransversePiece R hw S) := by
  unfold AnnularTransversePiece AnnularActivePiece AnnularContactInterval
  infer_instance

instance : Fintype (AnnularTransversePiece R hw S) := Fintype.ofFinite _

/-- Orient the complete original transverse path from outer to inner without
changing its physical support. -/
private theorem annular_oriented_transverse_exists (P : AnnularTransversePiece R hw S) :
    ∃ q : GraphPath G, q.length = (P.val.val.path S).length ∧
      q.start ∈ (O).cycle.vertexSet ∧ q.finish ∈ (I).cycle.vertexSet ∧
      q.vertexSet = (P.val.val.path S).vertexSet ∧ q.edgeSet = (P.val.val.path S).edgeSet ∧
      ({q.start,q.finish} : Set G.Vertex) = {(P.val.val.path S).start,(P.val.val.path S).finish} ∧
      (d).pathInterior q = (d).pathInterior (P.val.val.path S) := by
  rcases P.property with h | h
  · exact ⟨P.val.val.path S,rfl,h.1,h.2,rfl,rfl,rfl,rfl⟩
  · obtain ⟨q,h₁,h₂,h₃,h₄,h₅⟩ := graphPath_reverse_exists (P.val.val.path S)
    refine ⟨q,h₁,h₂.symm ▸ h.2,h₃.symm ▸ h.1,h₄,h₅,?_,?_⟩
    · rw [h₂,h₃,Set.pair_comm]
    · unfold LocalDrawing.pathInterior LocalDrawing.pathImage
      rw [h₄,h₅,h₂,h₃,Set.pair_comm]

/-- All transverse physical pieces, with no extra clipping or splitting,
produce the original graph's river family. Count is exactly the number of
transverse pieces, so a subsequent estimate cannot bypass that quantity. -/
theorem annular_original_rivers_of_work_contacts :
    ∃ P : AnnularOriginalRivers R S,
      P.count = Fintype.card (AnnularTransversePiece R hw S) ∧
      (⋃ i, (d).pathInterior (P.river i)) =
      ⋃ J : AnnularTransversePiece R hw S, (d).pathInterior (J.val.val.path S) := by
  let k := Fintype.card (AnnularTransversePiece R hw S)
  let E : Fin k ≃ AnnularTransversePiece R hw S := (Fintype.equivFin _).symm
  let q (i : Fin k) := Classical.choose (annular_oriented_transverse_exists R hw S (E i))
  have H (i : Fin k) := Classical.choose_spec (annular_oriented_transverse_exists R hw S (E i))
  have hV (i : Fin k) : (q i).vertexSet ⊆ S.vertexSet := by
    rw [(H i).2.2.2.1]
    exact (E i).val.val.path_vertexSet_subset S
  have hE (i : Fin k) : (q i).edgeSet ⊆ S.edgeSet := by
    rw [(H i).2.2.2.2.1]
    exact (E i).val.val.path_edgeSet_subset S
  have hd (i j : Fin k) (hne : i ≠ j) :
      Disjoint ((q i).vertexSet \ {(q i).start,(q i).finish}) (q j).vertexSet := by
    rw [(H i).2.2.2.1,(H j).2.2.2.1,(H i).2.2.2.2.2.1]
    exact (E i).val.val.interiors_disjoint S (E j).val.val
      (fun h => hne (E.injective (Subtype.ext (Subtype.ext h))))
  let P : AnnularOriginalRivers R S :=
    ⟨hw,k,q,fun i => (H i).1.symm ▸ ((E i).val.val.path_spec S).2.1,hV,hE,
      fun i => (H i).2.2.2.2.1.symm ▸ ((E i).val.geometry R hw S).1,
      fun i => (H i).2.1,fun i => (H i).2.2.1,
      fun i => (H i).2.2.2.2.2.2.symm ▸ ((E i).val.geometry R hw S).2,hd,
      fun i _ hv e he hi => (q i).consumes_cycle_incidence_at_inner_vertex S (hV i) (hE i) hv e he hi⟩
  refine ⟨P,rfl,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    change x ∈ (d).pathInterior (q i) at hi
    rw [(H i).2.2.2.2.2.2] at hi
    exact mem_iUnion.mpr ⟨E i,hi⟩
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := E.surjective j
    exact mem_iUnion.mpr ⟨i,(H i).2.2.2.2.2.2.symm ▸ hj⟩

/-- Exact reduction of the nontrivial contact branch to the two Step 3
estimates: exclusion of deep cap points and the quantitative transverse
piece count. These are posed on the just-extracted original pieces. -/
theorem annular_bounded_river_cut_of_physical_estimates (N : ℕ)
    (ha : 22 * tau N + 36 ≤ a)
    (T : Set G.Vertex) (hS : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hm : ∃ i ∈ annularWorkMarkers R hw S, ∃ j ∈ annularWorkMarkers R hw S, i ≠ j)
    (hcount : Fintype.card (AnnularTransversePiece R hw S) ≤ 2 * tau N + 2)
    (hcap : ∀ J : AnnularActivePiece R hw S, J.cap R hw S →
      Disjoint ((d).pathInterior (J.val.path S))
        (R.toWeakRailedAnnulus.trimClosed (2 * tau N + 4) (combing_cut_fit N a ha))) :
    ∃ cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha),
      cut.count ≤ 2 * tau N + 2 ∧ T ⊆ riverRetainedVertices S cut.river := by
  let b := 2 * tau N + 4
  have hfit := combing_cut_fit N a ha
  obtain ⟨P,hP,hPimg⟩ := annular_original_rivers_of_work_contacts R hw S
  have hsub : R.toWeakRailedAnnulus.trimClosed b hfit ⊆ W := by
    let i := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
    let j := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
    let i' := R.toWeakRailedAnnulus.trimOuterIndex b hfit
    let j' := R.toWeakRailedAnnulus.trimInnerIndex b hfit
    have h₁ : i.val < i'.val := by dsimp [i,i',b,WeakRailedAnnulus.trimOuterIndex]; omega
    have h₂ : j'.val < j.val := by dsimp [j,j',b,WeakRailedAnnulus.trimInnerIndex]; omega
    exact fun _ hx => ⟨R.nested i i' h₁ hx.1,fun h => hx.2 (R.nested j' j h₂ h)⟩
  have hcover : (d).cycleImage S ∩ R.toWeakRailedAnnulus.trimClosed b hfit ⊆
      ⋃ i, (d).pathInterior (P.river i) := by
    intro x hx
    obtain ⟨J,hJ⟩ := mem_iUnion.mp (annular_cycle_work_covered_by_active_pieces R hw S hm ⟨hx.1,hsub hx.2⟩)
    rcases J.transverse_or_cap R hw S with hT | hc
    · rw [hPimg]
      exact mem_iUnion.mpr ⟨⟨J,hT⟩,hJ⟩
    · exact (Set.disjoint_left.mp (hcap J hc) hJ hx.2).elim
  obtain ⟨cut,hcut,hret⟩ := P.assemble hfit T hS hTout hcover
  exact ⟨cut, by rw [hcut,hP]; exact hcount, hret⟩

#print axioms annular_cycle_work_covered_by_active_pieces
#print axioms AnnularActivePiece.geometry
#print axioms annular_original_rivers_of_work_contacts
#print axioms annular_bounded_river_cut_of_physical_estimates
end
end Q23.Repair
