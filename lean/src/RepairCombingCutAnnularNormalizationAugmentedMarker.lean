import RepairCombingCutAnnularNormalizationAugmentedUnique
import RepairCombingCutAnnularNormalizationAugmentedSection

open Set
namespace Q23.Repair
namespace AnnularContactFiber
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

private theorem free_cycle_whole_row (L : GraphCycle G)
    (hL : L.edgeSet ⊆ annularWorkZeroEdges R) :
    ∃ j : Fin a, (0 < j.val ∧ j.val+1 < a) ∧ L.edgeSet = (R.circle j).cycle.edgeSet := by
  let t : Fin L.length := ⟨0,by have := L.length_ge_two; omega⟩
  obtain ⟨j,hj'⟩ := mem_iUnion.mp (hL ⟨t,rfl⟩)
  obtain ⟨hj,hej⟩ := mem_iUnion.mp hj'
  have base : L.vertex t ∈ (R.circle j).cycle.vertexSet := by
    have he := row_edge_ends (R.circle j).cycle _ hej
    rcases L.incidence t with h|h
    · exact h.1 ▸ he.1
    · exact h.2 ▸ he.2
  have hstep (i : Fin L.length) (hi : L.vertex i ∈ (R.circle j).cycle.vertexSet) :
      L.edge i ∈ (R.circle j).cycle.edgeSet ∧
        L.vertex (Normalization.liftNext L i) ∈ (R.circle j).cycle.vertexSet := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hL ⟨i,rfl⟩)
    obtain ⟨_,hk⟩ := mem_iUnion.mp hk
    have hh := row_edge_ends (R.circle k).cycle _ hk
    have he : L.vertex i ∈ (R.circle k).cycle.vertexSet ∧
        L.vertex (Normalization.liftNext L i) ∈ (R.circle k).cycle.vertexSet := by
      rcases L.incidence i with h|h
      · exact ⟨h.1 ▸ hh.1,h.2 ▸ hh.2⟩
      · exact ⟨h.2 ▸ hh.2,h.1 ▸ hh.1⟩
    have hkj : k = j := by
      by_contra hn
      exact disjoint_left.mp (R.circle_vertices_disjoint k j hn) he.1 hi
    exact hkj ▸ ⟨hk,he.2⟩
  have hV (z : ℕ) (i : Fin L.length) (hi : i.val = z) :
      L.vertex i ∈ (R.circle j).cycle.vertexSet := by
    induction z generalizing i with
    | zero =>
      have he : i = t := Fin.ext hi
      exact he.symm ▸ base
    | succ z ih =>
      let p : Fin L.length := ⟨z,by have := i.isLt; omega⟩
      have hpi : Normalization.liftNext L p = i := by
        apply Fin.ext
        change (z+1)% L.length = i.val
        rw [← hi,Nat.mod_eq_of_lt i.isLt]
      exact hpi ▸ (hstep p (ih p rfl)).2
  refine ⟨j,hj,graphCycle_edgeSet_eq_of_edgeSet_subset _ _ ?_⟩
  intro e he
  obtain ⟨i,rfl⟩ := he
  exact (hstep i (hV i.val i rfl)).1

theorem cycle_vertex_eq_of_edge_eq {P Q : GraphCycle G} (h : P.edgeSet = Q.edgeSet) :
    P.vertexSet = Q.vertexSet := by
  have one (P Q : GraphCycle G) (h : P.edgeSet ⊆ Q.edgeSet) : P.vertexSet ⊆ Q.vertexSet := by
    rintro _ ⟨i,rfl⟩
    have he := row_edge_ends Q _ (h ⟨i,rfl⟩)
    rcases P.incidence i with h|h
    · exact h.1 ▸ he.1
    · exact h.2 ▸ he.2
  exact subset_antisymm (one P Q h.le) (one Q P h.ge)

private theorem aug_lift_boundary_exact
    (Q : GraphCycle B.augGraph) (hQ : Q.edgeSet ⊆ X.augDrawing.localEdges)
    (L : GraphCycle G) (h₁ : Q.edgeSet ⊆ L.edgeSet)
    (h₂ : L.edgeSet ⊆ Q.edgeSet ∪ (S.edgeSet ∩ annularWorkZeroEdges R))
    (hV : B.augVertex '' L.vertexSet = Q.vertexSet) :
    X.augDrawing.cycleImage Q = X.map '' A.drawing.cycleImage L := by
  apply subset_antisymm
  · intro p hp
    rcases hp with ⟨v,hv,rfl⟩|hp
    · rw [← hV] at hv
      obtain ⟨u,hu,rfl⟩ := hv
      exact ⟨_,Or.inl ⟨u,hu,rfl⟩,(X.augPoint_old u).symm⟩
    · obtain ⟨e,hh⟩ := mem_iUnion.mp hp
      obtain ⟨he,hh⟩ := mem_iUnion.mp hh
      rw [X.augDrawing_edgeImage e (hQ he)] at hh
      obtain ⟨z,hz,rfl⟩ := hh
      exact ⟨z,Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨h₁ he,hz⟩⟩),rfl⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := hp
    have hv (v : G.Vertex) (h : v ∈ L.vertexSet) :
        X.map (A.drawing.vertexPoint v) ∈ X.augDrawing.cycleImage Q := by
      have h' : B.augVertex v ∈ Q.vertexSet := hV ▸ mem_image_of_mem _ h
      exact Or.inl ⟨_,h',X.augPoint_old v⟩
    rcases hz with ⟨v,hv',rfl⟩|hz
    · exact hv v hv'
    · obtain ⟨e,hh⟩ := mem_iUnion.mp hz
      obtain ⟨he,hh⟩ := mem_iUnion.mp hh
      rcases h₂ he with hQ'|hz
      · refine Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hQ',?_⟩⟩)
        rw [X.augDrawing_edgeImage e (hQ hQ')]
        exact mem_image_of_mem _ hh
      · obtain ⟨i,hi,hs,_⟩ := X.contracted_edge_const e hz
        rw [hi _ hh,← hs]
        exact hv _ (row_edge_ends L e he).1

/-- A normalized local Jordan cycle avoiding the hole marker must use a
paid source edge. Consequently its boundary contains a genuine surviving
source vertex, even when the normalized source does not span. -/
theorem augmented_contractible_cycle_meets_source (O : PendantGraphInput.SpliceOrder B)
    (C : EmbeddedJordanCycle X.augLocalRetainedDrawing)
    {p : Plane} (hp : p ∈ A.inner.openDisk) (hpC : p ∉ C.disk.closedDisk) :
    (C.cycle.vertexSet ∩ (B.augSource O).vertexSet).Nonempty := by
  let Q := C.cycle.fromAnnularSection
  have hQ : Q.edgeSet ⊆ X.augLocalRetained := C.cycle.fromAnnularSection_edgeSet
  have hDraw : Q.edgeSet ⊆ X.augDrawing.localEdges := fun _ h => (hQ h).2
  by_contra hnone
  have hfree : (show Set G.Edge from Q.edgeSet) ⊆ annularWorkZeroEdges R := by
    intro e he
    rcases (hQ he).1 with hpaid|hfree
    · have ht : e ∈ (B.augSource O).edgeSet := (B.augSource_edges O).symm ▸ hpaid
      exact (hnone ⟨B.augGraph.src e,(row_edge_ends Q e he).1,
        (row_edge_ends (B.augSource O) e ht).1⟩).elim
    · exact hfree.1
  have hd : Disjoint (show Set G.Edge from Q.edgeSet) (S.edgeSet ∩ annularWorkZeroEdges R) :=
    disjoint_left.mpr fun e he h => (hDraw he).2 h
  obtain ⟨L,h₁,h₂,_,hV⟩ := B.aug_simple_cycle_lift_exact Q hd
  have hLf : L.edgeSet ⊆ annularWorkZeroEdges R := fun e he => (h₂ he).elim (fun h => hfree h) And.right
  obtain ⟨j,_,hE⟩ := free_cycle_whole_row L hLf
  have hOldImg : A.drawing.cycleImage L = (R.circle j).disk.boundary := by
    rw [← (R.circle j).image_eq_boundary]
    unfold LocalDrawing.cycleImage
    rw [cycle_vertex_eq_of_edge_eq hE,hE]
  have hBoundary : C.disk.boundary = X.map '' (R.circle j).disk.boundary := by
    rw [← C.image_eq_boundary]
    change (X.augDrawing.realizedAnnularSection _ _).cycleImage C.cycle = _
    rw [X.augDrawing.annularSection_cycleImage]
    exact (X.aug_lift_boundary_exact Q hDraw L h₁ h₂ hV).trans (congrArg (X.map '' ·) hOldImg)
  have hReg := X.row_image_regions j C.disk hBoundary
  have hOld : p ∈ (R.circle j).disk.closedDisk := by
    let l : Fin a := ⟨a-1,by have := R.circles_at_least_two; omega⟩
    have hEq := R.inner_boundary l (by dsimp [l]; have := R.circles_at_least_two; omega)
    have hCl : p ∈ (R.circle l).disk.closedDisk := hEq.symm ▸ combing_openDisk_subset_closedDisk _ hp
    by_cases h : j = l
    · exact h.symm ▸ hCl
    · have hl : j.val < l.val := by
        have h' := j.isLt
        have hn : j.val ≠ l.val := fun h' => h (Fin.ext h')
        dsimp [l] at *
        omega
      exact combing_openDisk_subset_closedDisk _ (R.nested j l hl hCl)
  have hFix := X.fixed p (fun h => h.2 (combing_openDisk_subset_closedDisk _ hp))
  exact hpC (hReg.2 ▸ ⟨p,hOld,hFix⟩)

end
end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.augmented_contractible_cycle_meets_source
