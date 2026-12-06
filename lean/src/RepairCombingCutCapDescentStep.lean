import RepairCombingCutCapStep

open Set
namespace Q23.Repair

/-- One complete outer-cap descent on the actual original cheapest terminal
cycle. The new cap visits the preceding row, lies inside the old ordinary
side, and is a different marked piece. -/
theorem AnnularActivePiece.descent_of_cheapest_original_cycle
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a) (T : Set G.Vertex) (S : GraphCycle G)
    (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (p : AnnularActivePiece R hw S)
    (hStarts : (p.val.path S).start ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hFinishes : (p.val.path S).finish ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (b : ℕ) (hb : 2*b+2 ≤ a) (j : Fin a) (hj : 1 < j.val) (hjb : j.val < b)
    (hit : (A.drawing.pathInterior (p.val.path S) ∩ R.toWeakRailedAnnulus.trimClosed b hb).Nonempty) :
    ∃ B : EmbeddedJordanCycle A.drawing, ∃ q : AnnularActivePiece R hw S,
      q ≠ p ∧
      (q.val.path S).start ∈ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet ∧
      (q.val.path S).finish ∈ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet ∧
      ((q.val.path S).vertexSet ∩ (R.circle j).cycle.vertexSet).Nonempty ∧
      A.drawing.pathInterior (q.val.path S) ⊆ B.disk.openDisk ∧
      A.drawing.pathImage (p.val.path S) ⊆ B.disk.boundary ∧
      B.disk.boundary ⊆ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).disk.boundary ∪
        A.drawing.pathImage (p.val.path S) ∧
      Disjoint B.disk.closedDisk (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).disk.closedDisk := by
  let d := A.drawing
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let I := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  obtain ⟨B,hBp,hBo,hBE,hBd⟩ := p.exists_ordinary_outer_cap R hw S hStarts hFinishes
  have hjI : j.val < I.val := by
    dsimp [I,WeakRailedAnnulus.trimInnerIndex]
    omega
  let z := (R.circle I).disk.map ⟨(0,0),by norm_num [unitClosedDisk]⟩
  have hz : z ∈ (R.circle I).disk.closedDisk := ⟨_,rfl⟩
  have hzj := combing_openDisk_subset_closedDisk _ (R.nested j I hjI hz)
  have hzB := fun h => Set.disjoint_left.mp hBd h hz
  have hBclosed : d.pathImage (p.val.path S) ⊆ B.disk.closedDisk := fun _ h =>
    (B.disk.boundary_eq_closed_sdiff_open ▸ hBp h).1
  obtain ⟨hin,hout⟩ := p.preceding_row_straddles_ordinary_cap R hw S hStarts B.disk hBclosed b hb j hj hjb hit z hzj hzB
  obtain ⟨Q,hpos,hE,hV,hs,hf,hQ⟩ := (R.circle j).exists_row_arc_inside_of_straddles B hin hout
  have back (v : G.Vertex) (hv : v ∈ Q.vertexSet) (hb : v ∈ B.cycle.vertexSet) :
      v ∈ (p.val.path S).vertexSet := by
    have h := hBo ((B.mem_boundary_iff_vertex v).mpr hb)
    apply (d.vertex_mem_pathImage_iff _ _).mp
    refine h.resolve_left ?_
    intro ho
    rw [(R.circle O).disk.boundary_eq_closed_sdiff_open] at ho
    have hrow := ((R.circle j).mem_boundary_iff_vertex v).mpr (hV hv)
    rw [(R.circle j).disk.boundary_eq_closed_sdiff_open] at hrow
    exact ho.2 (R.nested O j hj hrow.1)
  have hwj : 0 < j.val ∧ j.val+1 < a := by omega
  obtain ⟨v,hv,hsS⟩ := p.shortcut_has_internal_source_vertex_of_minimum R hw T S hT hST
    hTout hmin B.disk hStarts hFinishes hBp j hwj hout Q hpos hE hV hQ
    (back _ ⟨0,rfl⟩ hs) (back _ ⟨Fin.last _,rfl⟩ hf)
  have hvj := hV hv.1
  have hvB : d.vertexPoint v ∈ B.disk.openDisk := by
    apply hQ
    refine ⟨Or.inl ⟨v,hv.1,rfl⟩,?_⟩
    rintro (h | h)
    · exact hv.2 (Or.inl (d.vertex_injective h))
    · exact hv.2 (Or.inr (d.vertex_injective (mem_singleton_iff.mp h)))
  have hvW : d.vertexPoint v ∈ R.toWeakRailedAnnulus.trimOpen 1 hw := by
    have h := ((R.circle j).mem_boundary_iff_vertex _).mpr hvj
    rw [(R.circle j).disk.boundary_eq_closed_sdiff_open] at h
    exact ⟨R.nested O j hj h.1,fun h' => h.2 (R.nested j I hjI h')⟩
  obtain ⟨t,ht⟩ := hT
  have hm := annular_two_work_markers_of_cycle_visit R hw S t (hST ht) (hTout t ht)
    ⟨d.vertexPoint v,Or.inl ⟨v,hsS,rfl⟩,hvW⟩
  obtain ⟨q,hqp,hqv,hqS,hqF,hqB⟩ := p.exists_outer_cap_from_source_point_in_side R hw S B
    hBp hBo hBE hBd hm hsS hvW hvB
  exact ⟨B,q,hqp,hqS,hqF,⟨v,(d.vertex_mem_pathImage_iff _ _).mp hqv.1,hvj⟩,hqB,hBp,hBo,hBd⟩

#print axioms AnnularActivePiece.descent_of_cheapest_original_cycle
end Q23.Repair
