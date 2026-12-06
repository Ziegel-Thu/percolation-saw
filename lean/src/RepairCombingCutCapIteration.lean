import RepairCombingCutCapNesting

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}

structure AnnularOuterSide (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G) where
  piece : AnnularActivePiece R hw S
  start_outer : (piece.val.path S).start ∈
    (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet
  finish_outer : (piece.val.path S).finish ∈
    (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet
  disk : JordanDisk
  piece_boundary : A.drawing.pathImage (piece.val.path S) ⊆ disk.boundary
  contour : disk.boundary ⊆ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).disk.boundary ∪
    A.drawing.pathImage (piece.val.path S)
  excludes_inner : Disjoint disk.closedDisk (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).disk.closedDisk

namespace AnnularOuterSide
variable {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}

noncomputable def of_outer_piece (p : AnnularActivePiece R hw S)
    (hs : (p.val.path S).start ∈ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hf : (p.val.path S).finish ∈ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet) :
    AnnularOuterSide R hw S :=
  let B := p.exists_ordinary_outer_cap R hw S hs hf
  ⟨p,hs,hf,(Classical.choose B).disk,(Classical.choose_spec B).1,
    (Classical.choose_spec B).2.1,(Classical.choose_spec B).2.2.2⟩

private theorem geomSides (P : AnnularOuterSide R hw S) :
    Nonempty (ClosedDiskCrosscutSides (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).disk
      (A.drawing.pathImage (P.piece.val.path S))) := by
  let O := R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
  have hg := P.piece.geometry R hw S
  exact A.drawing.exists_drawn_closedCrosscutSides O.disk _ (P.piece.val.path_spec S).2.1 hg.1
    ((O.mem_boundary_iff_vertex _).mpr P.start_outer) ((O.mem_boundary_iff_vertex _).mpr P.finish_outer)
    (fun _ hx => (hg.2 hx).1)

/-- An ordinary cap whose crosscut is inside an older ordinary cap is itself
nested inside the older cap. The shared marker is chosen in the actual
closed inner work disk. -/
theorem nested (P Q : AnnularOuterSide R hw S)
    (hQ : A.drawing.pathImage (Q.piece.val.path S) ⊆ P.disk.closedDisk) :
    Q.disk.closedDisk ⊆ P.disk.closedDisk := by
  obtain ⟨SP⟩ := P.geomSides
  obtain ⟨SQ⟩ := Q.geomSides
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let I := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  have hOI : O.val < I.val := by
    dsimp [O,I,WeakRailedAnnulus.trimOuterIndex,WeakRailedAnnulus.trimInnerIndex]
    omega
  let z := (R.circle I).disk.map ⟨(0,0),by norm_num [unitClosedDisk]⟩
  have hz : z ∈ (R.circle I).disk.closedDisk := ⟨_,rfl⟩
  exact ordinary_cap_closedDisk_nested_of_inner_crosscut SP SQ P.disk Q.disk
    P.piece_boundary P.contour Q.piece_boundary Q.contour hQ (R.nested O I hOI hz)
    (fun h => Set.disjoint_left.mp P.excludes_inner h hz)
    (fun h => Set.disjoint_left.mp Q.excludes_inner h hz)

private theorem path_closed_of_interior {G : FiniteMultigraph} (d : LocalDrawing G)
    (Q : GraphPath G) (hq : 0 < Q.length) (hl : Q.edgeSet ⊆ d.localEdges)
    {K : Set Plane} (hK : IsClosed K) (h : d.pathInterior Q ⊆ K) : d.pathImage Q ⊆ K := by
  obtain ⟨f,hfi,hr⟩ := d.drawn_path_arc Q hq hl
  have H : Ioo (0 : UnitInterval) 1 ⊆ f ⁻¹' K := by
    intro t ht
    apply h
    refine ⟨hr ▸ ⟨t,rfl⟩,?_⟩
    rintro (h | h)
    · exact ht.1.ne (hfi (h.trans f.source.symm)).symm
    · exact ht.2.ne (hfi ((mem_singleton_iff.mp h).trans f.target.symm))
  have hc := (hK.preimage f.continuous).closure_subset_iff.mpr H
  have hd : closure (Ioo (0 : UnitInterval) 1) = univ := by
    ext t
    rw [closure_subtype]
    have hh : Subtype.val '' Ioo (0 : UnitInterval) 1 = Ioo (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu
      · intro hx
        exact ⟨⟨x,Ioo_subset_Icc_self hx⟩,hx,rfl⟩
    rw [hh,closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact iff_of_true t.property trivial
  rw [hd] at hc
  rw [← hr]
  rintro _ ⟨t,rfl⟩
  exact hc trivial

/-- One decrease of the work-row index, with ordinary disk nesting in the
original drawing, not merely distinctness of consecutive pieces. -/
theorem descend_nested (P : AnnularOuterSide R hw S)
    (T : Set G.Vertex) (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (b : ℕ) (hb : 2*b+2 ≤ a) (j : Fin a) (hj : 1 < j.val) (hjb : j.val < b)
    (hfit : 2*j.val+2 ≤ a)
    (hit : (A.drawing.pathInterior (P.piece.val.path S) ∩ R.toWeakRailedAnnulus.trimClosed b hb).Nonempty) :
    ∃ Q : AnnularOuterSide R hw S, Q.piece ≠ P.piece ∧
      Q.disk.closedDisk ⊆ P.disk.closedDisk ∧
      A.drawing.pathInterior (Q.piece.val.path S) ⊆ P.disk.openDisk ∧
      (A.drawing.pathInterior (Q.piece.val.path S) ∩
         R.toWeakRailedAnnulus.trimClosed j.val hfit).Nonempty := by
  obtain ⟨B,q,hqp,hs,hf,hjv,hqB,hBp,hBo,hBd⟩ :=
    P.piece.descent_of_cheapest_original_cycle R hw T S hT hST hTout hmin
      P.start_outer P.finish_outer b hb j hj hjb hit
  let P' : AnnularOuterSide R hw S := ⟨P.piece,P.start_outer,P.finish_outer,B.disk,hBp,hBo,hBd⟩
  let Q : AnnularOuterSide R hw S := of_outer_piece q hs hf
  have hPP' : P'.disk.closedDisk ⊆ P.disk.closedDisk :=
    P.nested P' (fun _ hx => (P.disk.boundary_eq_closed_sdiff_open ▸ P.piece_boundary hx).1)
  have hop : P'.disk.openDisk ⊆ P.disk.openDisk :=
    JordanDisk.openDisk_subset_of_closedDisk_subset hPP'
  have hQp : A.drawing.pathInterior (Q.piece.val.path S) ⊆ P.disk.openDisk := hqB.trans hop
  have hQpcl : A.drawing.pathImage (Q.piece.val.path S) ⊆ P.disk.closedDisk :=
    path_closed_of_interior _ _ (q.val.path_spec S).2.1 (q.geometry R hw S).1 P.disk.closedDisk_isClosed
      (hQp.trans (combing_openDisk_subset_closedDisk _))
  refine ⟨Q,hqp,P.nested Q hQpcl,hQp,?_⟩
  obtain ⟨v,hv,hvj⟩ := hjv
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  have hOj : O ≠ j := fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)
  have hvI : A.drawing.vertexPoint v ∈ A.drawing.pathInterior (q.val.path S) := by
    refine ⟨Or.inl ⟨v,hv,rfl⟩,?_⟩
    rintro (h | h)
    · exact Set.disjoint_left.mp (R.circle_vertices_disjoint O j hOj) hs
        ((A.drawing.vertex_injective h).symm ▸ hvj)
    · exact Set.disjoint_left.mp (R.circle_vertices_disjoint O j hOj) hf
        ((A.drawing.vertex_injective (mem_singleton_iff.mp h)).symm ▸ hvj)
  have houter : R.toWeakRailedAnnulus.trimOuterIndex j.val hfit = j := Fin.ext rfl
  let i := R.toWeakRailedAnnulus.trimInnerIndex j.val hfit
  have hji : j.val < i.val := by dsimp [i,WeakRailedAnnulus.trimInnerIndex]; omega
  have hx := ((R.circle j).mem_boundary_iff_vertex _).mpr hvj
  rw [(R.circle j).disk.boundary_eq_closed_sdiff_open] at hx
  refine ⟨A.drawing.vertexPoint v,hvI,?_⟩
  change A.drawing.vertexPoint v ∈ closedAnnulus
    (R.circle (R.toWeakRailedAnnulus.trimOuterIndex j.val hfit)).disk (R.circle i).disk
  rw [houter]
  exact ⟨hx.1,fun h => hx.2 (R.nested j i hji (combing_openDisk_subset_closedDisk _ h))⟩

/-- The outer mountain descent iterates through all rows, yielding m+1
distinct genuine caps at layers 2 through m+2 (zero-based indexing).
Order and strict nesting are checked in the original graph drawing. -/
theorem descent_family
    (T : Set G.Vertex) (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (m : ℕ) (hfit : 2*(m+2)+2 ≤ a) (P : AnnularOuterSide R hw S)
    (hdeep : (A.drawing.pathInterior (P.piece.val.path S) ∩
       R.toWeakRailedAnnulus.trimClosed (m+2) hfit).Nonempty) :
    ∃ F : Fin (m+1) → AnnularOuterSide R hw S,
      F (Fin.last m) = P ∧
      (∀ i : Fin (m+1), (A.drawing.pathInterior ((F i).piece.val.path S) ∩
        R.toWeakRailedAnnulus.trimClosed (i.val+2) (by have := i.isLt; omega)).Nonempty) ∧
      (∀ i j : Fin (m+1), i.val < j.val →
        A.drawing.pathInterior ((F i).piece.val.path S) ⊆ (F j).disk.openDisk) ∧
      Function.Injective (fun i => (F i).piece) := by
  have aux : ∃ F : Fin (m+1) → AnnularOuterSide R hw S,
      F (Fin.last m) = P ∧
      (∀ i : Fin (m+1), (A.drawing.pathInterior ((F i).piece.val.path S) ∩
        R.toWeakRailedAnnulus.trimClosed (i.val+2) (by have := i.isLt; omega)).Nonempty) ∧
      (∀ i j : Fin (m+1), i.val < j.val →
        A.drawing.pathInterior ((F i).piece.val.path S) ⊆ (F j).disk.openDisk) := by
    induction m generalizing P with
    | zero =>
      refine ⟨fun _ => P,rfl,?_,?_⟩
      · intro i
        have hi : i = 0 := Fin.ext (by change i.val=0; have := i.isLt; omega)
        subst i
        exact hdeep
      · intro i j hij
        have := i.isLt
        have := j.isLt
        omega
    | succ m ih =>
      let j : Fin a := ⟨m+2,by omega⟩
      have hj : 2*j.val+2 ≤ a := by dsimp [j]; omega
      obtain ⟨Q,_,hQP,hQi,hQdeep⟩ :=
        P.descend_nested T hT hST hTout hmin (m+1+2) hfit j (by dsimp [j]; omega)
          (by dsimp [j]; omega) hj hdeep
      obtain ⟨F,hF,hFdeep,hFint⟩ := ih hj Q hQdeep
      let F' : Fin (m+1+1) → AnnularOuterSide R hw S := Fin.lastCases P F
      have hlast : F' (Fin.last (m+1)) = P := Fin.lastCases_last
      have hcast (i : Fin (m+1)) : F' i.castSucc = F i := Fin.lastCases_castSucc i
      have hQopen := JordanDisk.openDisk_subset_of_closedDisk_subset hQP
      refine ⟨F',hlast,?_,?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => rw [hlast]; exact hdeep
        | cast i => rw [hcast]; exact hFdeep i
      · intro i j hij
        induction j using Fin.lastCases with
        | last =>
          rw [hlast]
          induction i using Fin.lastCases with
          | last => exact (lt_irrefl _ hij).elim
          | cast i =>
            rw [hcast]
            by_cases hi : i = Fin.last m
            · rwa [hi,hF]
            · have hi' : i.val < (Fin.last m).val :=
                lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hi (Fin.ext h))
              have h := hFint i (Fin.last m) hi'
              rw [hF] at h
              exact h.trans hQopen
        | cast j =>
          rw [hcast]
          induction i using Fin.lastCases with
          | last =>
            have := j.isLt
            change m+1 < j.val at hij
            omega
          | cast i =>
            rw [hcast]
            exact hFint i j hij
  obtain ⟨F,hF,hD,hI⟩ := aux
  refine ⟨F,hF,hD,hI,?_⟩
  intro i j he
  have hne (i j : Fin (m+1)) (h : i.val < j.val)
      (he : (F i).piece = (F j).piece) : False := by
    obtain ⟨x,hx,_⟩ := hD i
    have hi := hI i j h hx
    have hxB : x ∈ (F j).disk.boundary := (F j).piece_boundary
      (show x ∈ A.drawing.pathImage ((F j).piece.val.path S) from he ▸ hx.1)
    rw [(F j).disk.boundary_eq_closed_sdiff_open] at hxB
    exact hxB.2 hi
  rcases lt_trichotomy i.val j.val with hh | hh | hh
  · exact (hne i j hh he).elim
  · exact Fin.ext hh
  · exact (hne j i hh he.symm).elim

end AnnularOuterSide

#print axioms AnnularOuterSide.descend_nested
#print axioms AnnularOuterSide.descent_family
end Q23.Repair
