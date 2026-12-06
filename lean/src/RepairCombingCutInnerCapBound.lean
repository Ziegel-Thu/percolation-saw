import RepairCombingCutInnerInvertRails

open Set
namespace Q23.Repair
set_option maxHeartbeats 1000000

theorem RailedAnnulus.center_mem_circle_open {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) {c : Plane} (hc : c ∈ A.inner.openDisk)
    (i : Fin a) : c ∈ (R.circle i).disk.openDisk := by
  let z : Fin a := ⟨a-1,by have := i.isLt; omega⟩
  have hz := R.inner_boundary z (by dsimp [z]; have := i.isLt; omega)
  have hzo : (R.circle z).disk.openDisk = A.inner.openDisk := by
    rw [← (R.circle z).disk.interior_closedDisk_eq_openDisk, ← A.inner.interior_closedDisk_eq_openDisk,hz]
  by_cases hi : i = z
  · rwa [hi,hzo]
  · apply R.nested i z _ (combing_openDisk_subset_closedDisk _ (hzo.symm ▸ hc))
    have h' := i.isLt
    have he : i.val ≠ z.val := fun he => hi (Fin.ext he)
    dsimp [z] at *
    omega

section Transport
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s) (c : Plane) (hc : c ∈ A.inner.openDisk)
variable (U : CombingInvertedDisk c A.outer) (V : CombingInvertedDisk c A.inner)
variable (K : ∀ i, CombingInvertedDisk c (R.circle i).disk)
local notation "F" => R.invertAt c hc U V K
local notation "D" => A.invertAt c hc U V

private theorem rev_trimOuter (b : ℕ) (h : 2*b+2 ≤ a) :
    ((F).toWeakRailedAnnulus.trimOuterIndex b h).rev = R.toWeakRailedAnnulus.trimInnerIndex b h := by
  apply Fin.ext
  change a - (b+1) = a - 1 - b
  omega

private theorem rev_trimInner (b : ℕ) (h : 2*b+2 ≤ a) :
    ((F).toWeakRailedAnnulus.trimInnerIndex b h).rev = R.toWeakRailedAnnulus.trimOuterIndex b h := by
  apply Fin.ext
  change a - (a-1-b+1) = b
  omega

theorem RailedAnnulus.invertAt_trimClosed (b : ℕ) (h : 2*b+2 ≤ a) :
    (F).toWeakRailedAnnulus.trimClosed b h =
      combingInvert c '' R.toWeakRailedAnnulus.trimClosed b h := by
  let O := R.toWeakRailedAnnulus.trimOuterIndex b h
  let I := R.toWeakRailedAnnulus.trimInnerIndex b h
  change closedAnnulus (K ((F).toWeakRailedAnnulus.trimOuterIndex b h).rev).disk
      (K ((F).toWeakRailedAnnulus.trimInnerIndex b h).rev).disk = _
  rw [rev_trimOuter,rev_trimInner]
  exact (K O).closedAnnulus_image (K I) (R.center_mem_circle_open hc I)

theorem RailedAnnulus.invertAt_trimOpen (b : ℕ) (h : 2*b+2 ≤ a) :
    (F).toWeakRailedAnnulus.trimOpen b h =
      combingInvert c '' R.toWeakRailedAnnulus.trimOpen b h := by
  let O := R.toWeakRailedAnnulus.trimOuterIndex b h
  let I := R.toWeakRailedAnnulus.trimInnerIndex b h
  change openAnnulus (K ((F).toWeakRailedAnnulus.trimOuterIndex b h).rev).disk
      (K ((F).toWeakRailedAnnulus.trimInnerIndex b h).rev).disk = _
  rw [rev_trimOuter,rev_trimInner]
  exact (K O).openAnnulus_image (K I)
    (combing_openDisk_subset_closedDisk _ (R.center_mem_circle_open hc I))

theorem RailedAnnulus.invertAt_workZeroEdges :
    annularWorkZeroEdges F = annularWorkZeroEdges R := by
  have hRev (i : Fin a) (h : 0 < i.val ∧ i.val+1 < a) :
      0 < i.rev.val ∧ i.rev.val+1 < a := by
    simp only [Fin.val_rev]
    omega
  ext e
  constructor
  · intro h
    obtain ⟨i,h⟩ := mem_iUnion.mp h
    obtain ⟨hi,he⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i.rev,mem_iUnion.mpr ⟨hRev i hi,he⟩⟩
  · intro h
    obtain ⟨i,h⟩ := mem_iUnion.mp h
    obtain ⟨hi,he⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨i.rev,mem_iUnion.mpr ⟨hRev i hi,?_⟩⟩
    change e ∈ (R.circle i.rev.rev).cycle.edgeSet
    rwa [Fin.rev_rev]

theorem RailedAnnulus.invertAt_workMarkers (hw : 4 ≤ a) (S : GraphCycle G) :
    annularWorkMarkers F hw S = annularWorkMarkers R hw S := by
  ext i
  change (S.vertex i ∈ (R.circle ((F).toWeakRailedAnnulus.trimOuterIndex 1 hw).rev).cycle.vertexSet ∨
    S.vertex i ∈ (R.circle ((F).toWeakRailedAnnulus.trimInnerIndex 1 hw).rev).cycle.vertexSet) ↔ _
  rw [rev_trimOuter,rev_trimInner]
  exact or_comm

private theorem castContact_path (S : GraphCycle G) {X Y : Set (Fin S.length)}
    (h : X = Y) (p : AnnularContactInterval X) :
    (cast (congrArg AnnularContactInterval h) p).path S = p.path S := by
  subst Y
  rfl

/-- An original inner cap becomes a genuine outer cap after graph-preserving
inversion. In particular the exact original contact subpath is unchanged. -/
theorem AnnularActivePiece.exists_inverted_outer_side (hw : 4 ≤ a) (S : GraphCycle G)
    (P : AnnularActivePiece R hw S)
    (hs : (P.val.path S).start ∈ (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).cycle.vertexSet)
    (hf : (P.val.path S).finish ∈ (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).cycle.vertexSet) :
    ∃ B : AnnularOuterSide F hw S, B.piece.val.path S = P.val.path S := by
  let e := (R.invertAt_workMarkers c hc U V K hw S).symm
  let p : AnnularContactInterval (annularWorkMarkers F hw S) := cast (congrArg AnnularContactInterval e) P.val
  have hp : p.path S = P.val.path S := castContact_path S e P.val
  have hq : (((D).drawing.pathInterior (p.path S)) ∩ (F).toWeakRailedAnnulus.trimOpen 1 hw).Nonempty := by
    rw [hp,R.invertAt_trimOpen c hc U V K 1 hw]
    change ((A.drawing.invertAt c (A.arc_ne_inner_point hc)).pathInterior _ ∩ _).Nonempty
    rw [A.drawing.invertAt_pathInterior, ← image_inter (combingInvert_involutive c).injective]
    exact P.property.image (combingInvert c)
  let q : AnnularActivePiece F hw S := ⟨p,hq⟩
  have hs' : (q.val.path S).start ∈ ((F).circle ((F).toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet := by
    change (p.path S).start ∈ (R.circle ((F).toWeakRailedAnnulus.trimOuterIndex 1 hw).rev).cycle.vertexSet
    rwa [hp,rev_trimOuter]
  have hf' : (q.val.path S).finish ∈ ((F).circle ((F).toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet := by
    change (p.path S).finish ∈ (R.circle ((F).toWeakRailedAnnulus.trimOuterIndex 1 hw).rev).cycle.vertexSet
    rwa [hp,rev_trimOuter]
  exact ⟨AnnularOuterSide.of_outer_piece q hs' hf',hp⟩
end Transport

/-- Quantitative inner-cap counterpart on the exact same original graph,
terminal cycle and section bags. No quotient or bag-capacity hypothesis is
hidden in this symmetry: only Euclidean points are inverted. -/
theorem AnnularActivePiece.no_deep_inner_cap_of_bags
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    {N : Type*} [PartialOrder N] {k : ℕ} (D : AnnularSectionBags G k N)
    (T : Set G.Vertex) (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (hfit : 2*(2*k+2)+2 ≤ a) (P : AnnularActivePiece R hw S)
    (hs : (P.val.path S).start ∈ (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).cycle.vertexSet)
    (hf : (P.val.path S).finish ∈ (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).cycle.vertexSet) :
    Disjoint (A.drawing.pathInterior (P.val.path S))
      (R.toWeakRailedAnnulus.trimClosed (2*k+2) hfit) := by
  classical
  obtain ⟨c,hc⟩ := A.inner.openDisk_isConnected.nonempty
  have hco : c ∈ A.outer.openDisk := A.inner_inside (combing_openDisk_subset_closedDisk _ hc)
  let U := Classical.choice (combing_inverted_disk_exists c A.outer hco)
  let V := Classical.choice (combing_inverted_disk_exists c A.inner hc)
  let K (i : Fin a) := Classical.choice (combing_inverted_disk_exists c (R.circle i).disk (R.center_mem_circle_open hc i))
  let B := A.invertAt c hc U V
  let F := R.invertAt c hc U V K
  have hRegs : B.closedRegion = combingInvert c '' A.closedRegion := U.closedAnnulus_image V hc
  have hTout' (v : G.Vertex) (hv : v ∈ T) : B.drawing.vertexPoint v ∉ B.closedRegion := by
    rw [hRegs]
    change combingInvert c (A.drawing.vertexPoint v) ∉ _
    rw [(combingInvert_involutive c).injective.mem_set_image]
    exact hTout v hv
  have hmin' : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges F) S ≤ annularPaidEdgeCount (annularWorkZeroEdges F) C := by
    rw [R.invertAt_workZeroEdges c hc U V K]
    exact hmin
  obtain ⟨Q,hQ⟩ := AnnularActivePiece.exists_inverted_outer_side R c hc U V K hw S P hs hf
  have hNo := AnnularOuterSide.no_deep_outer_cap_of_bags D T hT hST hTout' hmin' hfit Q
  rw [hQ,R.invertAt_trimClosed c hc U V K] at hNo
  change Disjoint ((A.drawing.invertAt c (A.arc_ne_inner_point hc)).pathInterior _)
    (combingInvert c '' R.toWeakRailedAnnulus.trimClosed (2*k+2) hfit) at hNo
  rw [A.drawing.invertAt_pathInterior] at hNo
  exact disjoint_left.mpr fun x hx hy =>
    disjoint_left.mp hNo (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

end Q23.Repair
#print axioms Q23.Repair.AnnularActivePiece.exists_inverted_outer_side
#print axioms Q23.Repair.AnnularActivePiece.no_deep_inner_cap_of_bags
