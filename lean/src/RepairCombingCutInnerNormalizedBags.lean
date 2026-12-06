import RepairCombingCutInnerCapBound
import RepairCombingCutAnnularNormalizationCapBound

open Set
namespace Q23.Repair
set_option maxHeartbeats 1000000

private theorem cast_interval_path {G : FiniteMultigraph} (S : GraphCycle G) {B C : Set (Fin S.length)}
    (e : B = C) (p : AnnularContactInterval B) :
    (cast (congrArg AnnularContactInterval e) p).path S = p.path S := by
  subst C
  rfl

/-- The original active piece corresponding to an active piece in the
inverted/reversed annulus. The graph and underlying contact interval are
unchanged; only marker sets and geometric activity are transported. -/
noncomputable def AnnularActivePiece.ofInverted
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    {c : Plane} (hc : c ∈ A.inner.openDisk) (U : CombingInvertedDisk c A.outer)
    (V : CombingInvertedDisk c A.inner) (K : ∀ i, CombingInvertedDisk c (R.circle i).disk)
    (P : AnnularActivePiece (R.invertAt c hc U V K) hw S) : AnnularActivePiece R hw S := by
  let e := R.invertAt_workMarkers c hc U V K hw S
  let p : AnnularContactInterval (annularWorkMarkers R hw S) :=
    cast (congrArg AnnularContactInterval e) P.val
  have hp : p.path S = P.val.path S := cast_interval_path S e P.val
  refine ⟨p,?_⟩
  obtain ⟨x,hx,hy⟩ := P.property
  have hx' : x ∈ combingInvert c '' A.drawing.pathInterior (P.val.path S) :=
    (A.drawing.invertAt_pathInterior c (A.arc_ne_inner_point hc) (P.val.path S)) ▸ hx
  have hy' : x ∈ combingInvert c '' R.toWeakRailedAnnulus.trimOpen 1 hw :=
    (R.invertAt_trimOpen c hc U V K 1 hw) ▸ hy
  have hz : x ∈ combingInvert c '' (A.drawing.pathInterior (P.val.path S) ∩
      R.toWeakRailedAnnulus.trimOpen 1 hw) :=
    (image_inter (combingInvert_involutive c).injective).symm ▸ (show x ∈
      (combingInvert c '' A.drawing.pathInterior (P.val.path S)) ∩
      (combingInvert c '' R.toWeakRailedAnnulus.trimOpen 1 hw) from ⟨hx',hy'⟩)
  obtain ⟨z,hz,_⟩ := hz
  exact ⟨z,hp.symm ▸ hz⟩

theorem AnnularActivePiece.ofInverted_path
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    {c : Plane} (hc : c ∈ A.inner.openDisk) (U : CombingInvertedDisk c A.outer)
    (V : CombingInvertedDisk c A.inner) (K : ∀ i, CombingInvertedDisk c (R.circle i).disk)
    (P : AnnularActivePiece (R.invertAt c hc U V K) hw S) :
    (P.ofInverted hc U V K).val.path S = P.val.path S :=
  cast_interval_path S (R.invertAt_workMarkers c hc U V K hw S) P.val

theorem AnnularActivePiece.ofInverted_injective
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    {c : Plane} (hc : c ∈ A.inner.openDisk) (U : CombingInvertedDisk c A.outer)
    (V : CombingInvertedDisk c A.inner) (K : ∀ i, CombingInvertedDisk c (R.circle i).disk) :
    Function.Injective (AnnularActivePiece.ofInverted (R := R) (hw := hw) (S := S) hc U V K) := by
  intro P Q h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  let e := congrArg AnnularContactInterval (R.invertAt_workMarkers c hc U V K hw S)
  change cast e P.val = cast e Q.val at h'
  exact (Equiv.cast e).injective h'

/-- Inner cap exclusion using the very same normalized retained-section
bags as the outer cap (not bags of the whole original graph). Only geometric
descent is inverted; its ordinary active intervals come back to the original
coordinate system before the bramble count. -/
theorem AnnularActivePiece.no_deep_inner_cap_of_normalized_bags
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    {B₀ : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S} (X : AnnularContactFiber B₀)
    (hspan : S.vertexSet = univ) (O₀ : PendantGraphInput.SpliceOrder B₀)
    {N : Type*} [PartialOrder N] {k : ℕ}
    (D : AnnularSectionBags ((B₀.annularQuotient hspan).annularSection (X.localRetained hspan)) k N)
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
  by_contra hn
  have hdeep := Set.not_disjoint_iff_nonempty_inter.mp hn
  obtain ⟨c,hc⟩ := A.inner.openDisk_isConnected.nonempty
  have hco : c ∈ A.outer.openDisk := A.inner_inside (combing_openDisk_subset_closedDisk _ hc)
  let U := Classical.choice (combing_inverted_disk_exists c A.outer hco)
  let V := Classical.choice (combing_inverted_disk_exists c A.inner hc)
  let K (i : Fin a) := Classical.choice (combing_inverted_disk_exists c (R.circle i).disk (R.center_mem_circle_open hc i))
  let E := A.invertAt c hc U V
  let F := R.invertAt c hc U V K
  have hRegs : E.closedRegion = combingInvert c '' A.closedRegion := U.closedAnnulus_image V hc
  have hTout' (v : G.Vertex) (hv : v ∈ T) : E.drawing.vertexPoint v ∉ E.closedRegion := by
    rw [hRegs]
    change combingInvert c (A.drawing.vertexPoint v) ∉ _
    rw [(combingInvert_involutive c).injective.mem_set_image]
    exact hTout v hv
  have hmin' : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges F) S ≤ annularPaidEdgeCount (annularWorkZeroEdges F) C := by
    rw [R.invertAt_workZeroEdges c hc U V K]
    exact hmin
  obtain ⟨Q,hQ⟩ := AnnularActivePiece.exists_inverted_outer_side R c hc U V K hw S P hs hf
  have hDeep' : (E.drawing.pathInterior (Q.piece.val.path S) ∩
      F.toWeakRailedAnnulus.trimClosed (2*k+2) hfit).Nonempty := by
    rw [hQ,R.invertAt_trimClosed c hc U V K]
    change ((A.drawing.invertAt c (A.arc_ne_inner_point hc)).pathInterior _ ∩ _).Nonempty
    rw [A.drawing.invertAt_pathInterior, ← image_inter (combingInvert_involutive c).injective]
    exact hdeep.image _
  obtain ⟨L,_,hL,_,hLinj⟩ := Q.descent_family T hT hST hTout' hmin' (2*k) hfit hDeep'
  let m := 2*k+1
  let row' : Fin m → Fin a := fun i => ⟨i.val+2,by have := i.isLt; dsimp [m] at *; omega⟩
  let row : Fin m → Fin a := fun i => (row' i).rev
  let P' (i : Fin m) := (L i).piece.ofInverted hc U V K
  have hPinj : Function.Injective P' :=
    (AnnularActivePiece.ofInverted_injective hc U V K).comp hLinj
  have hrow : Function.Injective row := fun i j h =>
    Fin.ext (by have he := congrArg Fin.val (Fin.rev_injective h); change i.val+2=j.val+2 at he; omega)
  have htouch (i j : Fin m) (hij : i.val ≤ j.val) :
      (((P' j).val.path S).vertexSet ∩ (R.circle (row i)).cycle.vertexSet).Nonempty := by
    change ((((L j).piece.ofInverted hc U V K).val.path S).vertexSet ∩
      (F.circle (row' i)).cycle.vertexSet).Nonempty
    rw [AnnularActivePiece.ofInverted_path]
    have hb : 2*(j.val+2)+2 ≤ a := by have := j.isLt; dsimp [m] at *; omega
    rcases lt_or_eq_of_le hij with hlt | he
    · exact (L j).piece.outer_cap_meets_row_of_deep_hit F hw S (L j).start_outer
        (j.val+2) hb (row' i) (by change 1 < i.val+2; omega)
        (by change i.val+2 < j.val+2; omega) (hL j)
    · have hi : i = j := Fin.ext he
      subst i
      exact (L j).meets_own_deep_row (j.val+2) hb (by omega) (hL j)
  apply Nat.not_succ_le_self (2*k)
  apply X.normalized_active_row_bramble_bound hspan O₀ D P' hPinj row hrow
  · intro i
    have := i.isLt
    change 0 < a - (i.val+2+1) ∧ a - (i.val+2+1) + 1 < a
    dsimp [m] at *
    omega
  · intro i he
    have hh := congrArg Fin.val he
    change a - (i.val+2+1) = 1 at hh
    have := i.isLt
    dsimp [m] at *
    omega
  · intro i he
    have hh := congrArg Fin.val he
    change a - (i.val+2+1) = a-1-1 at hh
    have := i.isLt
    dsimp [m] at *
    omega
  · exact htouch

end Q23.Repair
#print axioms Q23.Repair.AnnularActivePiece.no_deep_inner_cap_of_normalized_bags
