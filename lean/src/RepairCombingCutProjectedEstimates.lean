import RepairCombingCutProjectedBags

open Set
namespace Q23.Repair
set_option maxHeartbeats 1000000

/-- Step 3 outer cap bound from bags of the actual normalized retained
section; all cap descent and shortcuts still refer to original edges. -/
theorem AnnularOuterSide.no_deep_outer_cap_of_projected_bags
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    {B₀ : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
    (O₀ : PendantGraphInput.SpliceOrder B₀)
    {H : FiniteMultigraph} {N : Type*} [PartialOrder N] {k : ℕ}
    {D : AnnularSectionBags H k N} (X : AnnularProjectedBags B₀ D)
    (T : Set G.Vertex) (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (hfit : 2*(2*k+2)+2 ≤ a) (P : AnnularOuterSide R hw S) :
    Disjoint (A.drawing.pathInterior (P.piece.val.path S))
      (R.toWeakRailedAnnulus.trimClosed (2*k+2) hfit) := by
  by_contra hn
  have hdeep := Set.not_disjoint_iff_nonempty_inter.mp hn
  obtain ⟨F,_,hF,_,hFinj⟩ := AnnularOuterSide.descent_family T hT hST hTout hmin (2*k) hfit P hdeep
  let m := 2*k+1
  let row : Fin m → Fin a := fun i => ⟨i.val+2,by have := i.isLt; dsimp [m] at *; omega⟩
  have hrow : Function.Injective row := fun i j h =>
    Fin.ext (by have he := congrArg Fin.val h; change i.val+2=j.val+2 at he; omega)
  let L (i : Fin m) := (F i).piece.val.path S
  let J (i : Fin m) := (R.circle (row i)).cycle
  have htouch (i j : Fin m) (hij : i.val ≤ j.val) :
      ((L j).vertexSet ∩ (J i).vertexSet).Nonempty := by
    have hb : 2*(j.val+2)+2 ≤ a := by have := j.isLt; dsimp [m] at *; omega
    rcases lt_or_eq_of_le hij with hlt | he
    · exact (F j).piece.outer_cap_meets_row_of_deep_hit R hw S (F j).start_outer
        (j.val+2) hb (row i) (by change 1 < i.val+2; omega)
        (by change i.val+2 < j.val+2; omega) (hF j)
    · have hi : i = j := Fin.ext he
      subst i
      exact (F j).meets_own_deep_row (j.val+2) hb (by omega) (hF j)
  apply Nat.not_succ_le_self (2*k)
  apply X.active_row_bramble_bound O₀ (fun i => (F i).piece) hFinj row hrow
  · intro i
    have := i.isLt
    change 0 < i.val + 2 ∧ i.val + 2 + 1 < a
    dsimp [m] at *
    omega
  · intro i he
    have hh := congrArg Fin.val he
    change i.val+2 = 1 at hh
    omega
  · intro i he
    have hh := congrArg Fin.val he
    change i.val+2 = a-1-1 at hh
    have := i.isLt
    dsimp [m] at *
    omega
  · exact htouch

/-- Inner cap exclusion using the very same normalized retained-section
bags as the outer cap (not bags of the whole original graph). Only geometric
descent is inverted; its ordinary active intervals come back to the original
coordinate system before the bramble count. -/
theorem AnnularActivePiece.no_deep_inner_cap_of_projected_bags
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    {B₀ : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
    (O₀ : PendantGraphInput.SpliceOrder B₀)
    {H : FiniteMultigraph} {N : Type*} [PartialOrder N] {k : ℕ}
    {D : AnnularSectionBags H k N} (X : AnnularProjectedBags B₀ D)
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
  apply X.active_row_bramble_bound O₀ P' hPinj row hrow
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

section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s} {hw : 4 ≤ a}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
private theorem transverse_meets_strict_row (P : AnnularTransversePiece R hw S)
    (j : Fin a) (ho : 1 < j.val) (hi : j.val < a-2) :
    (((P.val.val.path S).vertexSet) ∩ (R.circle j).cycle.vertexSet).Nonempty := by
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let I := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  have hO : O.val < j.val := ho
  have hI : j.val < I.val := by dsimp [I,WeakRailedAnnulus.trimInnerIndex]; omega
  let Q := P.val.val.path S
  have hout (v : G.Vertex) (hv : v ∈ (R.circle O).cycle.vertexSet) :
      A.drawing.vertexPoint v ∉ (R.circle j).disk.closedDisk := by
    have h := ((R.circle O).mem_boundary_iff_vertex v).mpr hv
    rw [(R.circle O).disk.boundary_eq_closed_sdiff_open] at h
    exact fun h' => h.2 (R.nested O j hO h')
  have hin (v : G.Vertex) (hv : v ∈ (R.circle I).cycle.vertexSet) :
      A.drawing.vertexPoint v ∈ (R.circle j).disk.openDisk := by
    have h := ((R.circle I).mem_boundary_iff_vertex v).mpr hv
    rw [(R.circle I).disk.boundary_eq_closed_sdiff_open] at h
    exact R.nested j I hI h.1
  by_contra hn
  have ha (k : Fin (Q.length+1)) : Q.vertex k ∉ (R.circle j).cycle.vertexSet := by
    intro hv
    exact hn ⟨Q.vertex k,⟨k,rfl⟩,hv⟩
  have hside := (R.circle j).circle_inside_iff_path_interval Q 0 (Fin.last Q.length)
    (fun k _ _ => ha k) (fun e _ _ => (P.val.geometry R hw S).1 ⟨e,rfl⟩)
    (Fin.last Q.length) (Nat.zero_le _) le_rfl
  rcases P.property with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact hout _ h₁ (combing_openDisk_subset_closedDisk _ (hside.mpr (hin _ h₂)))
  · exact hout _ h₂ (combing_openDisk_subset_closedDisk _ (hside.mp (hin _ h₁)))

/-- Quantitative normalized river count on the actual, untrimmed transverse
active pieces (not a chosen family of replacement paths). -/
theorem AnnularProjectedBags.transverse_count_le_double {H : FiniteMultigraph}
    {k : ℕ} {N : Type*} [PartialOrder N] {D : AnnularSectionBags H k N}
    (X : AnnularProjectedBags B D) (O : PendantGraphInput.SpliceOrder B)
    (ha : 2*k+5 ≤ a) :
    Fintype.card (AnnularTransversePiece R hw S) ≤ 2*k := by
  by_contra! h
  let m := 2*k+1
  let E : Fin (Fintype.card (AnnularTransversePiece R hw S)) ≃ AnnularTransversePiece R hw S :=
    (Fintype.equivFin _).symm
  let selected : Fin m → Fin (Fintype.card (AnnularTransversePiece R hw S)) :=
    fun i => ⟨i.val,by have := i.isLt; dsimp [m] at *; omega⟩
  let F (i : Fin m) := (E (selected i)).val
  let row : Fin m → Fin a := fun i => ⟨i.val+2,by have := i.isLt; dsimp [m] at *; omega⟩
  have hF : Function.Injective F := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card (AnnularTransversePiece R hw S)) => z.val) (E.injective (Subtype.ext h)))
  have hrow : Function.Injective row := fun i j h =>
    Fin.ext (by have he := congrArg Fin.val h; change i.val+2=j.val+2 at he; omega)
  have hlo (i : Fin m) : 1 < (row i).val := by change 1 < i.val+2; omega
  have hhi (i : Fin m) : (row i).val < a-2 := by
    have := i.isLt
    change i.val+2 < a-2
    dsimp [m] at *
    omega
  apply Nat.not_succ_le_self (2*k)
  apply X.active_row_bramble_bound O F hF row hrow
  · intro i
    have h₁ := hlo i
    have h₂ := hhi i
    omega
  · intro i he
    have hh := congrArg Fin.val he
    have h₁ := hlo i
    change (row i).val = 1 at hh
    omega
  · intro i he
    have hh := congrArg Fin.val he
    have h₂ := hhi i
    change (row i).val = a-1-1 at hh
    omega
  · intro i j _
    exact transverse_meets_strict_row (E (selected j)) (row i) (hlo i) (hhi i)

end
end Q23.Repair
#print axioms Q23.Repair.AnnularOuterSide.no_deep_outer_cap_of_projected_bags
#print axioms Q23.Repair.AnnularActivePiece.no_deep_inner_cap_of_projected_bags
#print axioms Q23.Repair.AnnularProjectedBags.transverse_count_le_double
