import RepairCombingCutAnnularNormalizationCount
import RepairRailCircleSides

open Set
namespace Q23.Repair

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
theorem AnnularContactFiber.transverse_count_le_double_of_normalized_bags (X : AnnularContactFiber B)
    (hspan : S.vertexSet = univ) (O : PendantGraphInput.SpliceOrder B)
    {k : ℕ} {N : Type*} [PartialOrder N]
    (D : AnnularSectionBags ((B.annularQuotient hspan).annularSection (X.localRetained hspan)) k N)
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
  apply X.normalized_active_row_bramble_bound hspan O D F hF row hrow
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

end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.transverse_count_le_double_of_normalized_bags
