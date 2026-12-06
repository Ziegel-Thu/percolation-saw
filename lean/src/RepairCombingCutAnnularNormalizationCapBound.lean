import RepairCombingCutAnnularNormalizationCount
import RepairCombingCutOuterCapBound

open Set
namespace Q23.Repair

/-- Step 3 outer cap bound from bags of the actual normalized retained
section; all cap descent and shortcuts still refer to original edges. -/
theorem AnnularOuterSide.no_deep_outer_cap_of_normalized_bags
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
  apply X.normalized_active_row_bramble_bound hspan O₀ D (fun i => (F i).piece) hFinj row hrow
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

end Q23.Repair
#print axioms Q23.Repair.AnnularOuterSide.no_deep_outer_cap_of_normalized_bags
