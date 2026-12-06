import RepairAnnularBoundaryFrame
open Set
namespace Q23.Repair.AnnularSlit
noncomputable section

def FourArcBoundary.ofFourPaths (D : JordanDisk) (a : Fin 4 ↪ Plane)
    (C : Path (a 0) (a 1)) (Y : Path (a 1) (a 2))
    (E : Path (a 2) (a 3)) (X : Path (a 3) (a 0))
    (hc : Function.Injective C) (hy : Function.Injective Y)
    (he : Function.Injective E) (hx : Function.Injective X)
    (hcover : ((range C ∪ range Y) ∪ range E) ∪ range X = D.boundary)
    (mCY : range C ∩ range Y ⊆ {a 1}) (mCE : Disjoint (range C) (range E))
    (mCX : range C ∩ range X ⊆ {a 0}) (mYE : range Y ∩ range E ⊆ {a 2})
    (mYX : Disjoint (range Y) (range X)) (mEX : range E ∩ range X ⊆ {a 3}) : FourArcBoundary D := by
  let P : ∀ i : Fin 4, Path (a i) (a (i+1)) :=
    Fin.cases C (Fin.cases Y (Fin.cases E (Fin.cases X (fun i => Fin.elim0 i))))
  have e0 : P 0 = C := rfl
  have e1 : P 1 = Y := rfl
  have e2 : P 2 = E := rfl
  have e3 : P 3 = X := rfl
  have hi : ∀ i, Function.Injective (P i) := by
    intro i; fin_cases i <;> assumption
  refine FourArcBoundary.ofPaths D a P hi ?_ ?_
  · rw [← hcover]; ext z
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,h⟩; fin_cases i
      · exact Or.inl (Or.inl (Or.inl (e0 ▸ h)))
      · exact Or.inl (Or.inl (Or.inr (e1 ▸ h)))
      · exact Or.inl (Or.inr (e2 ▸ h))
      · exact Or.inr (e3 ▸ h)
    · rintro (((h|h)|h)|h)
      · exact ⟨0,e0.symm ▸ h⟩
      · exact ⟨1,e1.symm ▸ h⟩
      · exact ⟨2,e2.symm ▸ h⟩
      · exact ⟨3,e3.symm ▸ h⟩
  · have key (i j : Fin 4) (hij : i.val < j.val) (t u : UnitInterval)
        (ee : P i t = P j u) : (t=0 ∨ t=1) ∧ (u=0 ∨ u=1) := by
      have h : P i t ∈ range (P i) ∩ range (P j) := ⟨mem_range_self t,⟨u,ee.symm⟩⟩
      have atStart {j : Fin 4} {s : UnitInterval} (h : P j s = a j) : s=0 := hi j (h.trans (P j).source.symm)
      have atEnd {j : Fin 4} {s : UnitInterval} (h : P j s = a (j+1)) : s=1 := hi j (h.trans (P j).target.symm)
      fin_cases i <;> fin_cases j <;> norm_num at hij
      · have ep : P 0 t = a 1 := mem_singleton_iff.mp (mCY h)
        exact ⟨Or.inr (atEnd ep),Or.inl (atStart (ee.symm.trans ep))⟩
      · exact (Set.disjoint_left.mp mCE h.1 h.2).elim
      · have ep : P 0 t = a 0 := mem_singleton_iff.mp (mCX h)
        exact ⟨Or.inl (atStart ep),Or.inr (atEnd (ee.symm.trans ep))⟩
      · have ep : P 1 t = a 2 := mem_singleton_iff.mp (mYE h)
        exact ⟨Or.inr (atEnd ep),Or.inl (atStart (ee.symm.trans ep))⟩
      · exact (Set.disjoint_left.mp mYX h.1 h.2).elim
      · have ep : P 2 t = a 3 := mem_singleton_iff.mp (mEX h)
        exact ⟨Or.inr (atEnd ep),Or.inl (atStart (ee.symm.trans ep))⟩
    intro i j h t u e
    rcases lt_or_gt_of_ne h with hij | hji
    · exact key i j hij t u e
    · exact (key j i hji u t e.symm).symm
#print axioms FourArcBoundary.ofFourPaths
end
end Q23.Repair.AnnularSlit
