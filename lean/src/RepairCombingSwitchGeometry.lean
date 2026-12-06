import RepairCombingSwitchData

namespace Q23.Repair.CombingSwitch

open Set

private theorem boundary_subset_closed (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
  rintro z ⟨u, _hu, rfl⟩
  exact ⟨u, rfl⟩

private theorem boundary_disjoint_open (D : JordanDisk) :
    Disjoint D.boundary D.openDisk := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have h : v = u := D.injective hvu
  subst v
  change u.val.1 ^ 2 + u.val.2 ^ 2 = 1 at hu
  change u.val.1 ^ 2 + u.val.2 ^ 2 < 1 at hv
  linarith

theorem rowIndex_injective (a b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a) :
    Function.Injective (rowIndex a b hroom) := by
  intro i j hij
  have h := congrArg Fin.val hij
  fin_cases i <;> fin_cases j <;> simp [rowIndex] at h ⊢ <;> omega

/-- The four work rows lie strictly inside the current clipped band.  This
uses only the actual nesting and the injective disk parametrizations. -/
theorem work_row_inside_current {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (b : ℕ)
    (hroom : 2 * (b + 3) + 10 ≤ a) (r : Fin 4) :
    A.drawing.cycleImage (R.circle (rowIndex a b hroom r)).cycle ⊆
      R.toWeakRailedAnnulus.trimOpen b (by omega) := by
  let o := R.toWeakRailedAnnulus.trimOuterIndex b (by omega)
  let i := R.toWeakRailedAnnulus.trimInnerIndex b (by omega)
  have houter : o.val < (rowIndex a b hroom r).val := by
    fin_cases r <;> simp [rowIndex, o, WeakRailedAnnulus.trimOuterIndex] <;> omega
  have hinner : (rowIndex a b hroom r).val < i.val := by
    fin_cases r <;> simp [rowIndex, i, WeakRailedAnnulus.trimInnerIndex] <;> omega
  intro z hz
  rw [(R.circle (rowIndex a b hroom r)).image_eq_boundary] at hz
  change z ∈ (R.circle o).disk.openDisk ∧ z ∉ (R.circle i).disk.closedDisk
  refine ⟨R.nested o _ houter (boundary_subset_closed _ hz), ?_⟩
  intro hzi
  exact Set.disjoint_left.mp (boundary_disjoint_open _) hz
    (R.nested _ i hinner hzi)

/-- Three more layers remove all four work rows, including all their points.
Hence expanding a contracted contact cannot add any deep-band contact. -/
theorem work_row_disjoint_deep {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (b : ℕ)
    (hroom : 2 * (b + 3) + 10 ≤ a) (r : Fin 4) :
    Disjoint (A.drawing.cycleImage (R.circle (rowIndex a b hroom r)).cycle)
      (R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega)) := by
  let o := R.toWeakRailedAnnulus.trimOuterIndex (b + 3) (by omega)
  let i := R.toWeakRailedAnnulus.trimInnerIndex (b + 3) (by omega)
  have hside : (rowIndex a b hroom r).val < o.val ∨
      i.val < (rowIndex a b hroom r).val := by
    fin_cases r <;> simp [rowIndex, o, i, WeakRailedAnnulus.trimOuterIndex,
      WeakRailedAnnulus.trimInnerIndex] <;> omega
  apply Set.disjoint_left.mpr
  intro z hz hzU
  rw [(R.circle (rowIndex a b hroom r)).image_eq_boundary] at hz
  change z ∈ (R.circle o).disk.openDisk ∧ z ∉ (R.circle i).disk.closedDisk at hzU
  rcases hside with ho | hi
  · exact Set.disjoint_left.mp (boundary_disjoint_open _) hz
      (R.nested _ o ho (combing_openDisk_subset_closedDisk _ hzU.1))
  · exact hzU.2 (combing_openDisk_subset_closedDisk _
      (R.nested i _ hi (boundary_subset_closed _ hz)))

end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.rowIndex_injective
#print axioms Q23.Repair.CombingSwitch.work_row_inside_current
#print axioms Q23.Repair.CombingSwitch.work_row_disjoint_deep
