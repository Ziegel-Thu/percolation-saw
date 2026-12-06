import RepairUniformSupplyNativeBand
import RepairUniformSupplyNestedRealization

open Set
namespace Q23.Repair

/-- Nested actual ring boundaries lie in the closed annulus of the extreme
two rings. This concerns each whole Jordan boundary, not just graph vertices. -/
theorem uniformSupply_nested_boundary_in_annulus {m : ℕ} (hm : 2 ≤ m)
    (C : Fin m → EndpointLatticeCircle)
    (h : ∀ i j, i.val < j.val → (C j).disk.closedDisk ⊆ (C i).disk.openDisk) :
    let a : Fin m := ⟨0,by omega⟩
    let b : Fin m := ⟨m-1,by omega⟩
    ∀ i, (C i).disk.boundary ⊆ closedAnnulus (C a).disk (C b).disk := by
  intro a b i p hp
  have hp' := hp
  rw [JordanDisk.boundary_eq_closed_sdiff_open] at hp'
  have hclosed (J : JordanDisk) : J.openDisk ⊆ J.closedDisk := by
    rw [← J.closure_openDisk]; exact subset_closure
  have ha : p ∈ (C a).disk.closedDisk := by
    by_cases hi : i = a
    · subst i; exact hp'.1
    · have he : a.val < i.val := by
        have hne := Fin.val_ne_of_ne hi
        change i.val ≠ 0 at hne
        change 0 < i.val
        omega
      exact hclosed _ (h a i he hp'.1)
  have hb : p ∉ (C b).disk.openDisk := by
    by_cases hi : i = b
    · subst i; exact hp'.2
    · intro hh
      have hne := Fin.val_ne_of_ne hi
      have he : i.val < b.val := by
        have hit := i.isLt
        change i.val ≠ m-1 at hne
        change i.val < m-1
        omega
      exact hp'.2 (h i b he (hclosed _ hh))
  exact ⟨ha,hb⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_nested_boundary_in_annulus
