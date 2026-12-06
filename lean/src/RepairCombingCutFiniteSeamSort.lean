import RepairCombingCutNestedSeamOrder
import Mathlib.Data.Finset.Sort

open Set
namespace Q23.Repair

private theorem closed_le_not_open (D : JordanDisk) :
    ¬ D.closedDisk ⊆ D.openDisk := by
  intro h
  let u : unitClosedDisk := ⟨(1,0),by norm_num [unitClosedDisk]⟩
  have hB : D.map u ∈ D.boundary := ⟨u,by norm_num [u,unitCircle],rfl⟩
  rw [D.boundary_eq_closed_sdiff_open] at hB
  exact hB.2 (h hB.1)

private theorem closed_le_of_open_le {D B : JordanDisk} (h : D.closedDisk ⊆ B.openDisk) :
    D.closedDisk ⊆ B.closedDisk := by
  rw [← B.closure_openDisk]
  exact h.trans subset_closure

/-- A family of actual disjoint seams all surrounding the same mark can
be reindexed by strict closed-in-open inclusion. This gives a concrete
finite order regardless of the order in which shell witnesses appeared. -/
theorem exists_strictly_sorted_essential_seams (n : ℕ) (D : Fin n → JordanDisk)
    (m : Plane) (inside : ∀ i, m ∈ (D i).openDisk)
    (dis : Pairwise (fun i j => Disjoint (D i).boundary (D j).boundary)) :
    ∃ E : Equiv.Perm (Fin n), ∀ i j : Fin n, i < j →
      (D (E i)).closedDisk ⊆ (D (E j)).openDisk := by
  classical
  let r (i j : Fin n) := (D i).closedDisk ⊆ (D j).closedDisk
  have totalStrict {i j : Fin n} (h : i ≠ j) :
      (D i).closedDisk ⊆ (D j).openDisk ∨ (D j).closedDisk ⊆ (D i).openDisk :=
    (D i).strict_nesting_of_common_mark (D j) (inside i) (inside j) (dis h)
  letI : IsTrans (Fin n) r := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  letI : Std.Antisymm r := ⟨by
    intro i j hij hji
    by_contra h
    rcases totalStrict h with ij|ji
    · exact closed_le_not_open (D j) (hji.trans ij)
    · exact closed_le_not_open (D i) (hij.trans ji)⟩
  letI : Std.Total r := ⟨by
    intro i j
    by_cases h : i = j
    · exact Or.inl (h ▸ subset_rfl)
    · exact (totalStrict h).imp closed_le_of_open_le closed_le_of_open_le⟩
  let s := (Finset.univ : Finset (Fin n)).sort r
  have len : s.length = n := by simp [s]
  let f (i : Fin n) : Fin n := s.get (Fin.cast len.symm i)
  have inj : Function.Injective f :=
    ((Finset.univ.sort_nodup r).injective_get).comp (Fin.cast_injective _)
  let E := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨E,?_⟩
  intro i j lt
  have hlt : Fin.cast len.symm i < Fin.cast len.symm j := lt
  have sub : (D (f i)).closedDisk ⊆ (D (f j)).closedDisk :=
    List.pairwise_iff_get.mp ((Finset.univ : Finset (Fin n)).pairwise_sort r) _ _ hlt
  have neq : f i ≠ f j := fun h => lt.ne (inj h)
  rcases totalStrict neq with h|h
  · exact h
  · exact (closed_le_not_open (D (f i)) (sub.trans h)).elim

end Q23.Repair
#print axioms Q23.Repair.exists_strictly_sorted_essential_seams
