import RepairCombingCutNestedSeamOrder
import Mathlib.Data.Fin.Tuple.Sort

open Set
namespace Q23.Repair

/-- A single common mark orders the entire physical packing. Ranking
counts contained disks; it is not an artificial order on vertex labels. -/
theorem ordered_essential_seams {ι : Type*} [Fintype ι]
    (D : ι → JordanDisk) (m : Plane) (inside : ∀ i, m ∈ (D i).openDisk)
    (dis : Pairwise (fun i j => Disjoint (D i).boundary (D j).boundary)) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i j, i < j →
      (D (e i)).closedDisk ⊆ (D (e j)).openDisk := by
  classical
  have close (T : JordanDisk) : T.openDisk ⊆ T.closedDisk :=
    T.closure_openDisk ▸ subset_closure
  have not_self (T : JordanDisk) : ¬ T.closedDisk ⊆ T.openDisk := by
    intro h
    have hc : IsConnected T.boundary :=
      Q23.External.planeHomeomorph.isConnected_preimage.mp T.boundary_isJordanCurve.isConnected
    obtain ⟨p,hp⟩ := hc.nonempty
    rw [T.boundary_eq_closed_sdiff_open] at hp
    exact hp.2 (h hp.1)
  let below (i : ι) : Finset ι := Finset.univ.filter (fun j => (D j).closedDisk ⊆ (D i).closedDisk)
  let rank (i : ι) := (below i).card
  have rank_lt (i j : ι) (h : (D i).closedDisk ⊆ (D j).openDisk) :
      rank i < rank j := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro l hl
      simp only [below,Finset.mem_filter,Finset.mem_univ,true_and] at hl ⊢
      exact hl.trans (h.trans (close _))
    · intro e
      have hm : j ∈ below j := by simp [below]
      rw [← e] at hm
      have hj : (D j).closedDisk ⊆ (D i).closedDisk := (Finset.mem_filter.mp hm).2
      exact not_self _ (hj.trans h)
  have strict_or {i j : ι} (h : i ≠ j) :
      (D i).closedDisk ⊆ (D j).openDisk ∨ (D j).closedDisk ⊆ (D i).openDisk :=
    (D i).strict_nesting_of_common_mark (D j) (inside i) (inside j) (dis h)
  have rank_inj : Function.Injective rank := by
    intro i j h
    by_contra ne
    rcases strict_or ne with h'|h'
    · exact (rank_lt i j h').ne h
    · exact (rank_lt j i h').ne h.symm
  let f := (Fintype.equivFin ι).symm
  let r := rank ∘ f
  let p := Tuple.sort r
  let e := p.trans f
  refine ⟨e,?_⟩
  intro i j hij
  have le : rank (e i) ≤ rank (e j) := Tuple.monotone_sort r hij.le
  have ne : e i ≠ e j := fun h => hij.ne (e.injective h)
  rcases strict_or ne with h|h
  · exact h
  · exact (not_lt_of_ge le (rank_lt _ _ h)).elim

/-- Consecutive indices have no third physical disk in their gap. -/
theorem ordered_essential_seams_consecutive {ι : Type*} {n : ℕ}
    (D : ι → JordanDisk) (e : Fin (n+1) ≃ ι)
    (strict : ∀ i j, i < j → (D (e i)).closedDisk ⊆ (D (e j)).openDisk)
    (k : Fin n) (l : ι) :
    (D l).closedDisk ⊆ (D (e k.castSucc)).closedDisk ∨
      (D (e k.succ)).closedDisk ⊆ (D l).closedDisk := by
  obtain ⟨i,rfl⟩ := e.surjective l
  have mono {a b : Fin (n+1)} (h : a ≤ b) : (D (e a)).closedDisk ⊆ (D (e b)).closedDisk :=
    (lt_or_eq_of_le h).elim (fun h' =>
      (strict a b h').trans ((D (e b)).closure_openDisk ▸ subset_closure))
      (fun h' => h' ▸ subset_rfl)
  by_cases h : i ≤ k.castSucc
  · exact Or.inl (mono h)
  · exact Or.inr (mono (by
      change k.val+1 ≤ i.val
      exact Nat.succ_le_of_lt (lt_of_not_ge h)))

end Q23.Repair
#print axioms Q23.Repair.ordered_essential_seams
#print axioms Q23.Repair.ordered_essential_seams_consecutive
