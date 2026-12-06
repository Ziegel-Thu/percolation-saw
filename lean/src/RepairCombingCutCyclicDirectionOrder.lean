import Schoenflies.SkeletonSectors
import Mathlib.Data.Finset.Sort
import Mathlib.Order.RelClasses

open Set Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

private theorem rotate₂ {u v w : GeoPlane} (h : v ∈ arcCCW u w) :
    u ∈ arcCCW w v :=
  mem_arcCCW_rotate.mp (mem_arcCCW_rotate.mp h)

private theorem arc_inside_cut
    {u a b c : GeoPlane} (hu : IsDirection u) (ha : IsDirection a)
    (hb : IsDirection b) (hc : IsDirection c)
    (hau : a ≠ u) (hbu : b ≠ u) (hcu : c ≠ u)
    (hab : a ∈ arcCCW u b) (hacb : c ∈ arcCCW a b) :
    a ∈ arcCCW u c ∧ c ∈ arcCCW u b := by
  have hac : a ≠ c := fun h => left_notMem_arcCCW a b (h.symm ▸ hacb)
  have hcb : c ≠ b := fun h => right_notMem_arcCCW a b (h ▸ hacb)
  have total₁ := mem_arcCCW_total hu.ne_zero ha hc hac
    (by simpa only [dir_self hu] using hau) (by simpa only [dir_self hu] using hcu)
  have total₂ := mem_arcCCW_total hu.ne_zero hc hb hcb
    (by simpa only [dir_self hu] using hcu) (by simpa only [dir_self hu] using hbu)
  refine ⟨?_,?_⟩
  · rcases total₁ with h|h
    · exact h
    · exact (notMem_arcCCW_swap hab (arcCCW_trans (rotate₂ h) hacb)).elim
  · rcases total₂ with h|h
    · exact h
    · exact (notMem_arcCCW_swap h
        (arcCCW_trans (rotate₂ hab) (rotate₂ hacb))).elim

private theorem cut_strict_order {D : Set GeoPlane} (hD : ∀ x ∈ D, IsDirection x)
    {u : GeoPlane} (hu : IsDirection u) (hU : u ∉ D) :
    IsStrictTotalOrder D (fun x y : D => x.val ∈ arcCCW u y.val) where
  irrefl x := right_notMem_arcCCW _ _
  trans _ _ _ := arcCCW_trans
  trichotomous x y hn₁ hn₂ := by
    by_contra h
    have hh : x.val ≠ y.val := fun h' => h (Subtype.ext h')
    have hx : x.val ≠ dir u := fun h' => hU ((dir_self hu ▸ h') ▸ x.property)
    have hy : y.val ≠ dir u := fun h' => hU ((dir_self hu ▸ h') ▸ y.property)
    exact (mem_arcCCW_total hu.ne_zero (hD _ x.property) (hD _ y.property) hh hx hy).elim hn₁ hn₂

/-- Enumerate a finite circular set of unit rays in actual angular order.
Consecutiveness is certified for every index, including the wrap from
the final ray back to the first. -/
theorem exists_sector_cyclic_index
    (D : Set GeoPlane) (hfin : D.Finite) (hD : ∀ x ∈ D, IsDirection x)
    (n : ℕ) (hcard : Nat.card D = n+1) (hn : 0 < n) :
    ∃ f : Fin (n+1) ≃ D, ∀ i, IsSectorPair D (f i).val (f (i+1)).val := by
  classical
  obtain ⟨u,hu,hdet⟩ := exists_isDirection_det_ne_zero hfin
  have hU : u ∉ D := fun h => hdet _ h hu.ne_zero (det_self _)
  letI : Fintype D := hfin.fintype
  letI := cut_strict_order hD hu hU
  letI : LinearOrder D := linearOrderOfSTO (fun x y : D => x.val ∈ arcCCW u y.val)
  let E : Fin (n+1) ≃o D := Fintype.orderIsoFinOfCardEq D (by rwa [Nat.card_eq_fintype_card] at hcard)
  have less {i j : Fin (n+1)} : i < j ↔ (E i).val ∈ arcCCW u (E j).val :=
    E.lt_iff_lt.symm
  have hU' (v : D) : v.val ≠ u := fun h => hU (h ▸ v.property)
  refine ⟨E.toEquiv,?_⟩
  intro i
  let j := i + 1
  have hmod : j.val = (i.val+1)%(n+1) := by
    simp [j,Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (by omega : 1 < n+1)]
  have hiJ : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    have hi := i.isLt
    by_cases hLast : i.val = n
    · rw [hmod,hLast,Nat.mod_self] at hval
      omega
    · rw [hmod,Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)] at hval
      omega
  refine ⟨(E i).property,(E j).property,fun h => hiJ (E.injective (Subtype.ext h)),?_⟩
  intro z hz hZ
  let k := E.symm ⟨z,hz⟩
  have hk : E k = ⟨z,hz⟩ := E.apply_symm_apply _
  have hZ' : (E k).val ∈ arcCCW (E i).val (E j).val := by
    change z ∈ arcCCW (E i).val (E j).val at hZ
    rw [hk]
    exact hZ
  have neI : k ≠ i := fun h => left_notMem_arcCCW _ _ (h ▸ hZ')
  have neJ : k ≠ j := fun h => right_notMem_arcCCW _ _ (h ▸ hZ')
  by_cases hLast : i.val = n
  · have hJ : j.val = 0 := by rw [hmod,hLast,Nat.mod_self]
    have hjk : j < k := by
      apply Fin.lt_iff_val_lt_val.mpr
      have hn' : k.val ≠ j.val := fun h => neJ (Fin.ext h)
      omega
    have hki : k < i := by
      apply Fin.lt_iff_val_lt_val.mpr
      have hn' : k.val ≠ i.val := fun h => neI (Fin.ext h)
      have := k.isLt
      omega
    have hbetween := arcCCW_trans' (less.mp hjk) (less.mp hki)
    exact notMem_arcCCW_swap hbetween (mem_arcCCW_rotate.mp hZ')
  · have hJ : j.val = i.val + 1 := by
      have hi : i.val + 1 < n+1 := by have := i.isLt; omega
      rw [hmod,Nat.mod_eq_of_lt hi]
    have hij : i < j := Fin.lt_iff_val_lt_val.mpr (by omega)
    have h := arc_inside_cut hu (hD _ (E i).property) (hD _ (E j).property) (hD _ (E k).property)
      (hU' _) (hU' _) (hU' _) (less.mp hij) hZ'
    have hik := Fin.lt_iff_val_lt_val.mp (less.mpr h.1)
    have hkj := Fin.lt_iff_val_lt_val.mp (less.mpr h.2)
    omega

end Q23.Repair
#print axioms Q23.Repair.exists_sector_cyclic_index
