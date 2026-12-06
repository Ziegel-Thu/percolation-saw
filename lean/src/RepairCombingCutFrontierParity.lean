import RepairPlane
import Mathlib.Data.ZMod.Basic

namespace Q23.Repair

/-- Exact parity of crossings around a vertex. Read the labels of the
incident face corners in their actual cyclic order; an edge is counted
precisely when its two adjacent labels differ (bridges with the same
label have weight zero). The wrap from final corner back to first is
included. -/
theorem cyclic_face_change_even {n : ℕ} (face : Fin (n+1) → Bool) :
    Even ((Finset.univ.filter (fun i => face i ≠ face (i+1))).card) := by
  let b (i : Fin (n+1)) : ZMod 2 := if face i then 1 else 0
  let a := Equiv.addRight (1 : Fin (n+1))
  have term (i : Fin (n+1)) :
      (if face i ≠ face (i+1) then (1 : ZMod 2) else 0) = b i + b (a i) := by
    dsimp [a]
    change (if face i ≠ face (i+1) then (1 : ZMod 2) else 0) = b i + b (i+1)
    cases h0 : face i <;> cases h1 : face (i+1) <;> simp [b,h0,h1] <;> decide
  have hsum :
      (∑ i : Fin (n+1), if face i ≠ face (i+1) then (1 : ZMod 2) else 0) = 0 := by
    simp only [term,Finset.sum_add_distrib]
    have ha : (∑ i : Fin (n+1), b (a i)) = ∑ i : Fin (n+1), b i := Equiv.sum_comp a b
    rw [ha,← two_mul]
    rw [show (2:ZMod 2) = 0 by decide,zero_mul]
  have hcast :
      (((Finset.univ.filter (fun i => face i ≠ face (i+1))).card : ℕ) : ZMod 2) = 0 := by
    simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_one,mul_one] using hsum
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hcast)

end Q23.Repair
#print axioms Q23.Repair.cyclic_face_change_even
