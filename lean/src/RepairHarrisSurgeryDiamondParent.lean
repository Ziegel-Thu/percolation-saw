import RepairHarrisSurgeryPortSpec
import Mathlib.Logic.Function.Iterate

open Set Function
namespace Q23.RepairPercolation.Harris

def diamondDepth (x : Vertex) : ℕ := x.1.natAbs + x.2.natAbs

def diamondParent (x : Vertex) : Vertex :=
  if 0 < x.1 then (x.1-1,x.2)
  else if x.1 < 0 then (x.1+1,x.2)
  else if 0 < x.2 then (x.1,x.2-1)
  else if x.2 < 0 then (x.1,x.2+1) else x

theorem diamondDepth_zero_iff (x : Vertex) : diamondDepth x = 0 ↔ x = (0,0) := by
  rcases x with ⟨x,y⟩
  change x.natAbs + y.natAbs = 0 ↔ (x,y) = (0,0)
  constructor
  · intro h
    have hx : x.natAbs = 0 := by omega
    have hy : y.natAbs = 0 := by omega
    simp [Int.natAbs_eq_zero.mp hx, Int.natAbs_eq_zero.mp hy]
  · rintro h
    cases h
    decide

private theorem natAbs_down {x : ℤ} (h : 0 < x) :
    (x-1).natAbs + 1 = x.natAbs := by
  have h₁ := Int.ofNat_natAbs_of_nonneg (show 0 ≤ x-1 by omega)
  have h₂ := Int.ofNat_natAbs_of_nonneg (show 0 ≤ x by omega)
  omega

private theorem natAbs_up {x : ℤ} (h : x < 0) :
    (x+1).natAbs + 1 = x.natAbs := by
  have h₁ := Int.ofNat_natAbs_of_nonpos (show x+1 ≤ 0 by omega)
  have h₂ := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
  omega

theorem diamondParent_step (x : Vertex) (h : 0 < diamondDepth x) :
    diamondDepth (diamondParent x) + 1 = diamondDepth x ∧
    latticeAdj (diamondParent x) x := by
  rcases x with ⟨x,y⟩
  change 0 < x.natAbs + y.natAbs at h
  by_cases hx : 0 < x
  · simp only [diamondParent,Prod.fst,Prod.snd,if_pos hx,diamondDepth,latticeAdj]
    constructor
    · have := natAbs_down hx
      omega
    · have he : x - 1 - x = -1 := by omega
      rw [he,sub_self]
      decide
  by_cases hx' : x < 0
  · simp only [diamondParent,Prod.fst,Prod.snd,if_neg hx,if_pos hx',diamondDepth,latticeAdj]
    constructor
    · have := natAbs_up hx'
      omega
    · have he : x + 1 - x = 1 := by omega
      rw [he,sub_self]
      decide
  have ex : x = 0 := by omega
  subst x
  by_cases hy : 0 < y
  · simp only [diamondParent,Prod.fst,Prod.snd,lt_irrefl,if_false,if_pos hy,diamondDepth,latticeAdj]
    constructor
    · have := natAbs_down hy
      omega
    · have he : y - 1 - y = -1 := by omega
      rw [he]
      decide
  have hy' : y < 0 := by
    by_contra h'
    have ey : y = 0 := by omega
    simp [ey] at h
  simp only [diamondParent,Prod.fst,Prod.snd,lt_irrefl,if_false,if_neg hy,if_pos hy',diamondDepth,latticeAdj]
  constructor
  · have := natAbs_up hy'
    omega
  · have he : y + 1 - y = 1 := by omega
    rw [he]
    decide

theorem diamondDepth_iterate (x : Vertex) (k : ℕ) (hk : k ≤ diamondDepth x) :
    diamondDepth (diamondParent^[k] x) = diamondDepth x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    rw [Function.iterate_succ_apply']
    have p := (diamondParent_step (diamondParent^[k] x) (by omega)).1
    omega

def diamondAncestor (x : Vertex) (t : ℕ) : Vertex :=
  diamondParent^[diamondDepth x-t] x

theorem diamondAncestor_depth (x : Vertex) (t : ℕ) (h : t ≤ diamondDepth x) :
    diamondDepth (diamondAncestor x t) = t := by
  unfold diamondAncestor
  rw [diamondDepth_iterate _ _ (by omega)]
  omega

theorem diamondAncestor_top (x : Vertex) : diamondAncestor x (diamondDepth x) = x := by
  simp [diamondAncestor]

theorem diamondAncestor_zero (x : Vertex) : diamondAncestor x 0 = (0,0) :=
  (diamondDepth_zero_iff _).mp (diamondAncestor_depth _ _ (Nat.zero_le _))

theorem diamondAncestor_step (x : Vertex) (t : ℕ) (h : t < diamondDepth x) :
    diamondAncestor x t = diamondParent (diamondAncestor x (t+1)) := by
  unfold diamondAncestor
  rw [show diamondDepth x-t = (diamondDepth x-(t+1)).succ by omega,Function.iterate_succ_apply']

theorem diamondAncestor_parent (x : Vertex) (t : ℕ) (h : t < diamondDepth x) :
    diamondAncestor (diamondParent x) t = diamondAncestor x t := by
  unfold diamondAncestor
  have hd := (diamondParent_step x (by omega)).1
  rw [show diamondDepth x-t = (diamondDepth (diamondParent x)-t).succ by omega,Function.iterate_succ_apply]

theorem diamondAncestor_of_ancestor (x : Vertex) (s t : ℕ)
    (hst : s ≤ t) (ht : t ≤ diamondDepth x) :
    diamondAncestor (diamondAncestor x t) s = diamondAncestor x s := by
  change diamondParent^[diamondDepth (diamondAncestor x t)-s] (diamondAncestor x t) = diamondAncestor x s
  rw [diamondAncestor_depth _ _ ht]
  change diamondParent^[t-s] (diamondParent^[diamondDepth x-t] x) =
    diamondParent^[diamondDepth x-s] x
  rw [← Function.iterate_add_apply,show t-s+(diamondDepth x-t) = diamondDepth x-s by omega]

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.diamondParent_step
#print axioms Q23.RepairPercolation.Harris.diamondAncestor_of_ancestor
