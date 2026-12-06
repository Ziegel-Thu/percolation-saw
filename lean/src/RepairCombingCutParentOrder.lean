import RepairCombingCutTwoRootTree

open Set Function SimpleGraph
namespace Q23.Repair

/-- The generic depth-monotone parent tree: applied later to the actual
dual cotree without equipping the face type with an arbitrary order. -/
structure ParentDepth (V : Type*) where
  root : V
  p : V → V
  d : V → ℕ
  d_root : d root = 0
  zero_root : ∀ v, d v = 0 → v = root
  p_root : p root = root
  step : ∀ v, d (p v) = d v - 1

namespace ParentDepth
variable {V : Type*} (D : ParentDepth V)

def below (u v : V) : Prop := ∃ n : ℕ, D.p^[n] v = u

theorem iter_depth (n : ℕ) (v : V) : D.d (D.p^[n] v) = D.d v - n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply,ih,D.step]
    omega

theorem iter_root (v : V) : D.p^[D.d v] v = D.root := by
  apply D.zero_root
  rw [D.iter_depth,Nat.sub_self]

theorem below_refl (v : V) : D.below v v := ⟨0,rfl⟩

theorem below_trans {u v w : V} (h : D.below u v) (h' : D.below v w) : D.below u w := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact ⟨i+j,by rw [iterate_add_apply,hj,hi]⟩

theorem below_depth {u v : V} (h : D.below u v) : D.d u ≤ D.d v := by
  obtain ⟨n,hn⟩ := h
  rw [← hn,D.iter_depth]
  omega

theorem below_eq_of_depth {u v : V} (h : D.below u v) (hd : D.d u = D.d v) : u = v := by
  obtain ⟨n,hn⟩ := h
  have ht := D.iter_depth n v
  rw [hn,hd] at ht
  by_cases hpos : D.d v = 0
  · exact (D.zero_root _ (hd.trans hpos)).trans (D.zero_root _ hpos).symm
  · have hz : n = 0 := by omega
    subst n
    exact hn.symm

theorem root_below (v : V) : D.below D.root v := ⟨D.d v,D.iter_root v⟩

theorem below_comparable {u v w : V} (hu : D.below u w) (hv : D.below v w) :
    D.below u v ∨ D.below v u := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  have cmp (k l : ℕ) (hkl : k ≤ l) : D.p^[l-k] (D.p^[k] w) = D.p^[l] w := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hkl]
  by_cases h : j ≤ i
  · exact Or.inl ⟨i-j,by rw [← hj,cmp _ _ h,hi]⟩
  · exact Or.inr ⟨j-i,by rw [← hi,cmp _ _ (le_of_not_ge h),hj]⟩

theorem parent_below (v : V) : D.below (D.p v) v := ⟨1,rfl⟩

theorem below_parent {u v : V} (hd : D.below u v) (hn : u ≠ v) :
    D.below u (D.p v) := by
  obtain ⟨n,hn'⟩ := hd
  cases n with
  | zero => exact (hn hn'.symm).elim
  | succ n => exact ⟨n,hn'⟩

def order : PartialOrder V where
  le := D.below
  le_refl := D.below_refl
  le_trans _ _ _ := D.below_trans
  le_antisymm _ _ h k := D.below_eq_of_depth h (le_antisymm (D.below_depth h) (D.below_depth k))

/-- A true least common ancestor in the depth-monotone parent order:
among common ancestors choose one of maximal depth. Its defining
property, not its numerical choice implementation, is used by bags. -/
theorem exists_lca [Finite V] (u v : V) :
    ∃ z, D.below z u ∧ D.below z v ∧ ∀ y, D.below y u → D.below y v → D.below y z := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  let S : Finset V := Finset.univ.filter (fun z => D.below z u ∧ D.below z v)
  have hmem (z : V) : z ∈ S ↔ D.below z u ∧ D.below z v := by simp [S]
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image S D.d
    ⟨D.root,(hmem _).2 ⟨D.root_below _,D.root_below _⟩⟩
  have hz' := (hmem _).1 hz
  refine ⟨z,hz'.1,hz'.2,?_⟩
  intro y hyu hyv
  rcases D.below_comparable hyu hz'.1 with h | h
  · exact h
  · have eq := D.below_eq_of_depth h (le_antisymm (D.below_depth h) (hm _ ((hmem _).2 ⟨hyu,hyv⟩)))
    rw [eq]
    exact D.below_refl _

end ParentDepth
end Q23.Repair
#print axioms Q23.Repair.ParentDepth.exists_lca
