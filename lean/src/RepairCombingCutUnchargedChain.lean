import RepairCombingCutTwoRootChains
import Mathlib.Data.Finset.Card

open Set SimpleGraph
namespace Q23.Repair
variable {U V : Type*} {H : SimpleGraph U} {K : SimpleGraph V}

theorem hom_dist_le_of_connected (f : H →g K) (h : H.Connected) (x y : U) :
    K.dist (f x) (f y) ≤ H.dist x y := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist x y
  exact (SimpleGraph.dist_le (p.map f)).trans_eq ((p.length_map f).trans hp)

theorem hom_twoRootDistance_le_of_connected (f : H →g K) (h : H.Connected) (a b x : U) :
    twoRootDistance K (f a) (f b) (f x) ≤ twoRootDistance H a b x :=
  min_le_min (hom_dist_le_of_connected f h x a) (hom_dist_le_of_connected f h x b)

theorem connected_of_adjacent_to_range (f : H →g K) (h : H.Connected)
    (attach : ∀ x ∉ Set.range f, ∃ u, K.Adj x (f u)) :
    K.Connected := by
  obtain ⟨a⟩ := h.nonempty
  apply K.connected_iff_exists_forall_reachable.mpr
  refine ⟨f a,fun x => ?_⟩
  have inside (u : U) : K.Reachable (f a) (f u) := by
    obtain ⟨p⟩ := h.preconnected a u
    exact ⟨p.map f⟩
  by_cases hx : x ∈ Set.range f
  · obtain ⟨u,rfl⟩ := hx
    exact inside u
  · obtain ⟨u,hu⟩ := attach x hx
    exact (inside u).trans hu.symm.reachable

theorem radius_of_adjacent_to_range (f : H →g K) (h : H.Connected)
    (a b : U) (D : ℕ) (radius : ∀ x, twoRootDistance H a b x ≤ D)
    (attach : ∀ x ∉ Set.range f, ∃ u, K.Adj x (f u)) :
    ∀ x, twoRootDistance K (f a) (f b) x ≤ D+1 := by
  intro x
  have inside (u : U) : twoRootDistance K (f a) (f b) (f u) ≤ D :=
    (hom_twoRootDistance_le_of_connected f h a b u).trans (radius u)
  by_cases hx : x ∈ Set.range f
  · obtain ⟨u,rfl⟩ := hx
    exact (inside u).trans (Nat.le_succ _)
  · obtain ⟨u,hu⟩ := attach x hx
    exact (adj_twoRootDistance (f a) (f b) hu).trans (Nat.succ_le_succ (inside u))

/-- The additional layer costs nothing after projection. For an old
vertex the chain length already meets the old bound. For a new
vertex its chain includes itself; it is among the discarded points.
No choice of parents or exact isometry of the old graph is needed. -/
theorem retained_twoRootChain_bound (f : H →g K) (h : H.Connected)
    (hc : K.Connected) (a b : U) (D : ℕ) (radius : ∀ x, twoRootDistance H a b x ≤ D)
    (attach : ∀ x ∉ Set.range f, ∃ u, K.Adj x (f u))
    (retain : V → Prop) [DecidablePred retain] (old : ∀ x, retain x → x ∈ Set.range f)
    (x : V) :
    ((twoRootChain hc (f a) (f b) x).filter retain).card ≤ D+1 := by
  classical
  let C := twoRootChain hc (f a) (f b) x
  have cb := twoRootChain_card_le hc (f a) (f b) x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨u,hu⟩ := hx
    have hd : twoRootDistance K (f a) (f b) x ≤ D :=
      hu ▸ (hom_twoRootDistance_le_of_connected f h a b u).trans (radius u)
    exact (Finset.card_filter_le C retain).trans (cb.trans (Nat.succ_le_succ hd))
  · have ex : x ∈ C := twoRootChain_self hc (f a) (f b) x
    have drop : C.filter retain ⊆ C.erase x := by
      intro y hy
      obtain ⟨hy,hr⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => hx (e ▸ old y hr),hy⟩
    have cd := Finset.card_le_card drop
    rw [Finset.card_erase_of_mem ex] at cd
    have rad := radius_of_adjacent_to_range f h a b D radius attach x
    change C.card ≤ _ at cb
    change (C.filter retain).card ≤ D+1
    omega

end Q23.Repair
#print axioms Q23.Repair.connected_of_adjacent_to_range
#print axioms Q23.Repair.retained_twoRootChain_bound
