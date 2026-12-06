import RepairDualCoverEvenInventory

open Set
namespace Q23.RepairPercolation

private theorem ray_active_iff (S : Finset Vertex) (k : ℤ) :
    (true,(k,-1)) ∈ coverFrontierFinset S ↔
      ¬ ((k,0) ∈ S ↔ (k+1,0) ∈ S) := by
  rw [mem_coverFrontierFinset]
  simp [coverFrontier,coverPrimalSrc,coverPrimalDst]

private theorem ray_telescopes (S : Finset Vertex) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      if (true,((k : ℤ),-1)) ∈ coverFrontierFinset S then (1 : ZMod 2) else 0) =
      (if ((0,0) : Vertex) ∈ S then 1 else 0) +
        (if (((n : ℤ),0) : Vertex) ∈ S then 1 else 0) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero]
    by_cases h : ((0,0) : Vertex) ∈ S <;> simp [h] <;> decide
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [ray_active_iff]
    push_cast
    by_cases h₀ : ((0,0) : Vertex) ∈ S <;> by_cases h₁ : (((n : ℤ),0) : Vertex) ∈ S <;>
      by_cases h₂ : (((n : ℤ)+1,0) : Vertex) ∈ S <;>
      simp [h₀,h₁,h₂] <;> decide

theorem positive_cover_ray_odd (S : Finset Vertex) (horig : ((0,0) : Vertex) ∈ S) :
    Odd (((coverFrontierFinset S).filter fun e =>
      e.1 = true ∧ e.2.2 = -1 ∧ 0 ≤ e.2.1).card) := by
  classical
  let N := (S.sup (fun x => x.1.natAbs)) + 1
  have notfar (k : ℕ) (hk : N ≤ k) : (((k : ℤ),0) : Vertex) ∉ S := by
    intro h
    have bound := Finset.le_sup (f := fun x : Vertex => x.1.natAbs) h
    simp only [Int.natAbs_natCast] at bound
    change S.sup (fun x => x.1.natAbs)+1 ≤ k at hk
    omega
  let g (k : ℕ) : CoverDualBond := (true,((k : ℤ),-1))
  have gin : Function.Injective g := by
    intro x y h
    have he : (x : ℤ) = (y : ℤ) := congrArg (fun e : CoverDualBond => e.2.1) h
    omega
  let U := (Finset.range N).filter (fun k => g k ∈ coverFrontierFinset S)
  have eq : ((coverFrontierFinset S).filter fun e =>
      e.1 = true ∧ e.2.2 = -1 ∧ 0 ≤ e.2.1) = U.image g := by
    ext e
    constructor
    · intro h
      obtain ⟨hm,h₁,h₂,h₃⟩ := Finset.mem_filter.mp h
      rcases e with ⟨b,x,y⟩
      dsimp only at h₁ h₂ h₃
      subst b; subst y
      let k := x.toNat
      have hk : (k : ℤ) = x := Int.toNat_of_nonneg h₃
      have hg : g k = (true,(x,-1)) := by simp [g,hk]
      have lt : k < N := by
        by_contra! hn
        apply (ray_active_iff S x).mp hm
        have h₄ := notfar k hn
        have h₅ := notfar (k+1) (by omega)
        rw [hk] at h₄
        push_cast at h₅
        rw [hk] at h₅
        exact iff_of_false h₄ h₅
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr lt,hg.symm ▸ hm⟩,hg⟩
    · rintro he
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2,rfl,rfl,Int.natCast_nonneg _⟩
  rw [eq,Finset.card_image_of_injective _ gin]
  have hcast : (U.card : ZMod 2) = 1 := by
    have ht := ray_telescopes S N
    simp only [horig,if_true,notfar N le_rfl,if_false,add_zero] at ht
    simpa only [U,g,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_one,mul_one]
      using ht
  apply Nat.not_even_iff_odd.mp
  intro he
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp he)
  exact zero_ne_one ((show (U.card : ZMod 2) = 0 from hz).symm.trans hcast)

theorem cover_ray_column_bounds (S : Finset Vertex) (L : ℕ) (hS : CoverContainsBox S L)
    (k : ℤ) (h : (true,(k,-1)) ∈ coverFrontierFinset S) :
    (L : ℤ) ≤ k ∨ k < -(L : ℤ) := by
  by_contra! hh
  have inside (j : ℤ) (h₁ : -(L : ℤ) ≤ j) (h₂ : j ≤ (L : ℤ)) :
      (j,0) ∈ S := by
    apply hS
    simp only [box,Set.mem_setOf_eq,Int.cast_zero,sub_zero,abs_zero]
    exact ⟨abs_le.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,by positivity⟩
  have hx := inside k hh.2 (by omega)
  have hy := inside (k+1) (by omega) (by omega)
  exact (ray_active_iff S k).mp h (iff_of_true hx hy)

theorem actual_cover_boundary_inventory : CoverBoundaryInventory := by
  intro S L hS
  have horig : ((0,0) : Vertex) ∈ S := by
    apply hS
    simp [box]
  exact ⟨coverFrontierFinset S,mem_coverFrontierFinset S,
    finite_cover_frontier_cross_cut_even S,positive_cover_ray_odd S horig,
    cover_ray_column_bounds S L hS⟩

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.actual_cover_boundary_inventory
