import RepairPlane
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Q23.Repair
open Set

section
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Integer conservation on the actual finite directed edge-ID support. -/
def DirectedBalanced (src dst : E → V) (s : Finset E) : Prop :=
  ∀ v, (∑ e ∈ s, if src e = v then (1:ℤ) else 0) =
    ∑ e ∈ s, if dst e = v then (1:ℤ) else 0

/-- A genuine simple directed cycle with distinct source vertices. -/
structure SimpleDirectedCycle (src dst : E → V) (s : Finset E) where
  length : ℕ
  positive : 0 < length
  edge : Fin length → E
  mem_support : ∀ i, edge i ∈ s
  vertex_injective : Function.Injective (src ∘ edge)
  joins : ∀ i, dst (edge i) = src (edge (finRotate length i))

omit [DecidableEq V] [DecidableEq E] in
theorem SimpleDirectedCycle.edge_injective
    {src dst : E → V} {s : Finset E} (C : SimpleDirectedCycle src dst s) :
    Function.Injective C.edge := fun _ _ h => C.vertex_injective (congrArg src h)

theorem finRotate_val_if_last (n : ℕ) (i : Fin n) :
    (finRotate n i).val = if i.val+1 = n then 0 else i.val+1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · subst i
      simp
    · have hi : i.val+1 ≠ n+1 := fun he => h (Fin.ext (by simp; omega))
      rw [if_neg h,if_neg hi]

omit [DecidableEq E] in
theorem directedCycle_exists_of_balanced (src dst : E → V) (s : Finset E)
    (hs : s.Nonempty) (hb : DirectedBalanced src dst s) :
    Nonempty (SimpleDirectedCycle src dst s) := by
  classical
  obtain ⟨e₀,he₀⟩ := hs
  have next (e : ↑s) : ∃ f : ↑s, src f.val = dst e.val := by
    have hpos : 0 < ∑ a ∈ s, if dst a = dst e.val then (1:ℤ) else 0 := by
      calc
        0 < (if dst e.val = dst e.val then (1:ℤ) else 0) := by simp
        _ ≤ _ := Finset.single_le_sum (f:=fun a => if dst a = dst e.val then (1:ℤ) else 0)
          (fun a _ => by split <;> norm_num) e.property
    rw [← hb (dst e.val)] at hpos
    by_contra! h
    have hz : (∑ a ∈ s, if src a = dst e.val then (1:ℤ) else 0) = 0 :=
      Finset.sum_eq_zero (fun a ha => if_neg (h ⟨a,ha⟩))
    rw [hz] at hpos
    exact (lt_irrefl _ hpos)
  let F : ↑s → ↑s := fun e => Classical.choose (next e)
  have hF (e : ↑s) : src (F e).val = dst e.val := Classical.choose_spec (next e)
  let g : ℕ → ↑s := fun n => F^[n] ⟨e₀,he₀⟩
  let tv : ℕ → V := fun n => src (g n).val
  have hStep (n : ℕ) : dst (g n).val = tv (n+1) := by
    change dst (g n).val = src (g (n+1)).val
    simp only [g,Function.iterate_succ_apply']
    exact (hF _).symm
  have hrepeat : ∃ n : ℕ, 0 < n ∧ ∃ a, tv a = tv (a+n) := by
    by_contra! hn
    have hinj : Function.Injective tv := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h|h
      · apply hn (j-i) (by omega) i
        rwa [show i+(j-i)=j by omega]
      · apply hn (i-j) (by omega) j
        rw [show j+(i-j)=i by omega]
        exact hij.symm
    have hi : Function.Injective g := fun _ _ h => hinj (congrArg (fun e : ↑s => src e.val) h)
    letI : Finite ℕ := Finite.of_injective g hi
    exact not_finite ℕ
  let n := Nat.find hrepeat
  obtain ⟨hn,a,ha⟩ := Nat.find_spec hrepeat
  have hmin (k : ℕ) (hk : 0 < k) (i : ℕ) (he : tv i = tv (i+k)) : n ≤ k :=
    Nat.find_min' hrepeat ⟨hk,i,he⟩
  let ce : Fin n → E := fun i => (g (a+i.val)).val
  refine ⟨⟨n,hn,ce,fun i => (g (a+i.val)).property,?_,?_⟩⟩
  · intro i j h
    change tv (a+i.val) = tv (a+j.val) at h
    apply Fin.ext
    by_contra hne
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_or_gt_of_ne hne with hij|hij
    · have hle := hmin (j.val-i.val) (by omega) (a+i.val) (by
        rwa [show a+i.val+(j.val-i.val)=a+j.val by omega])
      omega
    · have hle := hmin (i.val-j.val) (by omega) (a+j.val) (by
        rw [show a+j.val+(i.val-j.val)=a+i.val by omega]
        exact h.symm)
      omega
  · intro i
    change dst (g (a+i.val)).val = tv (a+(finRotate n i).val)
    rw [hStep]
    rw [finRotate_val_if_last]
    by_cases hi : i.val+1 = n
    · rw [if_pos hi,add_zero,add_assoc,hi]
      exact ha.symm
    · rw [if_neg hi,add_assoc]

theorem SimpleDirectedCycle.support_balanced {src dst : E → V} {s : Finset E}
    (C : SimpleDirectedCycle src dst s) : DirectedBalanced src dst (Finset.univ.image C.edge) := by
  classical
  intro v
  rw [Finset.sum_image (fun i _ j _ h => C.edge_injective h),
    Finset.sum_image (fun i _ j _ h => C.edge_injective h)]
  simp_rw [C.joins]
  exact (Equiv.sum_comp (finRotate C.length) (fun i => if src (C.edge i) = v then (1:ℤ) else 0)).symm

/-- A positive linear statistic of integral balanced directed support is
positive on at least one simple directed cycle of that same support. -/
theorem directedCycle_positive_of_balanced (src dst : E → V) (s : Finset E)
    (weight : E → ℤ) (hb : DirectedBalanced src dst s)
    (hp : 0 < ∑ e ∈ s, weight e) :
    ∃ C : SimpleDirectedCycle src dst s, 0 < ∑ i, weight (C.edge i) := by
  classical
  let P : ℕ → Prop := fun n => ∃ F : Finset E, F ⊆ s ∧ F.card = n ∧
    DirectedBalanced src dst F ∧ 0 < ∑ e ∈ F, weight e
  let n := Nat.find (show ∃ n, P n from ⟨s.card,s,subset_rfl,rfl,hb,hp⟩)
  obtain ⟨F,hFs,hFc,hFb,hFp⟩ := Nat.find_spec (show ∃ n, P n from ⟨s.card,s,subset_rfl,rfl,hb,hp⟩)
  have hFne : F.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hFp
    exact lt_irrefl _ hFp
  obtain ⟨C⟩ := directedCycle_exists_of_balanced src dst F hFne hFb
  let A := Finset.univ.image C.edge
  have hAF : A ⊆ F := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact C.mem_support i
  have hAne : A.Nonempty := ⟨C.edge ⟨0,C.positive⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have hAs : ∑ e ∈ A, weight e = ∑ i, weight (C.edge i) :=
    Finset.sum_image (fun i _ j _ h => C.edge_injective h)
  have hpos : 0 < ∑ i, weight (C.edge i) := by
    by_contra! h
    let R := F \ A
    have hr : R.card < n := by
      have hFc' : F.card = n := hFc
      rw [← hFc',Finset.card_sdiff_of_subset hAF]
      have hp := Finset.card_pos.mpr hAne
      have hle := Finset.card_le_card hAF
      omega
    have hRb : DirectedBalanced src dst R := by
      intro v
      have h₁ := Finset.sum_sdiff hAF (f:=fun e => if src e = v then (1:ℤ) else 0)
      have h₂ := Finset.sum_sdiff hAF (f:=fun e => if dst e = v then (1:ℤ) else 0)
      have ha := C.support_balanced v
      have hf := hFb v
      change (∑ e ∈ F \ A, _) = _
      linarith
    have hRp : 0 < ∑ e ∈ R, weight e := by
      have h' := Finset.sum_sdiff hAF (f:=weight)
      linarith
    exact (Nat.not_le_of_lt hr) (Nat.find_min' _ ⟨R,(Finset.sdiff_subset.trans hFs),rfl,hRb,hRp⟩)
  exact ⟨⟨C.length,C.positive,C.edge,fun i => hFs (C.mem_support i),
    C.vertex_injective,C.joins⟩,hpos⟩

/-- An odd linear statistic of balanced directed support is odd on
at least one simple directed cycle of the same support. -/
theorem directedCycle_odd_of_balanced (src dst : E → V) (s : Finset E)
    (weight : E → ℤ) (hb : DirectedBalanced src dst s)
    (hp : Odd (∑ e ∈ s, weight e)) :
    ∃ C : SimpleDirectedCycle src dst s, Odd (∑ i, weight (C.edge i)) := by
  classical
  let P : ℕ → Prop := fun n => ∃ F : Finset E, F ⊆ s ∧ F.card = n ∧
    DirectedBalanced src dst F ∧ Odd (∑ e ∈ F, weight e)
  let n := Nat.find (show ∃ n, P n from ⟨s.card,s,subset_rfl,rfl,hb,hp⟩)
  obtain ⟨F,hFs,hFc,hFb,hFp⟩ := Nat.find_spec (show ∃ n, P n from ⟨s.card,s,subset_rfl,rfl,hb,hp⟩)
  have hFne : F.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hFp
    norm_num at hFp
  obtain ⟨C⟩ := directedCycle_exists_of_balanced src dst F hFne hFb
  let A := Finset.univ.image C.edge
  have hAF : A ⊆ F := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact C.mem_support i
  have hAne : A.Nonempty := ⟨C.edge ⟨0,C.positive⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have hAs : ∑ e ∈ A, weight e = ∑ i, weight (C.edge i) :=
    Finset.sum_image (fun i _ j _ h => C.edge_injective h)
  have hpos : Odd (∑ i, weight (C.edge i)) := by
    by_contra! h
    let R := F \ A
    have hr : R.card < n := by
      have hFc' : F.card = n := hFc
      rw [← hFc',Finset.card_sdiff_of_subset hAF]
      have hp := Finset.card_pos.mpr hAne
      have hle := Finset.card_le_card hAF
      omega
    have hRb : DirectedBalanced src dst R := by
      intro v
      have h₁ := Finset.sum_sdiff hAF (f:=fun e => if src e = v then (1:ℤ) else 0)
      have h₂ := Finset.sum_sdiff hAF (f:=fun e => if dst e = v then (1:ℤ) else 0)
      have ha := C.support_balanced v
      have hf := hFb v
      change (∑ e ∈ F \ A, _) = _
      linarith
    have hRp : Odd (∑ e ∈ R, weight e) := by
      have h' := Finset.sum_sdiff hAF (f:=weight)
      have haEven : Even (∑ e ∈ A, weight e) := Int.not_odd_iff_even.mp (hAs.symm ▸ h)
      have Eq : (∑ e ∈ R, weight e) = (∑ e ∈ F, weight e) - (∑ e ∈ A, weight e) := by
        linarith
      exact Eq.symm ▸ hFp.sub_even haEven
    exact (Nat.not_le_of_lt hr) (Nat.find_min' _ ⟨R,(Finset.sdiff_subset.trans hFs),rfl,hRb,hRp⟩)
  exact ⟨⟨C.length,C.positive,C.edge,fun i => hFs (C.mem_support i),
    C.vertex_injective,C.joins⟩,hpos⟩


end

#print axioms directedCycle_exists_of_balanced
#print axioms SimpleDirectedCycle.support_balanced
#print axioms directedCycle_positive_of_balanced
#print axioms directedCycle_odd_of_balanced
end Q23.Repair
