import RepairCombingCutTwoRootBFS

namespace Q23.Repair
open Function SimpleGraph

section
variable {V : Type*} {H : SimpleGraph V} (hc : H.Connected) (a b : V)

local notation "p" => twoRootParent hc a b
local notation "δ" => twoRootDistance H a b

theorem twoRootParent_height (v : V) : δ (p v) = δ v - 1 := by
  rcases twoRootParent_spec hc a b v with ⟨hz,hp⟩ | ⟨_,hp⟩
  · rw [hp,hz]
  · omega

theorem twoRootParent_iterate_height (n : ℕ) (v : V) : δ (p^[n] v) = δ v - n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply,ih,twoRootParent_height]
    omega

theorem twoRootParent_iterate_cap (v : V) : p^[δ v] v = a ∨ p^[δ v] v = b := by
  apply (twoRootDistance_zero_iff hc a b _).mp
  rw [twoRootParent_iterate_height]
  exact Nat.sub_self _

noncomputable def twoRootChain (v : V) : Finset V := by
  classical
  exact (Finset.range (δ v+1)).image (fun n => p^[n] v)

theorem twoRootChain_mem_iff {u v : V} :
    u ∈ twoRootChain hc a b v ↔ ∃ n ≤ δ v, p^[n] v = u := by
  classical
  simp only [twoRootChain,Finset.mem_image,Finset.mem_range,Nat.lt_succ_iff]

theorem twoRootChain_card_le (v : V) : (twoRootChain hc a b v).card ≤ δ v+1 := by
  classical
  unfold twoRootChain
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem twoRootChain_self (v : V) : v ∈ twoRootChain hc a b v := by
  exact (twoRootChain_mem_iff hc a b).2 ⟨0,Nat.zero_le _,rfl⟩

theorem twoRootChain_trans {u v w : V} (huv : u ∈ twoRootChain hc a b v)
    (hvw : v ∈ twoRootChain hc a b w) : u ∈ twoRootChain hc a b w := by
  obtain ⟨i,hi,hei⟩ := (twoRootChain_mem_iff hc a b).1 huv
  obtain ⟨j,hj,hej⟩ := (twoRootChain_mem_iff hc a b).1 hvw
  have hd := twoRootParent_iterate_height hc a b j w
  rw [hej] at hd
  refine (twoRootChain_mem_iff hc a b).2 ⟨i+j,by omega,?_⟩
  rw [iterate_add_apply,hej,hei]

end
end Q23.Repair
#print axioms Q23.Repair.twoRootParent_iterate_cap
#print axioms Q23.Repair.twoRootChain_trans
#print axioms Q23.Repair.twoRootChain_card_le
