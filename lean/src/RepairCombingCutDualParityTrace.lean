import RepairCombingCutPlaneWalkDirection

open Set SimpleGraph Schoenflies
namespace Q23.Repair

/-- An actual isolated crossing is registered by the parity difference
between two face sample points whenever they access its two local sides
within the complement. The access requirement can be met at arbitrarily
small scale, so the selected side clocks work with the true polygon. -/
theorem frontierParity_flip_of_face_access
    {dir a b p z w : Plane} {L₁ L₂ : List Piece}
    (hd : Plane.IsDirection dir)
    (hlev : ∀ Q ∈ L₁ ++ (a,b) :: L₂, hgt dir Q.1 ≠ hgt dir Q.2)
    (hC : IsClosedChain (L₁ ++ (a,b) :: L₂))
    (hp : p ∈ openSegment ℝ a b) (h₁ : p ∉ cover L₁) (h₂ : p ∉ cover L₂)
    (haccess : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ S T : Set Plane,
      IsPreconnected S ∧ IsPreconnected T ∧
      S ⊆ (cover (L₁ ++ (a,b) :: L₂))ᶜ ∧ T ⊆ (cover (L₁ ++ (a,b) :: L₂))ᶜ ∧
      z ∈ S ∧ p-t • dir ∈ S ∧ w ∈ T ∧ p+t • dir ∈ T) :
    parity dir (L₁ ++ (a,b) :: L₂) z + parity dir (L₁ ++ (a,b) :: L₂) w = 1 := by
  obtain ⟨δ,hδ,flip⟩ := parity_flip hd hlev hp h₁ h₂
  obtain ⟨t,ht,htδ,S,T,hS,hT,hSC,hTC,hz,hpS,hw,hpT⟩ := haccess δ hδ
  have eqz := parity_eq_of_isPreconnected hd hlev hC hS (fun _ h => hSC h) hz hpS
  have eqw := parity_eq_of_isPreconnected hd hlev hC hT (fun _ h => hTC h) hw hpT
  rw [eqz,eqw,(flip t ht htδ).2.2]
  rw [add_right_comm,add_self_zmod_two,zero_add]

/-- Summing actual or geometric transitions along a dual walk leaves
only the endpoint labels. This applies whether the dual walk crosses
a frontier once, many times, or uses a non-frontier face adjacency. -/
theorem frontierWalkParity_of_vertex_potential {F : Type*} {H : SimpleGraph F}
    (p : F → ZMod 2) (label : F → F → ZMod 2)
    (hlabel : ∀ ⦃x y⦄, H.Adj x y → label x y = p x + p y)
    {x y : F} (w : H.Walk x y) :
    frontierWalkParity label w = p x + p y := by
  induction w with
  | nil => rw [frontierWalkParity,add_self_zmod_two]
  | @cons u v z e t ih =>
    rw [frontierWalkParity,hlabel e,ih]
    calc
      (p u + p v) + (p v + p z) = (p u + (p v + p v)) + p z := by ac_rfl
      _ = p u + p z := by rw [add_self_zmod_two,add_zero]

end Q23.Repair
#print axioms Q23.Repair.frontierParity_flip_of_face_access
#print axioms Q23.Repair.frontierWalkParity_of_vertex_potential
