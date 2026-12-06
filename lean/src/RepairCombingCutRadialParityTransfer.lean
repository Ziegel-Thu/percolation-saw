import RepairCombingCutRadialMarked
import RepairCombingCutFrontierChain
import RepairCombingCutDualParityTrace

open Set SimpleGraph Schoenflies
namespace Q23.Repair

/-- The frontier is a union of actual edge polylines. Its ray count
is the sum of the per-original-edge ray counts, with no multiplicity
loss at a common endpoint. -/
theorem frontier_parity_flatMap {E : Type*} (s : Finset E) (pieces : E → List Piece)
    (dir mark : Schoenflies.Plane) :
    parity dir (s.toList.flatMap pieces) mark = ∑ e ∈ s, parity dir (pieces e) mark := by
  unfold parity
  rw [sum_map_flatMap,Finset.sum_map_toList]

/-- A checked transition across a true dual edge: the two face samples
lie in the same complementary component, or they access opposite
sides of one actual segment and no other segment meets the crossing.
This is exact geometry of the supplied frontier, not an assumption on
its mod-2 count. -/
inductive FrontierDualStep (dir : Schoenflies.Plane) (L : List Piece)
    (z w : Schoenflies.Plane) : Bool → Prop where
  | same (S : Set Schoenflies.Plane) (hS : IsPreconnected S) (hsub : S ⊆ (cover L)ᶜ)
      (hz : z ∈ S) (hw : w ∈ S) : FrontierDualStep dir L z w false
  | crossing (L₁ L₂ : List Piece) (a b p : Schoenflies.Plane)
      (hL : L = L₁ ++ (a,b) :: L₂)
      (hp : p ∈ openSegment ℝ a b) (h₁ : p ∉ cover L₁) (h₂ : p ∉ cover L₂)
      (haccess : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
        ∃ S T : Set Schoenflies.Plane, IsPreconnected S ∧ IsPreconnected T ∧
          S ⊆ (cover L)ᶜ ∧ T ⊆ (cover L)ᶜ ∧
          z ∈ S ∧ p - t • dir ∈ S ∧ w ∈ T ∧ p + t • dir ∈ T) :
      FrontierDualStep dir L z w true
  | crossingReverse (L₁ L₂ : List Piece) (a b p : Schoenflies.Plane)
      (hL : L = L₁ ++ (a,b) :: L₂)
      (hp : p ∈ openSegment ℝ a b) (h₁ : p ∉ cover L₁) (h₂ : p ∉ cover L₂)
      (haccess : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
        ∃ S T : Set Schoenflies.Plane, IsPreconnected S ∧ IsPreconnected T ∧
          S ⊆ (cover L)ᶜ ∧ T ⊆ (cover L)ᶜ ∧
          w ∈ S ∧ p - t • dir ∈ S ∧ z ∈ T ∧ p + t • dir ∈ T) :
      FrontierDualStep dir L z w true

theorem FrontierDualStep.parity_eq
    {dir z w : Schoenflies.Plane} {L : List Piece} {b : Bool}
    (h : FrontierDualStep dir L z w b) (hd : Schoenflies.Plane.IsDirection dir)
    (hlev : ∀ p ∈ L, hgt dir p.1 ≠ hgt dir p.2) (hC : IsClosedChain L) :
    parity dir L z + parity dir L w = if b then 1 else 0 := by
  cases h with
  | same S hS hsub hZ hW =>
    rw [parity_eq_of_isPreconnected hd hlev hC hS (fun _ hs => hsub hs) hZ hW,
      add_self_zmod_two]
    rfl
  | crossing L₁ L₂ a b p he hp h₁ h₂ hacc =>
    subst L
    exact frontierParity_flip_of_face_access hd hlev hC hp h₁ h₂ hacc
  | crossingReverse L₁ L₂ a b p he hp h₁ h₂ hacc =>
    subst L
    rw [add_comm]
    exact frontierParity_flip_of_face_access hd hlev hC hp h₁ h₂ hacc

/-- If a dual walk starts below and ends above a radius threshold, the
genuine ray parity changes along it. Therefore the finite original
frontier carries an odd sum of the two marked ray labels. -/
theorem radialFrontier_odd_of_dual_access
    {F E : Type*} {H : SimpleGraph F} (s : Finset E) (pieces : E → List Piece)
    (sample : F → Schoenflies.Plane) (below : F → Bool) (dir : Schoenflies.Plane)
    (hd : Schoenflies.Plane.IsDirection dir)
    (hlev : ∀ p ∈ s.toList.flatMap pieces, hgt dir p.1 ≠ hgt dir p.2)
    (hC : IsClosedChain (s.toList.flatMap pieces))
    (steps : ∀ ⦃u v⦄, H.Adj u v →
      FrontierDualStep dir (s.toList.flatMap pieces) (sample u) (sample v)
        (decide (below u ≠ below v)))
    {u v : F} (w : H.Walk u v) (huv : below u ≠ below v) :
    (∑ e ∈ s, (parity dir (pieces e) (sample u) + parity dir (pieces e) (sample v))) ≠ 0 := by
  let label (x y : F) : ZMod 2 := if below x ≠ below y then 1 else 0
  let tag (x : F) : ZMod 2 := if below x then 1 else 0
  let ray (x : F) : ZMod 2 := parity dir (s.toList.flatMap pieces) (sample x)
  have hl₁ : ∀ ⦃u v⦄, H.Adj u v → label u v = tag u + tag v := by
    intro x y _
    cases hx : below x <;> cases hy : below y <;> simp [label,tag,hx,hy] <;> decide
  have hl₂ : ∀ ⦃u v⦄, H.Adj u v → label u v = ray u + ray v := by
    intro x y e
    have h := (steps e).parity_eq hd hlev hC
    simpa [label,ray] using h.symm
  have h₁ := frontierWalkParity_of_vertex_potential tag label hl₁ w
  have h₂ := frontierWalkParity_of_vertex_potential ray label hl₂ w
  have eq : ray u + ray v = tag u + tag v := h₂.symm.trans h₁
  rw [Finset.sum_add_distrib,← frontier_parity_flatMap,← frontier_parity_flatMap]
  change ray u + ray v ≠ 0
  rw [eq]
  cases hx : below u <;> cases hy : below v <;> simp_all [tag] <;> decide

end Q23.Repair
#print axioms Q23.Repair.radialFrontier_odd_of_dual_access
