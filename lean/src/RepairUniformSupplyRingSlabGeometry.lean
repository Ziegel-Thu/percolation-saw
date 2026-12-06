import RepairUniformSupplyShellSlabs

open Set
namespace Q23.Repair

/-- The actual rectangular side slabs separating the ray computation from
local irregularities of the circles and crossings. -/
def UniformSupplySouth (x : Plane) (R eps : ℝ) (p : Plane) : Prop := p.2 ≤ x.2 - R + eps
def UniformSupplyEast (x : Plane) (R eps : ℝ) (p : Plane) : Prop := x.1 + R - eps ≤ p.1
def UniformSupplyNorth (x : Plane) (R eps : ℝ) (p : Plane) : Prop := x.2 + R - eps ≤ p.2
def UniformSupplyWest (x : Plane) (R eps : ℝ) (p : Plane) : Prop := p.1 ≤ x.1 - R + eps

private theorem uniformSupplySite_coords (L : ℕ) (x u : Vertex) :
    endpointVertexPoint (uniformSupplySite L x u) =
      ((x.1:ℝ)+20*(L:ℝ)*(u.1:ℝ),(x.2:ℝ)+20*(L:ℝ)*(u.2:ℝ)) := by
  simp [endpointVertexPoint,uniformSupplySite]

/-- Wrap the quantitative coordinate estimates for one coherent square
without assuming any side-contact or winding conclusion. -/
structure UniformSupplyRingSlabs {ω x L V r}
    {M : UniformSupplyPortNetwork ω x L V}
    {v : Fin (8*r) → V} {hn : 3 ≤ 8*r} (F : UniformSupplyCyclePieces M v hn) where
  local_box : ∀ i, endpointWalkTrace (F.localPath i) ⊆
    geometricBox (endpointVertexPoint x) (20*(L:ℝ)*r+2*L)
  corridor_box : ∀ i, endpointWalkTrace (F.corridorPath i) ⊆
    geometricBox (endpointVertexPoint x) (20*(L:ℝ)*r+2*L)
  local_side : ∀ i p, p ∈ endpointWalkTrace (F.localPath i) →
    let z := endpointVertexPoint x
    let R : ℝ := 20*(L:ℝ)*r
    let eps : ℝ := 2*(L:ℝ)
    (i.val < 2*r → UniformSupplySouth z R eps p) ∧
    (2*r ≤ i.val → i.val ≤ 4*r → UniformSupplyEast z R eps p) ∧
    (4*r < i.val → i.val < 6*r → UniformSupplyNorth z R eps p) ∧
    (6*r ≤ i.val → UniformSupplyWest z R eps p)
  corridor_side : ∀ i p, p ∈ endpointWalkTrace (F.corridorPath i) →
    let z := endpointVertexPoint x
    let R : ℝ := 20*(L:ℝ)*r
    let eps : ℝ := 2*(L:ℝ)
    (i.val < 2*r → UniformSupplySouth z R eps p) ∧
    (2*r ≤ i.val → i.val < 4*r → UniformSupplyEast z R eps p) ∧
    (4*r ≤ i.val → i.val < 6*r → UniformSupplyNorth z R eps p) ∧
    (6*r ≤ i.val → UniformSupplyWest z R eps p)

theorem UniformSupplyCyclePieces.ring_slabs {ω x L V r}
    {M : UniformSupplyPortNetwork ω x L V}
    {v : Fin (8*r) → V} {hn : 3 ≤ 8*r} (F : UniformSupplyCyclePieces M v hn)
    (hL : 1 ≤ L) (hr : 0 < r)
    (hv : ∀ i, (v i).val = uniformSupplyCoarseRing r i) :
    UniformSupplyRingSlabs F := by
  let z := endpointVertexPoint x
  let B : ℝ := 20*(L:ℝ)
  let xc (i : Fin (8*r)) : Plane := endpointVertexPoint (uniformSupplySite L x (v i).val)
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hcoord (i : Fin (8*r)) :
      xc i = (z.1+B*((uniformSupplyCoarseRing r i).1:ℤ),z.2+B*((uniformSupplyCoarseRing r i).2:ℤ)) := by
    rw [show xc i = _ from uniformSupplySite_coords L x (v i).val, hv]
    rfl
  have hcoord1 (i : Fin (8*r)) : (xc i).1 =
      z.1+B*((uniformSupplyCoarseRing r i).1:ℤ) := congrArg Prod.fst (hcoord i)
  have hcoord2 (i : Fin (8*r)) : (xc i).2 =
      z.2+B*((uniformSupplyCoarseRing r i).2:ℤ) := congrArg Prod.snd (hcoord i)
  have hbnd (i : Fin (8*r)) :
      (z.1-B*r ≤ (xc i).1 ∧ (xc i).1 ≤ z.1+B*r) ∧
      (z.2-B*r ≤ (xc i).2 ∧ (xc i).2 ≤ z.2+B*r) := by
    have h := uniformSupplyCoarseRing_bounds r i
    dsimp only at h
    have h₁ : -(r:ℝ) ≤ ((uniformSupplyCoarseRing r i).1:ℝ) := by exact_mod_cast h.1.1
    have h₂ : ((uniformSupplyCoarseRing r i).1:ℝ) ≤ (r:ℝ) := by exact_mod_cast h.1.2
    have h₃ : -(r:ℝ) ≤ ((uniformSupplyCoarseRing r i).2:ℝ) := by exact_mod_cast h.2.1.1
    have h₄ : ((uniformSupplyCoarseRing r i).2:ℝ) ≤ (r:ℝ) := by exact_mod_cast h.2.1.2
    rw [hcoord1,hcoord2]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith only [mul_le_mul_of_nonneg_left h₁ hb,mul_le_mul_of_nonneg_left h₂ hb,
        mul_le_mul_of_nonneg_left h₃ hb,mul_le_mul_of_nonneg_left h₄ hb,B]
  have hloc (i : Fin (8*r)) (p : Plane) (hp : p ∈ endpointWalkTrace (F.localPath i)) :
      (-(2*(L:ℝ)) ≤ p.1-(xc i).1 ∧ p.1-(xc i).1 ≤ 2*(L:ℝ)) ∧
      (-(2*(L:ℝ)) ≤ p.2-(xc i).2 ∧ p.2-(xc i).2 ≤ 2*(L:ℝ)) := by
    have h := (M.circle (v i)).outer (F.local_trace i hp)
    exact ⟨abs_le.mp h.1,abs_le.mp h.2⟩
  have hcor (i : Fin (8*r)) (p : Plane) (hp : p ∈ endpointWalkTrace (F.corridorPath i)) :=
    (F.step i).corridor_coordinate_bounds M hL (by rwa [← F.corridor_trace i])
  refine ⟨?_,?_,?_,?_⟩
  · intro i p hp
    have h := hloc i p hp
    have h' := hbnd i
    change |p.1-z.1| ≤ B*r+2*L ∧ |p.2-z.2| ≤ B*r+2*L
    exact ⟨abs_le.mpr ⟨by linarith [h.1.1,h'.1.1],by linarith [h.1.2,h'.1.2]⟩,
      abs_le.mpr ⟨by linarith [h.2.1,h'.2.1],by linarith [h.2.2,h'.2.2]⟩⟩
  · intro i p hp
    let j := cycleNext (8*r) (by omega) i
    have h := hcor i p hp
    have h' := hbnd i
    have h'' := hbnd j
    change (min (xc i).1 (xc j).1 - _ ≤ p.1 ∧ p.1 ≤ max (xc i).1 (xc j).1 + _) ∧
      (min (xc i).2 (xc j).2 - _ ≤ p.2 ∧ p.2 ≤ max (xc i).2 (xc j).2 + _) at h
    have h₁ := le_min h'.1.1 h''.1.1
    have h₂ := max_le h'.1.2 h''.1.2
    have h₃ := le_min h'.2.1 h''.2.1
    have h₄ := max_le h'.2.2 h''.2.2
    change |p.1-z.1| ≤ B*r+2*L ∧ |p.2-z.2| ≤ B*r+2*L
    exact ⟨abs_le.mpr ⟨by linarith [h.1.1,h₁],by linarith [h.1.2,h₂]⟩,
      abs_le.mpr ⟨by linarith [h.2.1,h₃],by linarith [h.2.2,h₄]⟩⟩
  · intro i p hp
    have h := hloc i p hp
    have hs := uniformSupply_coarseRing_site_side r i
    dsimp only at hs
    refine ⟨?_,?_,?_,?_⟩
    · intro hi
      have he := hs.1 hi
      have h₂ := h.2.2
      rw [hcoord2,he,Int.cast_neg,Int.cast_natCast,mul_neg] at h₂
      change p.2 ≤ z.2-B*r+2*L
      linarith
    · intro hi hj
      have he := hs.2.1 hi hj
      have h₁ := h.1.1
      rw [hcoord1,he,Int.cast_natCast] at h₁
      change z.1+B*r-2*L ≤ p.1
      linarith
    · intro hi hj
      have he := hs.2.2.1 hi hj
      have h₂ := h.2.1
      rw [hcoord2,he,Int.cast_natCast] at h₂
      change z.2+B*r-2*L ≤ p.2
      linarith
    · intro hi
      have he := hs.2.2.2 hi
      have h₁ := h.1.2
      rw [hcoord1,he,Int.cast_neg,Int.cast_natCast,mul_neg] at h₁
      change p.1 ≤ z.1-B*r+2*L
      linarith
  · intro i p hp
    let j := cycleNext (8*r) (by omega) i
    have h := hcor i p hp
    change (min (xc i).1 (xc j).1 - _ ≤ p.1 ∧ p.1 ≤ max (xc i).1 (xc j).1 + _) ∧
      (min (xc i).2 (xc j).2 - _ ≤ p.2 ∧ p.2 ≤ max (xc i).2 (xc j).2 + _) at h
    have hs := uniformSupply_coarseRing_step_side r hr i
    dsimp only at hs
    refine ⟨?_,?_,?_,?_⟩
    · intro hi
      obtain ⟨h1,h2⟩ := hs.1 hi
      change (uniformSupplyCoarseRing r j).2 = -(r:ℤ) at h2
      have h₂ := h.2.2
      rw [hcoord2 i,hcoord2 j,h1,h2,Int.cast_neg,Int.cast_natCast,mul_neg,max_self] at h₂
      exact h₂
    · intro hi hj
      obtain ⟨h1,h2⟩ := hs.2.1 hi hj
      change (uniformSupplyCoarseRing r j).1 = (r:ℤ) at h2
      have h₁ := h.1.1
      rw [hcoord1 i,hcoord1 j,h1,h2,Int.cast_natCast,min_self] at h₁
      exact h₁
    · intro hi hj
      obtain ⟨h1,h2⟩ := hs.2.2.1 hi hj
      change (uniformSupplyCoarseRing r j).2 = (r:ℤ) at h2
      have h₂ := h.2.1
      rw [hcoord2 i,hcoord2 j,h1,h2,Int.cast_natCast,min_self] at h₂
      exact h₂
    · intro hi
      obtain ⟨h1,h2⟩ := hs.2.2.2 hi
      change (uniformSupplyCoarseRing r j).1 = -(r:ℤ) at h2
      have h₁ := h.1.2
      rw [hcoord1 i,hcoord1 j,h1,h2,Int.cast_neg,Int.cast_natCast,mul_neg,max_self] at h₁
      exact h₁

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyCyclePieces.ring_slabs
