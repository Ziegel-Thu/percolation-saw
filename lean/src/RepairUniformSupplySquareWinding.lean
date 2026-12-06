import RepairUniformSupplyRingSlabGeometry

open Set
namespace Q23.Repair

/-- Quantitative winding and filled shell bounds from the exact physical
east-side subwalk of the lifted square. No smoothness or site shape used. -/
theorem UniformSupplyRingSlabs.square_winding {ω x L V r}
    {M : UniformSupplyPortNetwork ω x L V}
    {v : Fin (8*r) → V} {hn : 3 ≤ 8*r} {F : UniformSupplyCyclePieces M v hn}
    (A : UniformSupplyRingSlabs F) (hL : 1 ≤ L) (hr : 0 < r)
    (C : EndpointLatticeCircle)
    (hC : C.disk.boundary = (⋃ i, endpointWalkTrace (F.localPath i)) ∪
        ⋃ i, endpointWalkTrace (F.corridorPath i))
    {s : Vertex} {n : ℕ} (P : SAW s n) (hs : s.2 ≤ x.2)
    (hf : x.2 < (P.vertices (Fin.last n)).2)
    (hP : endpointWalkTrace P =
      {p | ∃ i : Fin (8*r), 2*r ≤ i.val ∧ i.val ≤ 4*r ∧ p ∈ endpointWalkTrace (F.localPath i)} ∪
      {p | ∃ i : Fin (8*r), 2*r ≤ i.val ∧ i.val < 4*r ∧ p ∈ endpointWalkTrace (F.corridorPath i)}) :
    latticeFaceCenter x.1 x.2 ∈ C.disk.openDisk ∧
      C.disk.closedDisk ⊆ geometricBox (endpointVertexPoint x) (20*(L:ℝ)*r+2*L) ∧
      geometricBox (endpointVertexPoint x) (20*(L:ℝ)*r-2*L-1) ⊆ C.disk.openDisk := by
  let z := endpointVertexPoint x
  let R : ℝ := 20*(L:ℝ)*r
  let eps : ℝ := 2*(L:ℝ)
  let right : ℤ := x.1 + 20*(L:ℤ)*r+2*L
  have hright : (right:ℝ) = z.1 + R + eps := by
    simp [right,z,endpointVertexPoint,R,eps]
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hgap : 2 ≤ R-eps := by
    dsimp [R,eps]
    nlinarith only [mul_nonneg (show 0 ≤ (L:ℝ) by positivity) (show 0 ≤ (r:ℝ)-1 by linarith),hLr]
  have hbox : C.disk.boundary ⊆ geometricBox z (R+eps) := by
    rw [hC]
    intro p hp
    rcases hp with hp|hp
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact A.local_box i hi
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact A.corridor_box i hi
  have hboxR : ∀ p ∈ C.disk.boundary, p.1 ≤ (right:ℝ) := by
    intro p hp
    rw [hright]
    have h := (abs_le.mp (hbox hp).1).2
    linarith
  have hPE : ∀ p ∈ endpointWalkTrace P, UniformSupplyEast z R eps p := by
    intro p hp
    rw [hP] at hp
    rcases hp with ⟨i,ha,hb,hc⟩|⟨i,ha,hb,hc⟩
    · exact (A.local_side i p hc).2.1 ha hb
    · exact (A.corridor_side i p hc).2.1 ha hb
  have hPc : endpointWalkTrace P ⊆ C.disk.boundary := by
    rw [hP,hC]
    rintro p (⟨i,_,_,hi⟩|⟨i,_,_,hi⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
  have hP_x : ∀ p ∈ endpointWalkTrace P, (x.1:ℝ) < p.1 ∧ p.1 ≤ right := by
    intro p hp
    have h := hPE p hp
    change (x.1:ℝ)+R-eps ≤ p.1 at h
    exact ⟨by linarith,hboxR _ (hPc hp)⟩
  have hclear (c : ℤ) (hc : x.1 < c) :
      let p := uniformSupply_rayMidpoint c x.2
      ¬ UniformSupplySouth z R eps p ∧ ¬ UniformSupplyNorth z R eps p ∧ ¬ UniformSupplyWest z R eps p := by
    have hcx : (x.1:ℝ) < c := by exact_mod_cast hc
    dsimp [uniformSupply_rayMidpoint,UniformSupplySouth,UniformSupplyNorth,UniformSupplyWest,z,endpointVertexPoint]
    exact ⟨by linarith,by linarith,by linarith⟩
  have hCover (c : ℤ) (hc : x.1 < c) (_ : c ≤ right) :
      uniformSupply_rayMidpoint c x.2 ∈ C.disk.boundary ↔
        uniformSupply_rayMidpoint c x.2 ∈ endpointWalkTrace P := by
    let p := uniformSupply_rayMidpoint c x.2
    refine ⟨?_,fun h => hPc h⟩
    intro hp
    change p ∈ C.disk.boundary at hp
    change p ∈ endpointWalkTrace P
    rw [hC] at hp
    rw [hP]
    obtain ⟨hS,hN,hW⟩ := hclear c hc
    rcases hp with hp|hp
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      obtain ⟨h1,h2,h3,h4⟩ := A.local_side i p hi
      by_cases hE : 2*r ≤ i.val ∧ i.val ≤ 4*r
      · exact Or.inl ⟨i,hE.1,hE.2,hi⟩
      · exfalso
        by_cases hs : i.val < 2*r
        · exact hS (h1 hs)
        · by_cases hw : 6*r ≤ i.val
          · exact hW (h4 hw)
          · exact hN (h3 (by omega) (by omega))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      obtain ⟨h1,h2,h3,h4⟩ := A.corridor_side i p hi
      by_cases hE : 2*r ≤ i.val ∧ i.val < 4*r
      · exact Or.inr ⟨i,hE.1,hE.2,hi⟩
      · exfalso
        by_cases hs : i.val < 2*r
        · exact hS (h1 hs)
        · by_cases hw : 6*r ≤ i.val
          · exact hW (h4 hw)
          · exact hN (h3 (by omega) (by omega))
  have hright' : x.1 < right := by
    have hz : z.1 = (x.1:ℝ) := rfl
    exact_mod_cast (show (x.1:ℝ) < (right:ℝ) by
      rw [hright,hz]
      linarith)
  have hInside := uniformSupply_faceCenter_inside_of_midpoint_cover C x.1 x.2 right
    hright' P hs hf hboxR hP_x hCover
  refine ⟨hInside,uniformSupply_disk_subset_box C.disk z (R+eps) hbox,?_⟩
  apply uniformSupply_box_inside_of_witness C.disk z (R-eps-1) _ hInside
  · apply disjoint_left.mpr
    intro p hp hB
    have hx := abs_le.mp hp.1
    have hy := abs_le.mp hp.2
    rw [hC] at hB
    have slab (i : Fin (8*r)) :
        i.val < 2*r ∨ 2*r ≤ i.val ∧ i.val < 4*r ∨
          4*r ≤ i.val ∧ i.val < 6*r ∨ 6*r ≤ i.val := by omega
    rcases hB with hp'|hp'
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp'
      obtain ⟨h1,h2,h3,h4⟩ := A.local_side i p hi
      by_cases he : 2*r ≤ i.val ∧ i.val ≤ 4*r
      · exact (by have h := h2 he.1 he.2; unfold UniformSupplyEast at h; linarith [hx.2])
      · by_cases hs : i.val < 2*r
        · have h := h1 hs; unfold UniformSupplySouth at h; linarith [hy.1]
        · by_cases hw : 6*r ≤ i.val
          · have h := h4 hw; unfold UniformSupplyWest at h; linarith [hx.1]
          · have h := h3 (by omega) (by omega); unfold UniformSupplyNorth at h; linarith [hy.2]
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp'
      obtain ⟨h1,h2,h3,h4⟩ := A.corridor_side i p hi
      rcases slab i with hs|⟨ha,hb⟩|⟨ha,hb⟩|hw
      · have h := h1 hs; unfold UniformSupplySouth at h; linarith [hy.1]
      · have h := h2 ha hb; unfold UniformSupplyEast at h; linarith [hx.2]
      · have h := h3 ha hb; unfold UniformSupplyNorth at h; linarith [hy.2]
      · have h := h4 hw; unfold UniformSupplyWest at h; linarith [hx.1]
  · change |(x.1:ℝ)+1/2-(x.1:ℝ)| ≤ R-eps-1 ∧ |(x.2:ℝ)+1/2-(x.2:ℝ)| ≤ R-eps-1
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyRingSlabs.square_winding
