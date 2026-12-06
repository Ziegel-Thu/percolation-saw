import RepairUniformSupplyCoherentEnclosure
import RepairUniformSupplyWindow

open Set
namespace Q23.Repair

/-- A literal coarse ring lifted through the common site trees, with its
actual open physical lattice cycle and exact enclosed shell estimates. -/
structure UniformSupplyRealizedRing {ω x L V} (M : UniformSupplyPortNetwork ω x L V)
    (T : ∀ w, UniformSupplySiteTree M w) (r : ℕ) where
  v : Fin (8*r) → V
  v_eq : ∀ i, (v i).val = uniformSupplyCoarseRing r i
  length_ge_three : 3 ≤ 8*r
  pieces : UniformSupplyCyclePieces M v length_ge_three
  coherent : ∀ i, ∃ (hi : UniformSupplyPatchEdge.portSite (pieces.inKey i) = v i)
      (ho : UniformSupplyPatchEdge.portSite (pieces.outKey i) = v i),
      endpointWalkTrace (pieces.localPath i) =
        uniformSupply_tree_trace (T (v i)).path ((T (v i)).portIndex _ hi)
          ((T (v i)).portIndex _ ho)
  circle : EndpointLatticeCircle
  isOpen : circle.isOpen ω
  literal_boundary : circle.disk.boundary =
    (⋃ i, endpointWalkTrace (pieces.localPath i)) ∪ ⋃ i, endpointWalkTrace (pieces.corridorPath i)
  inner_core : geometricBox (endpointVertexPoint x) (20*(L:ℝ)*r-2*L-1) ⊆ circle.disk.openDisk
  outer_limit : circle.disk.closedDisk ⊆ geometricBox (endpointVertexPoint x) (20*(L:ℝ)*r+2*L)

theorem UniformSupplyPortNetwork.realized_ring_exists {ω x L m q H}
    (M : UniformSupplyPortNetwork ω x L (box (0,0) (uniformSupplyOuter L m q H)))
    (T : ∀ w, UniformSupplySiteTree M w) (hL : 1 ≤ L) (i : Fin m) :
    Nonempty (UniformSupplyRealizedRing M T (uniformSupplyRingRadius L m q H i)) := by
  have hr : 0 < uniformSupplyRingRadius L m q H i := by
    have h := (uniformSupply_ringRadius_bounds L m q H i).1
    unfold uniformSupplyInner at h
    omega
  obtain ⟨v,hv,hn,F,P,S,_,ho,hcoh,ht⟩ := M.lift_coherent_square_ring T hL i hr
  obtain ⟨_,hbox,hcore⟩ :=
    F.encloses_coarse_square_core T hL hr hv hcoh (P.toLatticeCircle S) ht
  exact ⟨⟨v,hv,hn,F,hcoh,P.toLatticeCircle S,ho,ht,hcore,hbox⟩⟩

/-- Consecutive integer coarse radii (hence a fortiori the prescribed
two-step increments) give strict nesting of the actual lifted disks. -/
theorem UniformSupplyRealizedRing.strictly_inside {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {T : ∀ w, UniformSupplySiteTree M w}
    {r s : ℕ} (I : UniformSupplyRealizedRing M T r) (O : UniformSupplyRealizedRing M T s)
    (hL : 1 ≤ L) (h : r < s) : I.circle.disk.closedDisk ⊆ O.circle.disk.openDisk := by
  apply I.outer_limit.trans
  apply Subset.trans _ O.inner_core
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hd : (r:ℝ)+1 ≤ s := by exact_mod_cast (show r+1 ≤ s by omega)
  have hf : 20*(L:ℝ)*r+2*L ≤ 20*(L:ℝ)*s-2*L-1 := by
    nlinarith only [mul_nonneg (show 0 ≤ (L:ℝ) by positivity) (show 0 ≤ (s:ℝ)-r-1 by linarith),hLr]
  intro p hp
  exact ⟨hp.1.trans hf,hp.2.trans hf⟩

/-- All prescribed actual lifted Jordan circles exist in one common network
and are strictly nested with the input and output shell bounds. -/
theorem UniformSupplyPortNetwork.nested_rings_exists {ω x L m q H}
    (M : UniformSupplyPortNetwork ω x L (box (0,0) (uniformSupplyOuter L m q H)))
    (T : ∀ w, UniformSupplySiteTree M w) (hL : 1 ≤ L) (hm : 1 ≤ m) (hH : 0 ≤ H) :
    ∃ R : ∀ i : Fin m, UniformSupplyRealizedRing M T (uniformSupplyRingRadius L m q H i),
      (∀ i j, i.val < j.val →
        (R j).circle.disk.closedDisk ⊆ (R i).circle.disk.openDisk) ∧
      (∀ i, geometricBox (endpointVertexPoint x) H ⊆ (R i).circle.disk.openDisk) ∧
      (∀ i, (R i).circle.disk.closedDisk ⊆
        geometricBox (endpointVertexPoint x) (uniformSupplyRadius L m q H)) := by
  let R (i : Fin m) := Classical.choice (M.realized_ring_exists T hL i)
  refine ⟨R,fun i j h => (R j).strictly_inside (R i) hL
    (uniformSupply_ringRadius_strict L m q H h),?_,?_⟩
  · intro i
    apply Subset.trans _ (R i).inner_core
    have h1 := (uniformSupply_window_numeric L m q H hL hm hH).1
    have h2 : (uniformSupplyInner L q H : ℝ) ≤ uniformSupplyRingRadius L m q H i := by
      exact_mod_cast (uniformSupply_ringRadius_bounds L m q H i).1
    have hf : H ≤ 20*(L:ℝ)*uniformSupplyRingRadius L m q H i-2*L-1 := by
      nlinarith only [h1,mul_nonneg (show 0 ≤ (L:ℝ) by positivity)
        (show 0 ≤ (uniformSupplyRingRadius L m q H i : ℝ)-uniformSupplyInner L q H by linarith)]
    intro p hp
    exact ⟨hp.1.trans hf,hp.2.trans hf⟩
  · intro i
    apply (R i).outer_limit.trans
    have h2 : (uniformSupplyRingRadius L m q H i : ℝ) ≤ uniformSupplyOuter L m q H := by
      exact_mod_cast (uniformSupply_ringRadius_bounds L m q H i).2
    have hf : 20*(L:ℝ)*uniformSupplyRingRadius L m q H i+2*L ≤ uniformSupplyRadius L m q H := by
      unfold uniformSupplyRadius
      nlinarith only [mul_nonneg (show 0 ≤ (L:ℝ) by positivity)
        (show 0 ≤ (uniformSupplyOuter L m q H : ℝ)-uniformSupplyRingRadius L m q H i by linarith)]
    intro p hp
    exact ⟨hp.1.trans hf,hp.2.trans hf⟩

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyPortNetwork.nested_rings_exists
