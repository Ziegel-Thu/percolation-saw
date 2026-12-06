import RepairUniformSupplyEastSide
import RepairUniformSupplySquareWinding

open Set
namespace Q23.Repair

/-- Enclosure and shell bounds for the actual coherently lifted physical
simple cycle. The east-side walk is constructed from its own pieces. -/
theorem UniformSupplyCyclePieces.encloses_coarse_square_core {ω x L V r}
    {M : UniformSupplyPortNetwork ω x L V}
    {v : Fin (8*r) → V} {hn : 3 ≤ 8*r} (F : UniformSupplyCyclePieces M v hn)
    (T : ∀ w, UniformSupplySiteTree M w) (hL : 1 ≤ L) (hr : 0 < r)
    (hv : ∀ i, (v i).val = uniformSupplyCoarseRing r i)
    (hcoh : ∀ i, ∃ (hi : UniformSupplyPatchEdge.portSite (F.inKey i) = v i)
        (ho : UniformSupplyPatchEdge.portSite (F.outKey i) = v i),
        endpointWalkTrace (F.localPath i) =
          uniformSupply_tree_trace (T (v i)).path ((T (v i)).portIndex _ hi)
            ((T (v i)).portIndex _ ho))
    (C : EndpointLatticeCircle)
    (hC : C.disk.boundary = (⋃ i, endpointWalkTrace (F.localPath i)) ∪
        ⋃ i, endpointWalkTrace (F.corridorPath i)) :
    latticeFaceCenter x.1 x.2 ∈ C.disk.openDisk ∧
      C.disk.closedDisk ⊆ geometricBox (endpointVertexPoint x) (20*(L:ℝ)*r+2*L) ∧
      geometricBox (endpointVertexPoint x) (20*(L:ℝ)*r-2*L-1) ⊆ C.disk.openDisk := by
  have hvinj : Function.Injective v := by
    intro i j he
    exact uniformSupplyCoarseRing_injective r ((hv i).symm.trans ((congrArg Subtype.val he).trans (hv j)))
  let iS : Fin (8*r) := ⟨2*r,by omega⟩
  let iN : Fin (8*r) := ⟨4*r,by omega⟩
  let s := M.port (F.inKey iS)
  let t := M.port (F.outKey iN)
  obtain ⟨n,P,_,hfin,hS,hN,hP⟩ := F.lifted_east_side hr T hcoh hL hvinj
  have hyS : (v iS).val.2 = -(r:ℤ) := by
    rw [hv]
    unfold uniformSupplyCoarseRing
    dsimp only [iS]
    rw [if_neg (by omega),if_pos (by omega)]
    change ((2*r:ℕ):ℤ)-3*(r:ℤ) = -(r:ℤ)
    push_cast
    ring
  have hyN : (v iN).val.2 = (r:ℤ) := by
    rw [hv]
    unfold uniformSupplyCoarseRing
    dsimp only [iN]
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  have hs := ((M.circle (v iS)).outer hS).2
  have ht := ((M.circle (v iN)).outer hN).2
  simp only [endpointVertexPoint,uniformSupplySite,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat] at hs ht
  rw [hyS,Int.cast_neg,Int.cast_natCast,mul_neg] at hs
  rw [hyN,Int.cast_natCast] at ht
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hgap : 2 ≤ 20*(L:ℝ)*r-2*(L:ℝ) := by
    nlinarith only [mul_nonneg (show 0 ≤ (L:ℝ) by positivity) (show 0 ≤ (r:ℝ)-1 by linarith),hLr]
  have hstart : s.2 ≤ x.2 := by
    change |(s.2:ℝ)-((x.2:ℝ) + -(20*(L:ℝ)*r))| ≤ 2*(L:ℝ) at hs
    have hh := (abs_le.mp hs).2
    exact_mod_cast (show (s.2:ℝ) ≤ (x.2:ℝ) by linarith)
  have hend : x.2 < (P.vertices (Fin.last n)).2 := by
    rw [hfin]
    change x.2 < t.2
    change |(t.2:ℝ)-((x.2:ℝ)+20*(L:ℝ)*r)| ≤ 2*(L:ℝ) at ht
    have hh := (abs_le.mp ht).1
    exact_mod_cast (show (x.2:ℝ) < (t.2:ℝ) by linarith)
  exact (F.ring_slabs hL hr hv).square_winding hL hr C hC P hstart hend hP

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyCyclePieces.encloses_coarse_square_core
