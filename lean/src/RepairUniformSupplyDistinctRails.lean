import RepairUniformSupplyRailLift

open Set
namespace Q23.Repair

private theorem uniformSupply_cross_route_corridor_local_disjoint {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {n m : ℕ} {v : Fin (n+1) → V} {w : Fin (m+1) → V}
    {F : UniformSupplyLinearPorts v} {G : UniformSupplyLinearPorts w}
    {T : ∀ s, UniformSupplySiteTree M s}
    (R : UniformSupplyLinearPieces M F T) (S : UniformSupplyLinearPieces M G T)
    (hL : 1 ≤ L) (hsep : ∀ i j, v i ≠ w j) (i : Fin n) (j : Fin (m+1)) :
    Disjoint (endpointWalkTrace (R.corridorPath i)) (endpointWalkTrace (S.localPath j)) := by
  apply disjoint_left.mpr
  intro p hp hq
  rw [R.corridor_trace] at hp
  have hq' := S.local_boundary j hq
  rw [JordanDisk.boundary_eq_closed_sdiff_open] at hq'
  have hh := (M.connector_disk_intersection hL (F.step i).edge (w j)).subset
    (show p ∈ (M.connector (F.step i).edge).trace ∩ (M.circle (w j)).circle.disk.closedDisk
      from ⟨hp,hq'.1⟩)
  have hs := (F.step i).start_eq
  have hf := (F.step i).finish_eq
  cases hd : (F.step i).forward
  · simp only [hd,Bool.false_eq_true,if_false] at hs hf
    rcases hh with ⟨_,h⟩|⟨_,h⟩
    · exact hsep i.succ j (h.trans hf).symm
    · exact hsep i.castSucc j (h.trans hs).symm
  · simp only [hd,if_true] at hs hf
    rcases hh with ⟨_,h⟩|⟨_,h⟩
    · exact hsep i.castSucc j (h.trans hs).symm
    · exact hsep i.succ j (h.trans hf).symm

/-- Lifting two vertex-disjoint coarse routes on the same network cannot
create any intersection, including endpoint contacts. -/
theorem UniformSupplyLinearPieces.cross_route_trace_disjoint {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {n m : ℕ} {v : Fin (n+1) → V} {w : Fin (m+1) → V}
    {F : UniformSupplyLinearPorts v} {G : UniformSupplyLinearPorts w}
    {T : ∀ s, UniformSupplySiteTree M s}
    (R : UniformSupplyLinearPieces M F T) (S : UniformSupplyLinearPieces M G T)
    (hL : 1 ≤ L) (hsep : ∀ i j, v i ≠ w j) :
    Disjoint
      ((⋃ i, endpointWalkTrace (R.localPath i)) ∪ ⋃ i, endpointWalkTrace (R.corridorPath i))
      ((⋃ j, endpointWalkTrace (S.localPath j)) ∪ ⋃ j, endpointWalkTrace (S.corridorPath j)) := by
  apply disjoint_left.mpr
  intro p hp hq
  simp only [mem_union,mem_iUnion] at hp hq
  rcases hp with ⟨i,hi⟩|⟨i,hi⟩ <;> rcases hq with ⟨j,hj⟩|⟨j,hj⟩
  · have hi' := R.local_boundary i hi
    have hj' := S.local_boundary j hj
    rw [JordanDisk.boundary_eq_closed_sdiff_open] at hi' hj'
    exact disjoint_left.mp (M.site_disks_disjoint hL _ _ (hsep i j)) hi'.1 hj'.1
  · exact disjoint_left.mp
      (uniformSupply_cross_route_corridor_local_disjoint S R hL
        (fun j i => (hsep i j).symm) j i) hj hi
  · exact disjoint_left.mp (uniformSupply_cross_route_corridor_local_disjoint R S hL hsep i j) hi hj
  · rw [R.corridor_trace] at hi
    rw [S.corridor_trace] at hj
    have he : (F.step i).edge ≠ (G.step j).edge := by
      intro he
      rcases (F.step i).endpoints_eq_of_edge_eq (G.step j) he with ⟨h,_⟩|⟨h,_⟩
      · exact hsep i.castSucc j.castSucc h
      · exact hsep i.castSucc j.succ h
    exact disjoint_left.mp (M.connectors_disjoint hL _ _ he) hi hj

/-- In particular the prescribed literal horizontal rails have disjoint
closed physical traces for any choices of their lifts. -/
theorem UniformSupplyLinearPieces.distinct_horizontal_rails {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {a b : ℕ} {j k : ℤ}
    {v w : Fin (b-a+1) → V} {F : UniformSupplyLinearPorts v} {G : UniformSupplyLinearPorts w}
    {T : ∀ s, UniformSupplySiteTree M s}
    (R : UniformSupplyLinearPieces M F T) (S : UniformSupplyLinearPieces M G T)
    (hL : 1 ≤ L) (hjk : j ≠ k)
    (hv : ∀ i, (v i).val = uniformSupplyCoarseRail a b j i)
    (hw : ∀ i, (w i).val = uniformSupplyCoarseRail a b k i)
    {s t : Vertex} {d e : ℕ} (P : SAW s d) (Q : SAW t e)
    (hP : endpointWalkTrace P =
      (⋃ i, endpointWalkTrace (R.localPath i)) ∪ ⋃ i, endpointWalkTrace (R.corridorPath i))
    (hQ : endpointWalkTrace Q =
      (⋃ j, endpointWalkTrace (S.localPath j)) ∪ ⋃ j, endpointWalkTrace (S.corridorPath j)) :
    Disjoint (endpointWalkTrace P) (endpointWalkTrace Q) := by
  rw [hP,hQ]
  apply R.cross_route_trace_disjoint S hL
  intro i l h
  have hh := congrArg Subtype.val h
  rw [hv,hw] at hh
  exact hjk (congrArg Prod.snd hh)

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyLinearPieces.cross_route_trace_disjoint
#print axioms Q23.Repair.UniformSupplyLinearPieces.distinct_horizontal_rails
