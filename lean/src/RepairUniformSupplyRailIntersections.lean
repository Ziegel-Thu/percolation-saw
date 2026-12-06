import RepairUniformSupplyRailRoute
import RepairUniformSupplyRingIntersections

open Set
namespace Q23.Repair

theorem UniformSupplyLinearPieces.local_traces_disjoint {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {n : ℕ} {v : Fin (n+1) → V}
    {F : UniformSupplyLinearPorts v} {T : ∀ w, UniformSupplySiteTree M w}
    (R : UniformSupplyLinearPieces M F T) (hL : 1 ≤ L) (hv : Function.Injective v)
    {i j : Fin (n+1)} (h : i ≠ j) :
    Disjoint (endpointWalkTrace (R.localPath i)) (endpointWalkTrace (R.localPath j)) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hi := R.local_boundary i hp
  have hj := R.local_boundary j hq
  rw [JordanDisk.boundary_eq_closed_sdiff_open] at hi hj
  exact disjoint_left.mp (M.site_disks_disjoint hL _ _ (hv.ne h)) hi.1 hj.1

theorem UniformSupplyLinearPieces.corridor_traces_disjoint {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {n : ℕ} {v : Fin (n+1) → V}
    {F : UniformSupplyLinearPorts v} {T : ∀ w, UniformSupplySiteTree M w}
    (R : UniformSupplyLinearPieces M F T) (hL : 1 ≤ L) (hv : Function.Injective v)
    {i j : Fin n} (h : i ≠ j) :
    Disjoint (endpointWalkTrace (R.corridorPath i)) (endpointWalkTrace (R.corridorPath j)) := by
  rw [R.corridor_trace,R.corridor_trace]
  exact M.connectors_disjoint hL _ _ ((uniformSupply_coarse_linear_step_injective v hv F).ne h)

theorem UniformSupplyLinearPieces.corridor_site_intersection {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {n : ℕ} {v : Fin (n+1) → V}
    {F : UniformSupplyLinearPorts v} {T : ∀ w, UniformSupplySiteTree M w}
    (R : UniformSupplyLinearPieces M F T) (hL : 1 ≤ L) (hv : Function.Injective v)
    {i : Fin n} {j : Fin (n+1)} {p : Plane}
    (hp : p ∈ endpointWalkTrace (R.corridorPath i))
    (hq : p ∈ endpointWalkTrace (R.localPath j)) :
    (j = i.castSucc ∧ p = endpointVertexPoint (M.port (F.outPort i.castSucc))) ∨
      (j = i.succ ∧ p = endpointVertexPoint (M.port (F.inPort i.succ))) := by
  rw [R.corridor_trace] at hp
  have hq' := R.local_boundary j hq
  rw [JordanDisk.boundary_eq_closed_sdiff_open] at hq'
  have h : p ∈ (M.connector (F.step i).edge).trace ∩ (M.circle (v j)).circle.disk.closedDisk :=
    ⟨hp,hq'.1⟩
  rw [M.connector_disk_intersection hL] at h
  have hs := (F.step i).start_eq
  have ht := (F.step i).finish_eq
  rw [F.outPort_castSucc,F.inPort_succ]
  cases hd : (F.step i).forward
  · simp only [hd, Bool.false_eq_true, if_false, Bool.not_false] at hs ht ⊢
    rcases h with ⟨he,hj⟩|⟨he,hj⟩
    · exact Or.inr ⟨hv (hj.trans ht),he⟩
    · exact Or.inl ⟨hv (hj.trans hs),he⟩
  · simp only [hd, if_true, Bool.not_true] at hs ht ⊢
    rcases h with ⟨he,hj⟩|⟨he,hj⟩
    · exact Or.inl ⟨hv (hj.trans hs),he⟩
    · exact Or.inr ⟨hv (hj.trans ht),he⟩

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyLinearPieces.corridor_site_intersection
