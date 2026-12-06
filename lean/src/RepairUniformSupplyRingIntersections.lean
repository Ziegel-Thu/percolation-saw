import RepairUniformSupplyRingRoute

open Set
namespace Q23.Repair

theorem UniformSupplyPortNetwork.site_disks_disjoint {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) (hL : 1 ≤ L) (u v : V) (h : u ≠ v) :
    Disjoint (M.circle u).circle.disk.closedDisk (M.circle v).circle.disk.closedDisk := by
  apply disjoint_left.mpr
  intro p hp hq
  have hu := uniformSupply_disk_subset_box (M.circle u).circle.disk _ _ (M.circle u).outer hp
  have hv := uniformSupply_disk_subset_box (M.circle v).circle.disk _ _ (M.circle v).outer hq
  have hx : u.val.1 ≠ v.val.1 ∨ u.val.2 ≠ v.val.2 := by
    by_contra hn
    push_neg at hn
    exact h (Subtype.ext (Prod.ext hn.1 hn.2))
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have sep {a b : ℤ} {y c : ℝ} (hn : a ≠ b)
      (ha : |y - (c + 20 * (L:ℝ) * a)| ≤ 2 * (L:ℝ))
      (hb : |y - (c + 20 * (L:ℝ) * b)| ≤ 2 * (L:ℝ)) : False := by
    have hdiff : 1 ≤ |a-b| := by
      have : a-b ≠ 0 := sub_ne_zero.mpr hn
      by_cases ht : 0 ≤ a-b
      · rw [abs_of_nonneg ht]; omega
      · rw [abs_of_neg (by omega)]; omega
    have hdiff' : (1:ℝ) ≤ |(a:ℝ)-b| := by exact_mod_cast hdiff
    have hsum : |20*(L:ℝ)*((a:ℝ)-b)| ≤ 4*(L:ℝ) := by
      calc
        _ = |(y-(c+20*(L:ℝ)*b))-(y-(c+20*(L:ℝ)*a))| := by congr 1; ring
        _ ≤ |y-(c+20*(L:ℝ)*b)|+|y-(c+20*(L:ℝ)*a)| := abs_sub _ _
        _ ≤ _ := by linarith only [ha,hb]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 20*(L:ℝ))] at hsum
    nlinarith only [hsum, hl, mul_nonneg (show 0 ≤ (L:ℝ) by positivity)
      (show 0 ≤ |(a:ℝ)-b|-1 by linarith)]
  rcases hx with hx|hx
  · have hu' := hu.1
    have hv' := hv.1
    simp only [endpointVertexPoint,uniformSupplySite,Prod.fst,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast] at hu' hv'
    exact sep hx hu' hv'
  · have hu' := hu.2
    have hv' := hv.2
    simp only [endpointVertexPoint,uniformSupplySite,Prod.snd,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast] at hu' hv'
    exact sep hx hu' hv'

theorem UniformSupplyCyclePieces.local_traces_disjoint {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {n : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (F : UniformSupplyCyclePieces M v hn)
    (hL : 1 ≤ L) (hv : Function.Injective v) {i j : Fin n} (h : i ≠ j) :
    Disjoint (endpointWalkTrace (F.localPath i)) (endpointWalkTrace (F.localPath j)) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hi := F.local_trace i hp
  have hj := F.local_trace j hq
  rw [JordanDisk.boundary_eq_closed_sdiff_open] at hi hj
  exact disjoint_left.mp (M.site_disks_disjoint hL _ _ (hv.ne h)) hi.1 hj.1

theorem UniformSupplyCyclePieces.corridor_traces_disjoint {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {n : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (F : UniformSupplyCyclePieces M v hn)
    (hL : 1 ≤ L) {i j : Fin n} (h : i ≠ j) :
    Disjoint (endpointWalkTrace (F.corridorPath i)) (endpointWalkTrace (F.corridorPath j)) := by
  rw [F.corridor_trace,F.corridor_trace]
  exact M.connectors_disjoint hL _ _ (F.step_injective.ne h)

/-- Only a literal correctly oriented port can belong to both a corridor
piece and a site piece. This witnesses the joint, not a virtual edge. -/
theorem UniformSupplyCyclePieces.corridor_site_intersection {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {n : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (F : UniformSupplyCyclePieces M v hn)
    (hL : 1 ≤ L) (hv : Function.Injective v) {i j : Fin n} {p : Plane}
    (hp : p ∈ endpointWalkTrace (F.corridorPath i))
    (hq : p ∈ endpointWalkTrace (F.localPath j)) :
    (j = i ∧ p = endpointVertexPoint (M.port ((F.step i).edge,!(F.step i).forward))) ∨
    (j = cycleNext n (by omega) i ∧ p = endpointVertexPoint (M.port ((F.step i).edge,(F.step i).forward))) := by
  rw [F.corridor_trace] at hp
  have hq' := F.local_trace j hq
  rw [JordanDisk.boundary_eq_closed_sdiff_open] at hq'
  have h : p ∈ (M.connector (F.step i).edge).trace ∩ (M.circle (v j)).circle.disk.closedDisk :=
    ⟨hp,hq'.1⟩
  rw [M.connector_disk_intersection hL] at h
  have hs := (F.step i).start_eq
  have ht := (F.step i).finish_eq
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
#print axioms Q23.Repair.UniformSupplyPortNetwork.site_disks_disjoint
#print axioms Q23.Repair.UniformSupplyCyclePieces.local_traces_disjoint
#print axioms Q23.Repair.UniformSupplyCyclePieces.corridor_traces_disjoint
#print axioms Q23.Repair.UniformSupplyCyclePieces.corridor_site_intersection
