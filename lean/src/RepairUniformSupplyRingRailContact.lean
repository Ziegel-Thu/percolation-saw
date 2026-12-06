import RepairUniformSupplyRailIntersections

open Set
namespace Q23.Repair

private theorem trace_begin {u : Vertex} {m : ℕ} (P : SAW u m) :
    endpointVertexPoint u ∈ endpointWalkTrace P := by
  exact Or.inl ⟨0, Nat.zero_le _, by simp, by rw [P.start]⟩

private theorem trace_end {u : Vertex} {m : ℕ} (P : SAW u m) :
    endpointVertexPoint (P.vertices (Fin.last m)) ∈ endpointWalkTrace P :=
  Or.inl ⟨Fin.last m, Nat.zero_le _, le_rfl, rfl⟩

/-- The literal lifted ring and rail can meet only in the chosen two site
routes at their unique common site. In particular a corridor cannot cause a
second contact, even at a port. -/
theorem uniformSupply_ring_rail_contact_exact {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {m n : ℕ} {u : Fin m → V} {v : Fin (n+1) → V} {hm : 3 ≤ m}
    (C : UniformSupplyCyclePieces M u hm) {F : UniformSupplyLinearPorts v}
    {T : ∀ w, UniformSupplySiteTree M w}
    (R : UniformSupplyLinearPieces M F T) (hL : 1 ≤ L)
    {a : Fin m} {b : Fin (n+1)}
    (huniq : ∀ i j, u i = v j → i = a ∧ j = b) :
    ((⋃ i, endpointWalkTrace (C.localPath i)) ∪ ⋃ i, endpointWalkTrace (C.corridorPath i)) ∩
      ((⋃ i, endpointWalkTrace (R.localPath i)) ∪ ⋃ i, endpointWalkTrace (R.corridorPath i)) =
      endpointWalkTrace (C.localPath a) ∩ endpointWalkTrace (R.localPath b) := by
  have circleSite {i j p}
      (hi : p ∈ endpointWalkTrace (C.localPath i))
      (hj : p ∈ endpointWalkTrace (R.localPath j)) :
      p ∈ endpointWalkTrace (C.localPath a) ∩ endpointWalkTrace (R.localPath b) := by
    have hi' := (C.local_trace i) hi
    have hj' := (R.local_boundary j) hj
    rw [JordanDisk.boundary_eq_closed_sdiff_open] at hi' hj'
    by_cases h : u i = v j
    · obtain ⟨rfl,rfl⟩ := huniq i j h
      exact ⟨hi,hj⟩
    · exact (disjoint_left.mp (M.site_disks_disjoint hL _ _ h) hi'.1 hj'.1).elim
  have ringCorrSite {i j p}
      (hi : p ∈ endpointWalkTrace (C.corridorPath i))
      (hj : p ∈ endpointWalkTrace (R.localPath j)) :
      p ∈ endpointWalkTrace (C.localPath a) ∩ endpointWalkTrace (R.localPath b) := by
    rw [C.corridor_trace] at hi
    have h := R.local_boundary j hj
    rw [JordanDisk.boundary_eq_closed_sdiff_open] at h
    have hh : p ∈ (M.connector (C.step i).edge).trace ∩ (M.circle (v j)).circle.disk.closedDisk := ⟨hi,h.1⟩
    rw [M.connector_disk_intersection hL] at hh
    have hs := (C.step i).start_eq
    have ht := (C.step i).finish_eq
    have hcases : p = endpointVertexPoint (M.port ((C.step i).edge,!(C.step i).forward)) ∨
        p = endpointVertexPoint (M.port ((C.step i).edge,(C.step i).forward)) := by
      cases hh with
      | inl h => cases (C.step i).forward <;> simp_all
      | inr h => cases (C.step i).forward <;> simp_all
    rcases hcases with hp | hp
    · apply circleSite (i := i) _ hj
      rw [hp, ← C.local_finish]
      exact trace_end _
    · let i' := cycleNext m (by omega) i
      have he : cyclePrevious m (by omega) i' = i := by
        apply Fin.ext
        change ((i.val+1)%m+m-1)%m = i.val
        have hi := i.isLt
        by_cases h : i.val+1 < m
        · rw [Nat.mod_eq_of_lt h,show i.val+1+m-1 = i.val+m by omega,Nat.add_mod_right,
            Nat.mod_eq_of_lt hi]
        · have he : i.val+1 = m := by omega
          rw [he,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega : m-1 < m)]
          omega
      apply circleSite (i := i') _ hj
      rw [hp, ← he]
      exact trace_begin _
  have railCorrSite {i j p}
      (hi : p ∈ endpointWalkTrace (C.localPath i))
      (hj : p ∈ endpointWalkTrace (R.corridorPath j)) :
      p ∈ endpointWalkTrace (C.localPath a) ∩ endpointWalkTrace (R.localPath b) := by
    rw [R.corridor_trace] at hj
    have h := C.local_trace i hi
    rw [JordanDisk.boundary_eq_closed_sdiff_open] at h
    have hh : p ∈ (M.connector (F.step j).edge).trace ∩ (M.circle (u i)).circle.disk.closedDisk := ⟨hj,h.1⟩
    rw [M.connector_disk_intersection hL] at hh
    have hcases : p = endpointVertexPoint (M.port ((F.step j).edge,!(F.step j).forward)) ∨
        p = endpointVertexPoint (M.port ((F.step j).edge,(F.step j).forward)) := by
      cases hh with
      | inl h => cases (F.step j).forward <;> simp_all
      | inr h => cases (F.step j).forward <;> simp_all
    rcases hcases with hp | hp
    · apply circleSite hi (j := j.castSucc)
      rw [hp, ← F.outPort_castSucc, ← R.local_finish]
      exact trace_end _
    · apply circleSite hi (j := j.succ)
      rw [hp, ← F.inPort_succ]
      exact trace_begin _
  have corridors {i j p}
      (hi : p ∈ endpointWalkTrace (C.corridorPath i))
      (hj : p ∈ endpointWalkTrace (R.corridorPath j)) : False := by
    rw [C.corridor_trace] at hi
    rw [R.corridor_trace] at hj
    apply disjoint_left.mp (M.connectors_disjoint hL _ _ ?_) hi hj
    intro h
    rcases (C.step i).endpoints_eq_of_edge_eq (F.step j) h with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have he := (huniq _ _ hs).2.trans (huniq _ _ ht).2.symm
      have hh := congrArg Fin.val he
      simp at hh
    · have he := (huniq _ _ hs).2.trans (huniq _ _ ht).2.symm
      have hh := congrArg Fin.val he
      simp at hh
  ext p
  constructor
  · rintro ⟨hi,hj⟩
    rcases hi with hi|hi <;> rcases hj with hj|hj <;>
      obtain ⟨i,hi⟩ := mem_iUnion.mp hi <;> obtain ⟨j,hj⟩ := mem_iUnion.mp hj
    · exact circleSite hi hj
    · exact railCorrSite hi hj
    · exact ringCorrSite hi hj
    · exact (corridors hi hj).elim
  · rintro ⟨hi,hj⟩
    exact ⟨Or.inl (mem_iUnion.mpr ⟨a,hi⟩),Or.inl (mem_iUnion.mpr ⟨b,hj⟩)⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_ring_rail_contact_exact
