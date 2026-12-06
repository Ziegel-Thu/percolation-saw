import RepairUniformSupplyCoarseSkeleton
import RepairUniformSupplyPatchSteps

namespace Q23.Repair

/-- Actual mesh rings, numbered outside to inside as in the target
`RailedAnnulus` data, rather than in order of construction. -/
noncomputable def uniformSupplyRingRadius (L m q : ℕ) (H : ℝ) (i : Fin m) : ℕ :=
  uniformSupplyInner L q H + 2*(m-1-i.val)

theorem uniformSupply_ringRadius_bounds (L m q : ℕ) (H : ℝ) (i : Fin m) :
    uniformSupplyInner L q H ≤ uniformSupplyRingRadius L m q H i ∧
    uniformSupplyRingRadius L m q H i ≤ uniformSupplyOuter L m q H := by
  unfold uniformSupplyRingRadius uniformSupplyOuter
  omega

theorem uniformSupply_ringRadius_strict (L m q : ℕ) (H : ℝ) {i j : Fin m}
    (h : i.val < j.val) : uniformSupplyRingRadius L m q H j < uniformSupplyRingRadius L m q H i := by
  have := i.isLt
  have := j.isLt
  unfold uniformSupplyRingRadius
  omega

theorem uniformSupply_ringRadius_rails (L m q : ℕ) (H : ℝ) (i : Fin m) (j : Fin q) :
    j.val < uniformSupplyInner L q H ∧
      0 < uniformSupplyRingRadius L m q H i := by
  have hj := j.isLt
  have hi := (uniformSupply_ringRadius_bounds L m q H i).1
  unfold uniformSupplyInner at *
  omega

private theorem uniformSupply_mem_coarse_box {R : ℕ} {v : Vertex}
    (h : -(R:ℤ) ≤ v.1 ∧ v.1 ≤ R ∧ -(R:ℤ) ≤ v.2 ∧ v.2 ≤ R) :
    v ∈ box (0,0) R := by
  simp only [box,Set.mem_setOf_eq,Int.cast_zero,sub_zero,abs_le]
  exact ⟨⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1⟩,
    ⟨by exact_mod_cast h.2.2.1,by exact_mod_cast h.2.2.2⟩⟩

theorem uniformSupply_ring_in_coarse_patch (L m q : ℕ) (H : ℝ) (i : Fin m)
    (k : Fin (8*uniformSupplyRingRadius L m q H i)) :
    uniformSupplyCoarseRing _ k ∈ box (0,0) (uniformSupplyOuter L m q H) := by
  have hb := uniformSupplyCoarseRing_bounds _ k
  have hr : (uniformSupplyRingRadius L m q H i : ℤ) ≤ uniformSupplyOuter L m q H := by
    exact_mod_cast (uniformSupply_ringRadius_bounds L m q H i).2
  dsimp only at hb
  apply uniformSupply_mem_coarse_box
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem uniformSupply_rail_in_coarse_patch (L m q : ℕ) (H : ℝ) (j : Fin q)
    (k : Fin (uniformSupplyOuter L m q H - uniformSupplyInner L q H + 1)) :
    uniformSupplyCoarseRail _ _ (j.val:ℤ) k ∈ box (0,0) (uniformSupplyOuter L m q H) := by
  have ha : uniformSupplyInner L q H ≤ uniformSupplyOuter L m q H := by
    unfold uniformSupplyOuter; omega
  have hb := uniformSupplyCoarseRail_fst_bounds _ _ ha (j.val:ℤ) k
  have hc : (j.val:ℤ) ≤ (uniformSupplyOuter L m q H : ℤ) := by
    have := j.isLt
    unfold uniformSupplyInner at ha
    exact_mod_cast (show j.val ≤ uniformSupplyOuter L m q H by omega)
  apply uniformSupply_mem_coarse_box
  refine ⟨?_,hb.2,?_,hc⟩
  · have hl := hb.1
    omega
  · change -(uniformSupplyOuter L m q H : ℤ) ≤ (j.val:ℤ); omega

/-- The actual index of each east-side meeting, in outer-to-inner rail
orientation, is precisely `2*i`. No additional contact occurs. -/
theorem uniformSupply_rail_ring_contact_index (L m q : ℕ) (H : ℝ)
    (i : Fin m) (j : Fin q)
    (k : Fin (uniformSupplyOuter L m q H - uniformSupplyInner L q H + 1)) :
    uniformSupplyCoarseRail _ _ (j.val:ℤ) k ∈
        Set.range (uniformSupplyCoarseRing (uniformSupplyRingRadius L m q H i)) ↔
      k.val = 2*i.val := by
  have ⟨hlo,hhi⟩ := uniformSupply_ringRadius_bounds L m q H i
  have ⟨hj,hr⟩ := uniformSupply_ringRadius_rails L m q H i j
  have hpos : 0 < uniformSupplyInner L q H := by omega
  have hk := k.isLt
  let v := uniformSupplyCoarseRail _ _ (j.val:ℤ) k
  have he := uniformSupplyCoarse_cross_exact _ _ _ hlo hhi hpos j.val hj
  change v ∈ Set.range (uniformSupplyCoarseRing _) ↔ k.val = _
  have hv : v ∈ Set.range (uniformSupplyCoarseRail
      (uniformSupplyInner L q H) (uniformSupplyOuter L m q H) (j.val:ℤ)) := ⟨k,rfl⟩
  rw [show v ∈ Set.range (uniformSupplyCoarseRing (uniformSupplyRingRadius L m q H i)) ↔
      v ∈ Set.range (uniformSupplyCoarseRing (uniformSupplyRingRadius L m q H i)) ∩
        Set.range (uniformSupplyCoarseRail
          (uniformSupplyInner L q H) (uniformSupplyOuter L m q H) (j.val:ℤ)) from
    ⟨fun h => ⟨h,hv⟩,fun h => h.1⟩, he]
  have hi := i.isLt
  change ((uniformSupplyOuter L m q H : ℤ) - (k.val:ℤ),(j.val:ℤ)) =
    ((uniformSupplyRingRadius L m q H i : ℤ),(j.val:ℤ)) ↔ _
  constructor
  · intro hh
    have hh₁ := congrArg Prod.fst hh
    simp only [Prod.fst] at hh₁
    unfold uniformSupplyOuter uniformSupplyRingRadius at hh₁
    omega
  · intro hh
    refine Prod.ext ?_ ?_
    swap
    · rfl
    simp only [Prod.fst]
    unfold uniformSupplyOuter uniformSupplyRingRadius
    omega

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_ring_in_coarse_patch
#print axioms Q23.Repair.uniformSupply_rail_in_coarse_patch
#print axioms Q23.Repair.uniformSupply_rail_ring_contact_index
