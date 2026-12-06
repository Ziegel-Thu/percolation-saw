import RepairUniformSupplyCoherentSquare
import RepairUniformSupplyMidpointRay

open Set
namespace Q23.Repair

/-- Both coordinates of a lifted corridor stay between its two coarse
centers with error at most 2L, including the coordinate perpendicular to
the physical bond. -/
theorem UniformSupplyPortNetwork.corridor_coordinate_bounds {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) (e : UniformSupplyPatchEdge V)
    (hL : 1 ≤ L) {p : Plane} (hp : p ∈ (M.connector e).trace) :
    let a := endpointVertexPoint (uniformSupplySite L x e.start.val)
    let b := endpointVertexPoint (uniformSupplySite L x e.finish.val)
    (min a.1 b.1 - 2*(L:ℝ) ≤ p.1 ∧ p.1 ≤ max a.1 b.1 + 2*(L:ℝ)) ∧
    (min a.2 b.2 - 2*(L:ℝ) ≤ p.2 ∧ p.2 ≤ max a.2 b.2 + 2*(L:ℝ)) := by
  have hr := (M.connector e).in_corridor hp
  have hpL : (1:ℝ) ≤ L := by exact_mod_cast hL
  let c := endpointVertexPoint (uniformSupplySite L x e.val.1)
  have ha : endpointVertexPoint (uniformSupplySite L x e.start.val) = c := rfl
  have hb : endpointVertexPoint (uniformSupplySite L x e.finish.val) =
      endpointVertexPoint (uniformSupplyCorridorEnd (uniformSupplySite L x e.val.1) L e.val.2) :=
    (congrArg endpointVertexPoint (uniformSupply_site_unitEnd x e.val.1 L e.val.2)).symm
  dsimp only
  rw [ha,hb]
  by_cases hd : e.val.2.val = 0
  · have h1 : endpointVertexPoint
      (uniformSupplyCorridorEnd (uniformSupplySite L x e.val.1) L e.val.2) =
        (c.1+20*(L:ℝ),c.2) := by
      simp [uniformSupplyCorridorEnd,hd,endpointVertexPoint,c]
    rw [h1]
    have hh : c.1 ≤ p.1 ∧ p.1 ≤ c.1 + 20*(L:ℝ) ∧ |p.2-c.2| ≤ (L:ℝ)/4 := by
      simpa only [localLongRectangle,Set.mem_setOf_eq,longCoordinate,transverseCoordinate,hd,if_true] using hr
    rw [min_eq_left (by linarith),max_eq_right (by linarith),min_self,max_self]
    obtain ⟨hl,hu⟩ := abs_le.mp hh.2.2
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2.1]⟩,⟨by linarith,by linarith⟩⟩
  · have h1 : endpointVertexPoint
      (uniformSupplyCorridorEnd (uniformSupplySite L x e.val.1) L e.val.2) =
        (c.1,c.2+20*(L:ℝ)) := by
      simp [uniformSupplyCorridorEnd,hd,endpointVertexPoint,c]
    rw [h1]
    have hh : c.2 ≤ p.2 ∧ p.2 ≤ c.2 + 20*(L:ℝ) ∧ |p.1-c.1| ≤ (L:ℝ)/4 := by
      simpa only [localLongRectangle,Set.mem_setOf_eq,longCoordinate,transverseCoordinate,hd,if_false] using hr
    rw [min_self,max_self,min_eq_left (by linarith),max_eq_right (by linarith)]
    obtain ⟨hl,hu⟩ := abs_le.mp hh.2.2
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [hh.1],by linarith [hh.2.1]⟩⟩

theorem UniformSupplyPatchStep.corridor_coordinate_bounds {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) {a b : V} (U : UniformSupplyPatchStep a b)
    (hL : 1 ≤ L) {p : Plane} (hp : p ∈ (M.connector U.edge).trace) :
    let a' := endpointVertexPoint (uniformSupplySite L x a.val)
    let b' := endpointVertexPoint (uniformSupplySite L x b.val)
    (min a'.1 b'.1 - 2*(L:ℝ) ≤ p.1 ∧ p.1 ≤ max a'.1 b'.1 + 2*(L:ℝ)) ∧
    (min a'.2 b'.2 - 2*(L:ℝ) ≤ p.2 ∧ p.2 ≤ max a'.2 b'.2 + 2*(L:ℝ)) := by
  have hh := M.corridor_coordinate_bounds U.edge hL hp
  obtain ⟨e,f,hs,ht⟩ := U
  cases f
  · change e.finish = a at hs
    change e.start = b at ht
    dsimp only at hh ⊢
    rw [ht,hs] at hh
    simpa only [min_comm,max_comm] using hh
  · change e.start = a at hs
    change e.finish = b at ht
    dsimp only at hh ⊢
    rwa [hs,ht] at hh

/-- Each actual adjacent pair lies on a common side, including the last
transition back to the southwest corner. Which side is determined by the
starting index. -/
theorem uniformSupply_coarseRing_step_side (r : ℕ) (hr : 0 < r) (i : Fin (8*r)) :
    let u := uniformSupplyCoarseRing r i
    let v := uniformSupplyCoarseRing r (cycleNext _ (by omega) i)
    (i.val < 2*r → u.2 = -(r:ℤ) ∧ v.2 = -(r:ℤ)) ∧
    (2*r ≤ i.val → i.val < 4*r → u.1 = (r:ℤ) ∧ v.1 = (r:ℤ)) ∧
    (4*r ≤ i.val → i.val < 6*r → u.2 = (r:ℤ) ∧ v.2 = (r:ℤ)) ∧
    (6*r ≤ i.val → u.1 = -(r:ℤ) ∧ v.1 = -(r:ℤ)) := by
  have hh := i.isLt
  let j := cycleNext (8*r) (by omega) i
  have hj : j.val = (i.val+1)%(8*r) := rfl
  have hn : j.val = i.val+1 ∨ (j.val=0 ∧ i.val+1=8*r) := by
    by_cases hh : i.val+1 < 8*r
    · exact Or.inl (hj.trans (Nat.mod_eq_of_lt hh))
    · have h : i.val+1=8*r := by omega
      exact Or.inr ⟨by rw [hj,h,Nat.mod_self],h⟩
  change let u := uniformSupplyCoarseRing r i
         let v := uniformSupplyCoarseRing r j
         (i.val < 2*r → u.2 = -(r:ℤ) ∧ v.2 = -(r:ℤ)) ∧
         (2*r ≤ i.val → i.val < 4*r → u.1 = (r:ℤ) ∧ v.1 = (r:ℤ)) ∧
         (4*r ≤ i.val → i.val < 6*r → u.2 = (r:ℤ) ∧ v.2 = (r:ℤ)) ∧
         (6*r ≤ i.val → u.1 = -(r:ℤ) ∧ v.1 = -(r:ℤ))
  -- Keep the next-vertex index abstract so the linear cases below see it.
  generalize j = j' at hn ⊢
  unfold uniformSupplyCoarseRing
  dsimp only
  rcases hn with hn|⟨hz,hl⟩
  all_goals split_ifs <;> simp only [Prod.fst,Prod.snd]
  all_goals (try simp) <;> omega

theorem uniformSupply_coarseRing_site_side (r : ℕ) (i : Fin (8*r)) :
    let u := uniformSupplyCoarseRing r i
    (i.val < 2*r → u.2 = -(r:ℤ)) ∧
    (2*r ≤ i.val → i.val ≤ 4*r → u.1 = (r:ℤ)) ∧
    (4*r < i.val → i.val < 6*r → u.2 = (r:ℤ)) ∧
    (6*r ≤ i.val → u.1 = -(r:ℤ)) := by
  unfold uniformSupplyCoarseRing
  dsimp only
  split_ifs <;> simp only [Prod.fst,Prod.snd]
  all_goals (try simp) <;> omega

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyPortNetwork.corridor_coordinate_bounds
#print axioms Q23.Repair.uniformSupply_coarseRing_step_side
