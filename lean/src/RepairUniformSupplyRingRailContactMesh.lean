import RepairUniformSupplyRingRailContactGeometry
import RepairUniformSupplyRailLift
import RepairUniformSupplyCoherentSquare

open Set
namespace Q23.Repair

private theorem north_step {V : Set Vertex} {a b : V} (s : UniformSupplyPatchStep a b)
    (h : b.val = (a.val.1,a.val.2+1)) :
    s.forward = true ∧ s.edge.val.2 = 1 ∧ s.edge.start = a ∧ s.edge.finish = b := by
  have hs := s.start_eq
  have hf := s.finish_eq
  have hu : s.edge.finish.val = uniformSupplyUnitEnd s.edge.start.val s.edge.val.2 := rfl
  have hd : s.edge.val.2 = 0 ∨ s.edge.val.2 = 1 := by
    have hx := s.edge.val.2.isLt
    have hy : s.edge.val.2.val = 0 ∨ s.edge.val.2.val = 1 := by omega
    rcases hy with hy | hy
    · exact Or.inl (Fin.ext hy)
    · exact Or.inr (Fin.ext hy)
  cases he : s.forward
  · simp only [he,Bool.false_eq_true,if_false] at hs hf
    rw [hs,hf,h] at hu
    rcases hd with hd | hd <;> rw [hd] at hu
    · have e := congrArg Prod.fst hu
      change a.val.1 = a.val.1+1 at e
      omega
    · have e := congrArg Prod.snd hu
      change a.val.2 = a.val.2+1+1 at e
      omega
  · simp only [he,if_true] at hs hf
    refine ⟨rfl,?_,hs,hf⟩
    rw [hs,hf,h] at hu
    rcases hd with hd | hd
    · rw [hd] at hu
      have e := congrArg Prod.fst hu
      change a.val.1 = a.val.1+1 at e
      omega
    · exact hd

/-- Literal east-wall meeting: the two actual ring ports are the incoming
south edge and outgoing north edge, with no reversal at the meeting. -/
theorem uniformSupply_ring_east_compass {V : Set Vertex} {r y : ℕ}
    {u : Fin (8*r) → V} (hu : ∀ i, (u i).val = uniformSupplyCoarseRing r i)
    {hr : 3 ≤ 8*r} (C : ∀ i, UniformSupplyPatchStep (u i) (u (cycleNext (8*r) (by omega) i)))
    (hy : y+1 < r) :
    ∃ a : Fin (8*r), (u a).val = ((r:ℤ),(y:ℤ)) ∧
      let j := cyclePrevious (8*r) (by omega) a
      (C j).forward = true ∧ (C j).edge.val.2 = 1 ∧ (C j).edge.finish = u a ∧
      (C a).forward = true ∧ (C a).edge.val.2 = 1 ∧ (C a).edge.start = u a := by
  let a : Fin (8*r) := ⟨3*r+y,by omega⟩
  let j := cyclePrevious (8*r) (by omega) a
  let k := cycleNext (8*r) (by omega) a
  have hj : j.val = 3*r+y-1 := by
    change (3*r+y+8*r-1)%(8*r) = _
    rw [show 3*r+y+8*r-1 = (3*r+y-1)+8*r by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hk : k.val = 3*r+y+1 := by
    change (3*r+y+1)%(8*r) = _
    exact Nat.mod_eq_of_lt (by omega)
  have hE (i : Fin (8*r)) (hl : 2*r ≤ i.val) (hh : i.val < 4*r) :
      (u i).val = ((r:ℤ),(i.val:ℤ)-3*r) := by
    rw [hu]
    simp [uniformSupplyCoarseRing,not_lt.mpr hl,hh]
  have ha₀ := hE a (by change 2*r ≤ 3*r+y; omega) (by change 3*r+y < 4*r; omega)
  have hj₀ := hE j (by omega) (by omega)
  have hk₀ := hE k (by omega) (by omega)
  have he₁ : (u a).val = ((r:ℤ),(y:ℤ)) := by
    rw [ha₀]
    congr 1
    change ((3*r+y:ℕ):ℤ)-3*r = y
    push_cast
    ring
  have he₀ : (u j).val = ((r:ℤ),(y:ℤ)-1) := by
    rw [hj₀,hj]
    congr 1
    rw [Int.ofNat_sub (by omega)]
    push_cast
    ring
  have he₂ : (u k).val = ((r:ℤ),(y:ℤ)+1) := by
    rw [hk₀,hk]
    congr 1
    push_cast
    ring
  have hja := congrArg u (supply_cycle_next_previous (8*r) (by omega) a)
  obtain ⟨h₀,d₀,_,e₀⟩ := north_step (C j) (by rw [hja,he₁,he₀]; simp)
  obtain ⟨h₁,d₁,e₁,_⟩ := north_step (C a) (by change (u k).val = _; rw [he₂,he₁])
  exact ⟨a,he₁,h₀,d₀,e₀.trans hja,h₁,d₁,e₁⟩


/-- Canonical common site of the actual prescribed ring and horizontal rail,
with the two actual north-south oriented ring ports. -/
theorem uniformSupply_mesh_common_site {L m q : ℕ} {H : ℝ}
    (i : Fin m) (j : Fin q)
    {V : Set Vertex}
    {u : Fin (8*uniformSupplyRingRadius L m q H i) → V}
    (hu : ∀ k, (u k).val = uniformSupplyCoarseRing _ k)
    {v : Fin (uniformSupplyOuter L m q H - uniformSupplyInner L q H + 1) → V}
    (hv : ∀ k, (v k).val = uniformSupplyCoarseRail _ _ (j.val:ℤ) k)
    {hn : 3 ≤ 8*uniformSupplyRingRadius L m q H i}
    (C : ∀ k, UniformSupplyPatchStep (u k) (u (cycleNext _ (by omega) k))) :
    ∃ a b, u a = v b ∧ b.val = 2*i.val ∧
      (∀ k l, u k = v l → k = a ∧ l = b) ∧
      let p := cyclePrevious _ (by omega) a
      (C p).forward = true ∧ (C p).edge.val.2 = 1 ∧ (C p).edge.finish = u a ∧
      (C a).forward = true ∧ (C a).edge.val.2 = 1 ∧ (C a).edge.start = u a := by
  let r := uniformSupplyRingRadius L m q H i
  let n := uniformSupplyOuter L m q H - uniformSupplyInner L q H
  have hr := (uniformSupply_ringRadius_bounds L m q H i).1
  have hi := i.isLt
  have hy := j.isLt
  have hlarge : j.val+1 < r := by
    change j.val+1 < uniformSupplyRingRadius L m q H i
    unfold uniformSupplyInner at hr
    omega
  have hnEq : n = 2*(m-1) := by
    dsimp [n,uniformSupplyOuter]
    omega
  let b : Fin (n+1) := ⟨2*i.val,by omega⟩
  obtain ⟨a,ha,ha'⟩ := uniformSupply_ring_east_compass hu (hr := hn) C hlarge
  have hb : (v b).val = ((r:ℤ),(j.val:ℤ)) := by
    rw [hv]
    change ((uniformSupplyOuter L m q H : ℤ) - (2*i.val:ℕ), (j.val:ℤ)) = _
    congr 1
    have hh : uniformSupplyOuter L m q H - 2*i.val = r := by
      dsimp [r,uniformSupplyOuter,uniformSupplyRingRadius]
      omega
    have hle : 2*i.val ≤ uniformSupplyOuter L m q H := by
      unfold uniformSupplyOuter
      omega
    exact (Int.ofNat_sub hle).symm.trans (congrArg (fun n : ℕ => (n:ℤ)) hh)
  have hab : u a = v b := Subtype.ext (ha.trans hb.symm)
  refine ⟨a,b,hab,rfl,?_,ha'⟩
  intro k l hkl
  have he : uniformSupplyCoarseRing r k = uniformSupplyCoarseRail _ _ (j.val:ℤ) l := by
    simpa only [hu,hv] using congrArg Subtype.val hkl
  have hb' := (uniformSupply_rail_ring_contact_index L m q H i j l).mp ⟨k,he⟩
  have hbl : l = b := Fin.ext hb'
  subst l
  have ha' : (u k).val = (u a).val := congrArg Subtype.val (hkl.trans hab.symm)
  rw [hu,hu] at ha'
  exact ⟨uniformSupplyCoarseRing_injective r ha',rfl⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_ring_east_compass
#print axioms Q23.Repair.uniformSupply_mesh_common_site
