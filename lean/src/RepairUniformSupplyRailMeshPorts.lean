import RepairUniformSupplyRailRoute

namespace Q23.Repair

/-- For the literal horizontal rail choose the north circle port at each
boundary end, exactly as in the mesh construction. Its actual directed
interior steps all use westward corridors. -/
theorem uniformSupply_rail_mesh_ports (L m q : ℕ) (H : ℝ) (j : Fin q) :
    let a := uniformSupplyInner L q H
    let b := uniformSupplyOuter L m q H
    let V := box (0,0) b
    ∃ v : Fin (b-a+1) → V, ∃ F : UniformSupplyLinearPorts v,
      (∀ i, (v i).val = uniformSupplyCoarseRail a b (j.val:ℤ) i) ∧
      F.startPort.1.val.2 = 1 ∧ F.startPort.2 = false ∧
      F.endPort.1.val.2 = 1 ∧ F.endPort.2 = false ∧
      (∀ i, (F.step i).edge.val.2 = 0 ∧ (F.step i).forward = false) := by
  intro a b V
  have hj := j.isLt
  have ha : a ≤ b := by dsimp only [a,b]; unfold uniformSupplyOuter; omega
  have hy : j.val+1 ≤ b := by
    have h0 : j.val+1 ≤ a := by dsimp only [a]; unfold uniformSupplyInner; omega
    omega
  let v (i : Fin (b-a+1)) : V :=
    ⟨uniformSupplyCoarseRail a b (j.val:ℤ) i,uniformSupply_rail_in_coarse_patch L m q H j i⟩
  have hadj (i : Fin (b-a)) : uniformSupplyUnitEnd (v i.succ).val 0 = (v i.castSucc).val := by
    apply Prod.ext
    · change (b:ℤ)-(i.val+1:ℕ)+1 = (b:ℤ)-i.val
      push_cast
      ring
    · rfl
  let steps (i : Fin (b-a)) : UniformSupplyPatchStep (v i.castSucc) (v i.succ) := by
    let e : UniformSupplyPatchEdge V := ⟨((v i.succ).val,0),(v i.succ).property,
      by rw [hadj]; exact (v i.castSucc).property⟩
    exact ⟨e,false,Subtype.ext (hadj i),rfl⟩
  have up_mem (i : Fin (b-a+1)) : uniformSupplyUnitEnd (v i).val 1 ∈ V := by
    have h := uniformSupplyCoarseRail_fst_bounds a b ha (j.val:ℤ) i
    change |((uniformSupplyCoarseRail a b (j.val:ℤ) i).1:ℝ) - ((0:ℤ):ℝ)| ≤ b ∧
      |(((j.val:ℤ)+1:ℤ):ℝ) - ((0:ℤ):ℝ)| ≤ b
    simp only [Int.cast_zero,sub_zero,abs_le]
    have ha' : (0:ℤ) ≤ (uniformSupplyCoarseRail a b (j.val:ℤ) i).1 := by omega
    have h₁ : (0:ℝ) ≤ ((uniformSupplyCoarseRail a b (j.val:ℤ) i).1:ℝ) := by exact_mod_cast ha'
    have h₂ : ((uniformSupplyCoarseRail a b (j.val:ℤ) i).1:ℝ) ≤ (b:ℝ) := by exact_mod_cast h.2
    have h₃ : (j.val:ℝ) + 1 ≤ (b:ℝ) := by exact_mod_cast hy
    refine ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) b],h₂⟩,?_⟩
    push_cast
    refine ⟨?_,h₃⟩
    linarith [Nat.cast_nonneg (α := ℝ) j.val, Nat.cast_nonneg (α := ℝ) b]
  let north (i : Fin (b-a+1)) : UniformSupplyPatchEdge V :=
    ⟨((v i).val,1),(v i).property,up_mem i⟩
  let F : UniformSupplyLinearPorts v :=
    ⟨steps,(north 0,false),rfl,(north (Fin.last _),false),rfl⟩
  exact ⟨v,F,fun _ => rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_rail_mesh_ports
