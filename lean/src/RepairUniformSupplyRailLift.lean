import RepairUniformSupplyRailGluing
import RepairUniformSupplyRailMeshPorts

open Set
namespace Q23.Repair

/-- The physical open rail of the prescribed coarse patch, using the SAME
site-tree family as the lifted rings. Its endpoints are the north ports of
the outermost and innermost ring sites before the prescribed trimming. -/
theorem UniformSupplyPortNetwork.lift_horizontal_rail {ω x L m q H}
    (M : UniformSupplyPortNetwork ω x L (box (0,0) (uniformSupplyOuter L m q H)))
    (T : ∀ w, UniformSupplySiteTree M w) (hL : 1 ≤ L) (j : Fin q) :
    let a := uniformSupplyInner L q H
    let b := uniformSupplyOuter L m q H
    let V := box (0,0) b
    ∃ v : Fin (b-a+1) → V, ∃ F : UniformSupplyLinearPorts v,
      (∀ i, (v i).val = uniformSupplyCoarseRail a b (j.val:ℤ) i) ∧
      F.startPort.1.val.2 = 1 ∧ F.startPort.2 = false ∧
      F.endPort.1.val.2 = 1 ∧ F.endPort.2 = false ∧
      (∀ i, (F.step i).edge.val.2 = 0 ∧ (F.step i).forward = false) ∧
      ∃ R : UniformSupplyLinearPieces M F T,
      ∃ d : ℕ, ∃ P : SAW (M.port F.startPort) d, isOpenWalk ω P ∧
        P.vertices (Fin.last d) = M.port F.endPort ∧
        endpointWalkTrace P = (⋃ i, endpointWalkTrace (R.localPath i)) ∪
          ⋃ i, endpointWalkTrace (R.corridorPath i) := by
  intro a b V
  obtain ⟨v,F,hv,hS₁,hS₂,hE₁,hE₂,hSteps⟩ := uniformSupply_rail_mesh_ports L m q H j
  have hinj : Function.Injective v := by
    intro i k h
    have he := congrArg Subtype.val h
    rw [hv,hv] at he
    exact uniformSupplyCoarseRail_injective a b _ he
  obtain ⟨R⟩ := uniformSupply_linear_pieces_exists M T hL F
  obtain ⟨d,P,ho,hfin,ht⟩ := R.lifted_path hL hinj
  have hs : F.inPort 0 = F.startPort := by simp [UniformSupplyLinearPorts.inPort]
  have he : F.outPort (Fin.last (b-a)) = F.endPort := by
    unfold UniformSupplyLinearPorts.outPort
    rw [dif_neg (by
      change ¬ b-a < uniformSupplyOuter L m q H - uniformSupplyInner L q H
      dsimp only [a,b]; omega)]
  rw [he] at hfin
  have hd : M.port (F.inPort 0) = M.port F.startPort := congrArg M.port hs
  let Q : SAW (M.port F.startPort) d := hd ▸ P
  refine ⟨v,F,hv,hS₁,hS₂,hE₁,hE₂,hSteps,R,d,Q,?_⟩
  generalize M.port F.startPort = u at hd Q ⊢
  cases hd
  exact ⟨ho,hfin,ht⟩

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyPortNetwork.lift_horizontal_rail
