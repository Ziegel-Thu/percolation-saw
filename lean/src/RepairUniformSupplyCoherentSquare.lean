import RepairUniformSupplyRingGluing
import RepairUniformSupplyExactCircle
import RepairUniformSupplyCoherentRings

namespace Q23.Repair

/-- Every literal square ring in the coarse patch lifts through the fixed site
trees shared with all the horizontal rails. No regularity of the local circle is assumed.
Nesting and the enclosed-side witness are separate proof obligations. -/
theorem UniformSupplyPortNetwork.lift_coherent_square_ring {ω x L m q H}
    (M : UniformSupplyPortNetwork ω x L (box (0,0) (uniformSupplyOuter L m q H)))
    (T : ∀ w, UniformSupplySiteTree M w) (hL : 1 ≤ L) (i : Fin m) (hr : 0 < uniformSupplyRingRadius L m q H i) :
    ∃ (v : Fin (8*uniformSupplyRingRadius L m q H i) →
        box (0,0) (uniformSupplyOuter L m q H))
      (hv : ∀ j, (v j).val = uniformSupplyCoarseRing _ j)
      (hn : 3 ≤ 8*uniformSupplyRingRadius L m q H i)
      (F : UniformSupplyCyclePieces M v hn) (P : UniformSupplyLatticeGraph)
      (S : EmbeddedJordanCycle P.drawing),
      (∀ e, ω (P.bond e) = true) ∧
      (P.toLatticeCircle S).isOpen ω ∧
      (∀ i,
        let j := cyclePrevious _ (by omega) i
        let inPort := ((F.step j).edge,(F.step j).forward)
        let outPort := ((F.step i).edge,!(F.step i).forward)
        ∃ (hi : UniformSupplyPatchEdge.portSite inPort = v i)
          (ho : UniformSupplyPatchEdge.portSite outPort = v i),
          endpointWalkTrace (F.localPath i) =
            uniformSupply_tree_trace (T (v i)).path ((T (v i)).portIndex inPort hi)
              ((T (v i)).portIndex outPort ho)) ∧
      S.disk.boundary = (⋃ i, endpointWalkTrace (F.localPath i)) ∪
        ⋃ i, endpointWalkTrace (F.corridorPath i) := by
  let r := uniformSupplyRingRadius L m q H i
  let v (j : Fin (8*r)) : box (0,0) (uniformSupplyOuter L m q H) :=
    ⟨uniformSupplyCoarseRing r j,uniformSupply_ring_in_coarse_patch L m q H i j⟩
  have hv : Function.Injective v := by
    intro a b hab
    exact uniformSupplyCoarseRing_injective r (congrArg Subtype.val hab)
  have hn : 3 ≤ 8*r := by change 0 < r at hr; omega
  obtain ⟨F,hF⟩ := uniformSupply_coherent_cyclePieces_exists M T hL v hn hv
    (fun j => uniformSupplyCoarseRing_adjacent r hr j)
  obtain ⟨P,S,ho,ht⟩ := F.lifted_cycle (by omega) hv
  refine ⟨v,fun _ => rfl,hn,F,P,S,ho,?_,hF,ht⟩
  intro j
  let A := S.cycle
  let C := P.toLatticeCircle S
  have ha := P.cycle_adjacent A j
  have he := (P.bond_incident ha).mpr (A.incidence j)
  have h := ho (A.edge j)
  change ω (edgeOfAdjacent _ _ ha) = true
  rwa [he] at h

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyPortNetwork.lift_coherent_square_ring
