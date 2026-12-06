import RepairUniformSupplyCoherentTrees
import RepairUniformSupplySquareLift

open Set
namespace Q23.Repair

/-- The actual directed local route on the selected shared spanning path.
In particular the entire trace is the named closed index interval. -/
theorem UniformSupplySiteTree.route_between_ports {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {w : V} (T : UniformSupplySiteTree M w)
    (hL : 1 ≤ L) (e f : UniformSupplyPatchEdge V × Bool)
    (he : UniformSupplyPatchEdge.portSite e = w)
    (hf : UniformSupplyPatchEdge.portSite f = w) :
    ∃ m : ℕ, ∃ P : SAW (M.port e) m,
      P.vertices (Fin.last m) = M.port f ∧ isOpenWalk ω P ∧
      endpointWalkTrace P = uniformSupply_tree_trace T.path (T.portIndex e he) (T.portIndex f hf) ∧
      endpointWalkTrace P ⊆ (M.circle w).circle.disk.boundary ∧
      (e ≠ f → 0 < m) := by
  let a := T.portIndex e he
  let b := T.portIndex f hf
  have ha : T.path.vertices a = M.port e := T.portIndex_spec _ _
  have hb : T.path.vertices b = M.port f := T.portIndex_spec _ _
  obtain ⟨m,P,hfin,ho,ht,hpos⟩ := uniformSupply_actual_tree_piece T.path T.isOpen a b
  have hPB : endpointWalkTrace P ⊆ (M.circle w).circle.disk.boundary := by
    rw [ht]
    intro p hp
    apply T.trace_boundary
    rcases hp with ⟨i,_,_,hh⟩|⟨i,_,_,hh⟩
    · exact Or.inl ⟨i,Nat.zero_le _,by have := i.isLt; omega,hh⟩
    · exact Or.inr ⟨i,Nat.zero_le _,i.isLt,hh⟩
  have hm : e ≠ f → 0 < m := by
    intro h
    apply hpos
    intro hab
    apply h (M.ports_injective hL (ha.symm.trans ((congrArg T.path.vertices hab).trans hb)))
  let P' : SAW (M.port e) m := ha ▸ P
  refine ⟨m,P',?_,?_,?_,?_,hm⟩
  all_goals
    generalize M.port e = u at ha P' ⊢
    cases ha
  · exact hfin.trans hb
  · exact ho
  · exact ht
  · exact hPB

/-- Every cycle represented here uses exactly the SAME given per-site choice
as other coarse cycles or rails on the patch. -/
theorem uniformSupply_coherent_cyclePieces_exists {ω x L V} (M : UniformSupplyPortNetwork ω x L V)
    (T : ∀ w, UniformSupplySiteTree M w) (hL : 1 ≤ L)
    {n : ℕ} (v : Fin n → V) (hn : 3 ≤ n) (hv : Function.Injective v)
    (hstep : ∀ i, latticeAdj (v i).val (v (cycleNext n (by omega) i)).val) :
    ∃ F : UniformSupplyCyclePieces M v hn, ∀ i,
      let j := cyclePrevious n (by omega) i
      let inPort := ((F.step j).edge,(F.step j).forward)
      let outPort := ((F.step i).edge,!(F.step i).forward)
      ∃ (hi : UniformSupplyPatchEdge.portSite inPort = v i)
        (ho : UniformSupplyPatchEdge.portSite outPort = v i),
        endpointWalkTrace (F.localPath i) =
          uniformSupply_tree_trace (T (v i)).path ((T (v i)).portIndex inPort hi)
            ((T (v i)).portIndex outPort ho) := by
  classical
  let U (i : Fin n) := Classical.choice (uniformSupply_coarse_step_exists _ _ (hstep i))
  have hU := uniformSupply_coarse_cycle_step_injective hn v hv U
  let prev := cyclePrevious n (by omega)
  have hp (i : Fin n) : prev i ≠ i := by
    intro h
    have h' := supply_cycle_next_previous n (by omega) i
    change cycleNext n (by omega) (prev i) = i at h'
    rw [h] at h'
    exact uniformSupply_cycle_no_two_step_return n hn i
      (by rw [show cycleNext n (by omega) i = i from h', h'])
  have hl (i : Fin n) : UniformSupplyPatchEdge.portSite ((U (prev i)).edge,
      (U (prev i)).forward) = v i := by
    rw [(U (prev i)).finish_port_site]
    exact congrArg v (supply_cycle_next_previous n (by omega) i)
  have hr (i : Fin n) : UniformSupplyPatchEdge.portSite ((U i).edge,!(U i).forward) = v i :=
    (U i).start_port_site
  have hne (i : Fin n) : ((U (prev i)).edge,(U (prev i)).forward) ≠
      ((U i).edge,!(U i).forward) :=
    fun he => hp i (hU (congrArg Prod.fst he))
  choose m P hfin hO hIndexTrace hTrace hPos using
    fun i => (T (v i)).route_between_ports hL _ _ (hl i) (hr i)
  choose d Q hPos' hFin' hO' hTrace' using fun i => (U i).actual_route M
  let F : UniformSupplyCyclePieces M v hn :=
    ⟨U,hU,m,P,hfin,hO,hTrace,fun i => hPos i (hne i),d,Q,hFin',hO',hTrace',hPos'⟩
  exact ⟨F,fun i => ⟨hl i,hr i,hIndexTrace i⟩⟩

end Q23.Repair
#print axioms Q23.Repair.UniformSupplySiteTree.route_between_ports
#print axioms Q23.Repair.uniformSupply_coherent_cyclePieces_exists
