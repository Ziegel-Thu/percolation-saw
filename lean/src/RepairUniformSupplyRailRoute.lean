import RepairUniformSupplyPathGluing
import RepairUniformSupplyCoherentRings

open Set
namespace Q23.Repair

/-- Coarse rail site ports. At the two ends the route begins and ends at the
specified boundary-circle port; interior sites use exactly the two incident
rail corridors. -/
structure UniformSupplyLinearPorts {V : Set Vertex} {n : ℕ} (v : Fin (n+1) → V) where
  step : ∀ i : Fin n, UniformSupplyPatchStep (v i.castSucc) (v i.succ)
  startPort : UniformSupplyPatchEdge V × Bool
  startSite : UniformSupplyPatchEdge.portSite startPort = v 0
  endPort : UniformSupplyPatchEdge V × Bool
  endSite : UniformSupplyPatchEdge.portSite endPort = v (Fin.last n)

noncomputable def UniformSupplyLinearPorts.inPort {V : Set Vertex} {n : ℕ} {v : Fin (n+1) → V}
    (F : UniformSupplyLinearPorts v) (i : Fin (n+1)) : UniformSupplyPatchEdge V × Bool :=
  if h : i.val = 0 then F.startPort else
    let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
    ((F.step j).edge,(F.step j).forward)

noncomputable def UniformSupplyLinearPorts.outPort {V : Set Vertex} {n : ℕ} {v : Fin (n+1) → V}
    (F : UniformSupplyLinearPorts v) (i : Fin (n+1)) : UniformSupplyPatchEdge V × Bool :=
  if h : i.val < n then
    ((F.step ⟨i.val,h⟩).edge,!(F.step ⟨i.val,h⟩).forward)
  else F.endPort

theorem UniformSupplyLinearPorts.inPort_succ {V : Set Vertex} {n : ℕ} {v : Fin (n+1) → V}
    (F : UniformSupplyLinearPorts v) (i : Fin n) :
    F.inPort i.succ = ((F.step i).edge,(F.step i).forward) := by
  unfold UniformSupplyLinearPorts.inPort
  rw [dif_neg (by change i.val+1 ≠ 0; omega)]
  congr 2 <;> apply Fin.ext <;> simp

theorem UniformSupplyLinearPorts.outPort_castSucc {V : Set Vertex} {n : ℕ} {v : Fin (n+1) → V}
    (F : UniformSupplyLinearPorts v) (i : Fin n) :
    F.outPort i.castSucc = ((F.step i).edge,!(F.step i).forward) := by
  unfold UniformSupplyLinearPorts.outPort
  rw [dif_pos (show i.castSucc.val < n from i.isLt)]
  rfl

theorem UniformSupplyLinearPorts.inPort_site {V : Set Vertex} {n : ℕ} {v : Fin (n+1) → V}
    (F : UniformSupplyLinearPorts v) (i : Fin (n+1)) :
    UniformSupplyPatchEdge.portSite (F.inPort i) = v i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [UniformSupplyLinearPorts.inPort] using F.startSite
  · rw [F.inPort_succ]
    exact (F.step j).finish_port_site

theorem UniformSupplyLinearPorts.outPort_site {V : Set Vertex} {n : ℕ} {v : Fin (n+1) → V}
    (F : UniformSupplyLinearPorts v) (i : Fin (n+1)) :
    UniformSupplyPatchEdge.portSite (F.outPort i) = v i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [UniformSupplyLinearPorts.outPort] using F.endSite
  · rw [F.outPort_castSucc]
    exact (F.step j).start_port_site

theorem uniformSupply_coarse_linear_step_injective {V : Set Vertex}
    {n : ℕ} (v : Fin (n+1) → V) (hv : Function.Injective v) (F : UniformSupplyLinearPorts v) :
    Function.Injective (fun i => (F.step i).edge) := by
  intro i j h
  rcases (F.step i).endpoints_eq_of_edge_eq (F.step j) h with ⟨h, _⟩|⟨h₁,h₂⟩
  · exact Fin.castSucc_injective _ (hv h)
  · have h₁' := congrArg Fin.val (hv h₁)
    have h₂' := congrArg Fin.val (hv h₂)
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁' h₂'
    omega

/-- One choice of all positive or singleton local tree intervals and all
positively long corridor SAWs for a literal coarse rail. -/
structure UniformSupplyLinearPieces {ω x L V} (M : UniformSupplyPortNetwork ω x L V)
    {n : ℕ} {v : Fin (n+1) → V} (F : UniformSupplyLinearPorts v)
    (T : ∀ w, UniformSupplySiteTree M w) where
  localLength : Fin (n+1) → ℕ
  localPath : ∀ i, SAW (M.port (F.inPort i)) (localLength i)
  local_finish : ∀ i, (localPath i).vertices (Fin.last _) = M.port (F.outPort i)
  local_open : ∀ i, isOpenWalk ω (localPath i)
  local_trace : ∀ i, endpointWalkTrace (localPath i) =
    uniformSupply_tree_trace (T (v i)).path
      ((T (v i)).portIndex (F.inPort i) (F.inPort_site i))
      ((T (v i)).portIndex (F.outPort i) (F.outPort_site i))
  local_boundary : ∀ i, endpointWalkTrace (localPath i) ⊆ (M.circle (v i)).circle.disk.boundary
  corridorLength : Fin n → ℕ
  corridorPath : ∀ i, SAW (M.port ((F.step i).edge,!(F.step i).forward)) (corridorLength i)
  corridor_finish : ∀ i, (corridorPath i).vertices (Fin.last _) =
    M.port ((F.step i).edge,(F.step i).forward)
  corridor_open : ∀ i, isOpenWalk ω (corridorPath i)
  corridor_trace : ∀ i, endpointWalkTrace (corridorPath i) = (M.connector (F.step i).edge).trace
  corridor_positive : ∀ i, 0 < corridorLength i

theorem uniformSupply_linear_pieces_exists {ω x L V} (M : UniformSupplyPortNetwork ω x L V)
    (T : ∀ w, UniformSupplySiteTree M w) (hL : 1 ≤ L)
    {n : ℕ} {v : Fin (n+1) → V} (F : UniformSupplyLinearPorts v) :
    Nonempty (UniformSupplyLinearPieces M F T) := by
  classical
  choose m P hfin ho htrace hb _ using fun i =>
    (T (v i)).route_between_ports hL _ _ (F.inPort_site i) (F.outPort_site i)
  choose d W hp hfin' ho' ht using fun i => (F.step i).actual_route M
  exact ⟨⟨m,P,hfin,ho,htrace,hb,d,W,hfin',ho',ht,hp⟩⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_coarse_linear_step_injective
#print axioms Q23.Repair.uniformSupply_linear_pieces_exists
