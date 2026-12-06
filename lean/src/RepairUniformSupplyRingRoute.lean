import RepairUniformSupplyCoarseMesh
import RepairUniformSupplySiteRoutes
import RepairGridCutSubcycle

namespace Q23.Repair

theorem supply_cycle_next_previous (n : ℕ) (hn : 0 < n) (i : Fin n) :
    cycleNext n hn (cyclePrevious n hn i) = i := by
  apply Fin.ext
  have hi := i.isLt
  change ((cyclePrevious n hn i).val + 1) % n = i.val
  have hp : (cyclePrevious n hn i).val = (i.val+n-1)%n := rfl
  by_cases hz : i.val = 0
  · rw [hp,hz,zero_add,Nat.mod_eq_of_lt (by omega : n-1 < n)]
    have he : n-1+1 = n := by omega
    rw [he,Nat.mod_self]
  · have he : i.val+n-1 = (i.val-1)+n := by omega
    rw [hp,he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : i.val-1 < n)]
    have he' : i.val-1+1 = i.val := by omega
    rw [he',Nat.mod_eq_of_lt hi]

private theorem supply_coarse_cycle_next_eq (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (cycleNext n hn i).val = i.val+1 ∨
      ((cycleNext n hn i).val = 0 ∧ i.val+1 = n) := by
  change (i.val+1)%n = i.val+1 ∨ ((i.val+1)%n = 0 ∧ i.val+1 = n)
  have hi := i.isLt
  by_cases hh : i.val+1 < n
  · exact Or.inl (Nat.mod_eq_of_lt hh)
  · have he : i.val+1 = n := by omega
    exact Or.inr ⟨by rw [he,Nat.mod_self],he⟩

theorem uniformSupply_cycle_no_two_step_return (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    cycleNext n (by omega) (cycleNext n (by omega) i) ≠ i := by
  intro h
  have hu := congrArg Fin.val h
  have h1 := supply_coarse_cycle_next_eq n (by omega) i
  have h2 := supply_coarse_cycle_next_eq n (by omega) (cycleNext n (by omega) i)
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega

theorem UniformSupplyPatchStep.endpoints_eq_of_edge_eq {V : Set Vertex}
    {a b c d : V} (U : UniformSupplyPatchStep a b) (W : UniformSupplyPatchStep c d)
    (h : U.edge = W.edge) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨u,du,hu,hv⟩ := U
  obtain ⟨v,dv,hw,hz⟩ := W
  change u = v at h
  subst v
  cases du <;> cases dv <;> simp_all

/-- A simple coarse cycle with at least three sites uses each corridor only
once, even though the port network stores undirected edges once. -/
theorem uniformSupply_coarse_cycle_step_injective {V : Set Vertex}
    {n : ℕ} (hn : 3 ≤ n) (v : Fin n → V) (hv : Function.Injective v)
    (U : ∀ i, UniformSupplyPatchStep (v i) (v (cycleNext n (by omega) i))) :
    Function.Injective (fun i => (U i).edge) := by
  intro i j h
  rcases (U i).endpoints_eq_of_edge_eq (U j) h with ⟨h, _⟩|⟨h₁,h₂⟩
  · exact hv h
  · have h₁ := hv h₁
    have h₂ := hv h₂
    exact ((uniformSupply_cycle_no_two_step_return n hn i) (h₂ ▸ h₁.symm)).elim

/-- The two actual open pieces attached to every site of a simple coarse
cycle. Geometry is kept attached to the original local circle/corridor. -/
structure UniformSupplyCyclePieces {ω x L V} (M : UniformSupplyPortNetwork ω x L V)
    {n : ℕ} (v : Fin n → V) (hn : 3 ≤ n) where
  step : ∀ i, UniformSupplyPatchStep (v i) (v (cycleNext n (by omega) i))
  step_injective : Function.Injective (fun i => (step i).edge)
  localLength : Fin n → ℕ
  localPath : ∀ i, SAW (M.port ((step (cyclePrevious n (by omega) i)).edge,
    (step (cyclePrevious n (by omega) i)).forward)) (localLength i)
  local_finish : ∀ i, (localPath i).vertices (Fin.last _) =
    M.port ((step i).edge,!(step i).forward)
  local_open : ∀ i, isOpenWalk ω (localPath i)
  local_trace : ∀ i, endpointWalkTrace (localPath i) ⊆ (M.circle (v i)).circle.disk.boundary
  local_positive : ∀ i, 0 < localLength i
  corridorLength : Fin n → ℕ
  corridorPath : ∀ i, SAW (M.port ((step i).edge,!(step i).forward)) (corridorLength i)
  corridor_finish : ∀ i, (corridorPath i).vertices (Fin.last _) = M.port ((step i).edge,(step i).forward)
  corridor_open : ∀ i, isOpenWalk ω (corridorPath i)
  corridor_trace : ∀ i, endpointWalkTrace (corridorPath i) = (M.connector (step i).edge).trace
  corridor_positive : ∀ i, 0 < corridorLength i

theorem uniformSupply_cyclePieces_exists {ω x L V} (M : UniformSupplyPortNetwork ω x L V)
    (hL : 8 ≤ L) {n : ℕ} (v : Fin n → V) (hn : 3 ≤ n) (hv : Function.Injective v)
    (hstep : ∀ i, latticeAdj (v i).val (v (cycleNext n (by omega) i)).val) :
    Nonempty (UniformSupplyCyclePieces M v hn) := by
  classical
  let U (i : Fin n) := Classical.choice (uniformSupply_coarse_step_exists _ _ (hstep i))
  have hU := uniformSupply_coarse_cycle_step_injective hn v hv U
  let prev := cyclePrevious n (by omega)
  have hp (i : Fin n) : prev i ≠ i := by
    intro h
    have h' := supply_cycle_next_previous n (by omega) i
    change cycleNext n (by omega) (prev i) = i at h'
    rw [h] at h'
    have hh := supply_coarse_cycle_next_eq n (by omega) i
    rw [h'] at hh
    have hi := i.isLt
    omega
  have hl (i : Fin n) : UniformSupplyPatchEdge.portSite ((U (prev i)).edge,
      (U (prev i)).forward) = v i := by
    rw [(U (prev i)).finish_port_site]
    exact congrArg v (supply_cycle_next_previous n (by omega) i)
  have hr (i : Fin n) : UniformSupplyPatchEdge.portSite ((U i).edge,!(U i).forward) = v i :=
    (U i).start_port_site
  have hne (i : Fin n) : ((U (prev i)).edge,(U (prev i)).forward) ≠
      ((U i).edge,!(U i).forward) :=
    fun he => hp i (hU (congrArg Prod.fst he))
  choose m P hfin hO hTrace hPos using
    fun i => M.route_between_site_ports hL (v i) _ _ (hl i) (hr i)
  choose d Q hPos' hFin' hO' hTrace' using fun i => (U i).actual_route M
  exact ⟨⟨U,hU,m,P,hfin,hO,hTrace,fun i => hPos i (hne i),d,Q,hFin',hO',hTrace',hPos'⟩⟩

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_cycle_no_two_step_return
#print axioms Q23.Repair.uniformSupply_coarse_cycle_step_injective
#print axioms Q23.Repair.uniformSupply_cyclePieces_exists
