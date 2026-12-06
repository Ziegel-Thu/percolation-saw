import RepairUniformSupplyPatchSteps

open Set
namespace Q23.Repair

theorem UniformSupplyPatchStep.start_port_site {V : Set Vertex}
    {a b : V} (U : UniformSupplyPatchStep a b) :
    UniformSupplyPatchEdge.portSite (U.edge,!U.forward) = a := by
  cases U with
  | mk e f hs hf => cases f <;> exact hs

theorem UniformSupplyPatchStep.finish_port_site {V : Set Vertex}
    {a b : V} (U : UniformSupplyPatchStep a b) :
    UniformSupplyPatchEdge.portSite (U.edge,U.forward) = b := by
  cases U with
  | mk e f hs hf => cases f <;> exact hf

theorem UniformSupplyPortNetwork.site_port_on_boundary {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (e : UniformSupplyPatchEdge V × Bool) :
    endpointVertexPoint (N.port e) ∈ (N.circle (UniformSupplyPatchEdge.portSite e)).circle.disk.boundary := by
  obtain ⟨e,b⟩ := e
  have h := uniformSupply_section_ports_boundary (N.connector e).walk (N.connector e).s (N.connector e).t
    (N.connector e).st (N.circle e.start).circle.disk (N.circle e.finish).circle.disk
    (N.connector e).left_contact (N.connector e).right_contact
  cases b
  · exact h.1
  · exact h.2

theorem uniformSupply_site_tree_trace_boundary
    {C : EndpointLatticeCircle} {v : Vertex} {d : ℕ} (P : SAW v d)
    (hV : Set.range P.vertices ⊆ Set.range C.vertex)
    (hE : ∀ e ∈ walkEdges P, ∃ j : Fin C.length,
      e = edgeOfAdjacent (C.vertex j)
        (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) j))
        (C.adjacent j)) :
    endpointWalkTrace P ⊆ C.disk.boundary := by
  intro p hp
  rcases hp with ⟨i,_,_,rfl⟩ | ⟨i,_,_,hi⟩
  · obtain ⟨j,hj⟩ := hV ⟨i,rfl⟩
    rw [← hj]
    exact C.vertex_on_boundary j
  · let e := edgeOfAdjacent (P.vertices i.castSucc) (P.vertices i.succ) (P.adjacent i)
    have hem : e ∈ walkEdges P :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,hj⟩ := hE e hem
    have hh : p ∈ endpointEdgeTrace e :=
      ⟨P.vertices i.castSucc,P.vertices i.succ,rfl,hi⟩
    rw [hj] at hh
    exact C.edgeTrace_boundary j hh

/-- Two actual port labels at the same physical site are linked by a genuine
open subpath in the local spanning path, with its full trace on that one circle. -/
theorem UniformSupplyPortNetwork.route_between_site_ports {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) (hL : 8 ≤ L) (w : V)
    (e f : UniformSupplyPatchEdge V × Bool)
    (hes : UniformSupplyPatchEdge.portSite e = w)
    (hfs : UniformSupplyPatchEdge.portSite f = w) :
    ∃ m : ℕ, ∃ P : SAW (M.port e) m,
      P.vertices (Fin.last m) = M.port f ∧ isOpenWalk ω P ∧
      endpointWalkTrace P ⊆ (M.circle w).circle.disk.boundary ∧
      (e ≠ f → 0 < m) := by
  let C := (M.circle w).circle
  obtain ⟨k,d,T,_,_,hTV,hTO,_,hTE⟩ := M.local_open_spanning_path hL w
  have hport (g : UniformSupplyPatchEdge V × Bool) (hg : UniformSupplyPatchEdge.portSite g = w) :
      ∃ i, T.vertices i = M.port g := by
    change M.port g ∈ range T.vertices
    rw [hTV]
    have h := M.site_port_on_boundary g
    rw [hg] at h
    exact C.lattice_boundary_vertex _ h
  obtain ⟨a,ha⟩ := hport e hes
  obtain ⟨b,hb⟩ := hport f hfs
  obtain ⟨m,P,hfin,ho,ht,hpos⟩ := uniformSupply_actual_tree_piece T hTO a b
  have hTB : endpointWalkTrace T ⊆ C.disk.boundary :=
    uniformSupply_site_tree_trace_boundary T hTV.le (fun e he => by
      obtain ⟨j,_,hj⟩ := hTE e he
      exact ⟨j,hj⟩)
  have hPB : endpointWalkTrace P ⊆ C.disk.boundary := by
    rw [ht]
    intro p hp
    apply hTB
    rcases hp with ⟨i,_,_,h⟩|⟨i,_,_,h⟩
    · exact Or.inl ⟨i,Nat.zero_le _,by have := i.isLt; omega,h⟩
    · exact Or.inr ⟨i,Nat.zero_le _,i.isLt,h⟩
  have hm : e ≠ f → 0 < m := by
    intro h
    apply hpos
    intro hab
    apply h (M.ports_injective (by omega) (ha.symm.trans ((congrArg T.vertices hab).trans hb)))
  let P' : SAW (M.port e) m := ha ▸ P
  refine ⟨m,P',?_,?_,?_,hm⟩
  all_goals
    generalize M.port e = v at ha P' ⊢
    cases ha
  · exact hfin.trans hb
  · exact ho
  · exact hPB

end Q23.Repair

#print axioms Q23.Repair.UniformSupplyPortNetwork.route_between_site_ports
