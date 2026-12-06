import RepairUniformSupplyNestedBoundaries
import RepairUniformSupplyRingRailContactRealized
import RepairUniformSupplyDistinctRails

open Set
namespace Q23.Repair

/-- Literal deterministic coarse patch proof: open nested square lifts
and chronologically clipped horizontal rails, all sharing one port-tree
network. This is the exact finite-patch child of the original theorem. -/
theorem uniform_supply_patch_lift_actual : UniformSupplyPatchLift := by
  classical
  refine ⟨8,?_⟩
  intro L h8 hL hdiv ω x H hH m q hm hq hgood
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  let V := box (0,0) (uniformSupplyOuter L (k+2) q H)
  obtain ⟨M⟩ := uniformSupply_port_network_exists ω x L hL V hgood
  let T (w : V) := M.siteTrees h8 w
  obtain ⟨C,hnest,hCore,hBound⟩ := M.nested_rings_exists T hL (by omega) hH
  choose v hv F R s d hd Q hQ hAnn hO hI hSub hCon f hf hmem using
    fun j : Fin q => M.realized_rail_exists T hL C j
  let O := (C 0).circle.disk
  let I := (C (Fin.last (k+1))).circle.disk
  have hC (a b : Fin (k+2)) (hab : a.val < b.val) :
      (C b).circle.disk.closedDisk ⊆ (C a).circle.disk.openDisk := hnest a b hab
  have hD : ∀ i j, i ≠ j → Disjoint (endpointWalkTrace (Q i)) (endpointWalkTrace (Q j)) := by
    intro i j hij
    apply Disjoint.mono (hSub i) (hSub j)
    apply (R i).cross_route_trace_disjoint (R j) hL
    intro a b he
    have hh := congrArg Subtype.val he
    rw [hv,hv] at hh
    have h' : (i.val:ℤ) = (j.val:ℤ) := congrArg Prod.snd hh
    exact hij (Fin.ext (by exact_mod_cast h'))
  have hStart (j : Fin q) : endpointVertexPoint (s j) ∈ O.boundary := by
    have hh : endpointVertexPoint (s j) ∈ endpointWalkTrace (Q j) ∩ O.boundary := by
      rw [hO]
      exact mem_singleton _
    exact hh.2
  have hEnd (j : Fin q) : endpointVertexPoint ((Q j).vertices (Fin.last (d j))) ∈ I.boundary := by
    have hh : endpointVertexPoint ((Q j).vertices (Fin.last (d j))) ∈
        endpointWalkTrace (Q j) ∩ I.boundary := by
      rw [hI]
      exact mem_singleton _
    exact hh.2
  let Native : UniformSupplyNativeBand ω (k+2) q :=
    { m_ge_two := by omega
      C := fun i => (C i).circle
      s := s
      n := d
      W := Q
      outer := O
      inner := I
      outer_eq := fun i hi => by
        have he : i = 0 := Fin.ext hi
        subst i; rfl
      inner_eq := fun i hi => by
        have he : i = Fin.last (k+1) := Fin.ext (by change i.val = k+1; omega)
        subst i; rfl
      inner_inside := hC 0 (Fin.last (k+1)) (by simp)
      circle_open := fun i => (C i).isOpen
      rail_open := hQ
      nested := hC
      circle_inside := by
        intro i
        exact uniformSupply_nested_boundary_in_annulus (by omega) (fun i => (C i).circle) hC i
      rail_inside := hAnn
      rail_positive := hd
      rail_disjoint := hD
      start_outer := hStart
      finish_inner := hEnd
      contact_connected := by
        intro i j
        rw [inter_comm]
        exact hCon j i
      contact_order := by
        intro j
        exact ⟨f j,hmem j,fun i k h => hf j h⟩
      outer_contact := by
        intro j
        rw [inter_comm]
        exact hO j
      inner_contact := by
        intro j
        rw [inter_comm]
        exact hI j }
  obtain ⟨B,hOpen,hO',hI'⟩ := Native.exists_physical_band
  change B.annulus.outer = O at hO'
  change B.annulus.inner = I at hI'
  refine ⟨B,hOpen,?_,?_⟩
  · change geometricBox (latticePoint x) H ⊆ B.annulus.inner.openDisk
    rw [hI']
    exact hCore _
  · rw [hO']
    exact hBound _

end Q23.Repair
#print axioms Q23.Repair.uniform_supply_patch_lift_actual
