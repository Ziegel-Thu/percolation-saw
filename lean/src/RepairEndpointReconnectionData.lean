import RepairEndpointData

namespace Q23.Repair

/-- The conclusion of Lemma 4.3, retaining whole-edge edit control. -/
def EndpointReconnection (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) : Prop :=
  ∃ m : ℕ, ∃ η : SAW s m,
    (∀ e : Edge, endpointStrictlyOutside C.disk e →
      (e ∈ walkEdges η ↔ e ∈ walkEdges γ)) ∧
    (∀ e : Edge, e ∈ walkEdges η → endpointEdgeTrace e ⊆ C.disk.closedDisk →
      ω e = true) ∧ endpointChangesWithin C.disk γ η

end Q23.Repair
