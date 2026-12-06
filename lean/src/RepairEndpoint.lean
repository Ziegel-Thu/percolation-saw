import RepairEndpointII
import RepairEndpointIO
import RepairEndpointOI
import RepairEndpointOO

namespace Q23.Repair

/-- Disk points are either strict interior or boundary; only the parameterized
closed-disk definition is used, not an unproved planar separation assertion. -/
theorem disk_closed_subset_open_union_boundary (D : JordanDisk) :
    D.closedDisk ⊆ D.openDisk ∪ D.boundary := by
  rintro p ⟨u, rfl⟩
  by_cases hu : u.val.1 ^ 2 + u.val.2 ^ 2 < 1
  · exact Or.inl ⟨u, hu, rfl⟩
  · exact Or.inr ⟨u, le_antisymm u.property (le_of_not_gt hu), rfl⟩

/-- Lemma 4.3's actual four-case combination. The cases remain middle-layer
proof obligations; none is silently treated as a supplied geometry axiom. -/
theorem endpoint_reconnect (ω : Environment) (s : Vertex) (n : ℕ)
    (γ : SAW s n) (C : EndpointLatticeCircle) (hCopen : C.isOpen ω)
    (hstart : endpointVertexPoint (γ.vertices 0) ∉ C.disk.boundary)
    (hfinish : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hroot : endpointVertexPoint s ∈ C.disk.openDisk →
      endpointOpenRootConnection ω s C.disk) : EndpointReconnection ω γ C := by
  have hsboundary : endpointVertexPoint s ∉ C.disk.boundary := by
    simpa only [γ.start] using hstart
  have houtside (p : Plane) (hb : p ∉ C.disk.boundary) (hi : p ∉ C.disk.openDisk) :
      p ∉ C.disk.closedDisk := by
    intro hp
    exact (disk_closed_subset_open_union_boundary C.disk hp).elim hi hb
  by_cases hs : endpointVertexPoint s ∈ C.disk.openDisk
  · by_cases ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk
    · exact endpoint_reconnect_ii ω s n γ C hCopen hstart hfinish hcontacts hs ht (hroot hs)
    · exact endpoint_reconnect_io ω s n γ C hCopen hstart hfinish hcontacts hs
        (houtside _ hfinish ht) (hroot hs)
  · by_cases ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk
    · exact endpoint_reconnect_oi ω s n γ C hCopen hstart hfinish hcontacts
        (houtside _ hsboundary hs) ht
    · exact endpoint_reconnect_oo ω s n γ C hCopen hstart hfinish hcontacts
        (houtside _ hsboundary hs) (houtside _ hfinish ht)

end Q23.Repair

#print axioms Q23.Repair.disk_closed_subset_open_union_boundary
#print axioms Q23.Repair.endpoint_reconnect
