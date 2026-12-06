import RepairUniformSupplyConnector

open Set
namespace Q23.Repair

theorem uniformSupply_convex_box (x : Plane) (r : ℝ) :
    Convex ℝ (geometricBox x r) := by
  have h : geometricBox x r = Icc (x.1-r) (x.1+r) ×ˢ Icc (x.2-r) (x.2+r) := by
    ext p
    change (|p.1-x.1| ≤ r ∧ |p.2-x.2| ≤ r) ↔ _
    simp only [abs_le,mem_prod,mem_Icc]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [h]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

/-- A whole geometric box is enclosed as soon as one witness is enclosed and
the lifted shell avoids the box. This does not assume a regular lifted shape. -/
theorem uniformSupply_box_inside_of_witness (D : JordanDisk) (x : Plane) (r : ℝ)
    {p : Plane} (hp : p ∈ geometricBox x r) (hpin : p ∈ D.openDisk)
    (hclear : Disjoint (geometricBox x r) D.boundary) :
    geometricBox x r ⊆ D.openDisk := by
  intro z hz
  by_contra hzo
  have hzc : z ∉ D.closedDisk := by
    intro hc
    exact disjoint_left.mp hclear hz
      (by rw [D.boundary_eq_closed_sdiff_open]; exact ⟨hc,hzo⟩)
  have hc : p ∈ D.closedDisk := by
    rw [← D.closure_openDisk]
    exact subset_closure hpin
  exact D.connected_avoids_boundary_outside _
    (uniformSupply_convex_box x r).isPreconnected hclear ⟨z,hz,hzc⟩ hp hc

/-- Strict nesting of the irregular lifted disks follows from upper and lower
shell bounds, with a common interior witness for the outer disk. -/
theorem uniformSupply_disk_inside_of_shell_bounds (I O : JordanDisk) (x : Plane)
    (r : ℝ) (hI : I.boundary ⊆ geometricBox x r)
    (hO : Disjoint (geometricBox x r) O.boundary)
    {p : Plane} (hp : p ∈ geometricBox x r) (hpin : p ∈ O.openDisk) :
    I.closedDisk ⊆ O.openDisk :=
  (uniformSupply_disk_subset_box I x r hI).trans
    (uniformSupply_box_inside_of_witness O x r hp hpin hO)

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_box_inside_of_witness
#print axioms Q23.Repair.uniformSupply_disk_inside_of_shell_bounds
