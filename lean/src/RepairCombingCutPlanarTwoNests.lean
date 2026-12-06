import RepairCombingCutIsolatedMarker

open Set
namespace Q23.Repair

/-- A genuine finite family of nested Jordan graph cycles, independent of
the choice of a marker. The order is inside to outside. -/
structure AnnularUnmarkedNestedFamily {H : FiniteMultigraph} (d : LocalDrawing H)
    (r : ℕ) where
  circle : Fin (r+1) → EmbeddedJordanCycle d
  nested : ∀ i j, i.val < j.val → (circle i).disk.closedDisk ⊆ (circle j).disk.openDisk
  disjoint : ∀ i j, i ≠ j → Disjoint (circle i).cycle.vertexSet (circle j).cycle.vertexSet

def AnnularUnmarkedNestedFamily.marked {H : FiniteMultigraph}
    {d : LocalDrawing H} {r : ℕ} (F : AnnularUnmarkedNestedFamily d r)
    (u : Plane) (hu : u ∉ (F.circle (Fin.last r)).disk.closedDisk) :
    AnnularMarkedNestedFamily d r u :=
  ⟨F.circle,F.nested,F.disjoint,hu⟩

/-- In the one-mark case an arbitrary point can lie in at most one of two
disjoint outer disks. Select a complete actual nest without changing it. -/
theorem marked_nest_of_disjoint_two_nests {H : FiniteMultigraph}
    {d : LocalDrawing H} {r : ℕ} (F Q : AnnularUnmarkedNestedFamily d r)
    (h : Disjoint (F.circle (Fin.last r)).disk.closedDisk
      (Q.circle (Fin.last r)).disk.closedDisk) (u : Plane) :
    Nonempty (AnnularMarkedNestedFamily d r u) := by
  by_cases hu : u ∈ (F.circle (Fin.last r)).disk.closedDisk
  · exact ⟨Q.marked u (fun hq => disjoint_left.mp h hu hq)⟩
  · exact ⟨F.marked u hu⟩

/-- This is the still-conditional two-nest intermediate alternative in
Adler et al., Lemma 1. Its bag bound counts vertices, not width minus one. -/
def FiniteSimplePlanarTwoNestExtraction : Prop :=
  ∀ (H : FiniteMultigraph) (d : LocalDrawing H), SimpleFiniteGraph H → d.localEdges = univ →
    ∀ (r : ℕ), 0 < r →
      (∃ (N : Type) (_ : PartialOrder N), Nonempty (AnnularSectionBags H (18*(r+1)+1) N)) ∨
      ∃ F Q : AnnularUnmarkedNestedFamily d r,
        Disjoint (F.circle (Fin.last r)).disk.closedDisk (Q.circle (Fin.last r)).disk.closedDisk

/-- Exact reduction of the one-marker alternative to two disjoint proven
nests or real bags; it is not a proof of the two-nest alternative itself. -/
theorem finiteSimpleMarkedPlanarExtraction_of_two_nests
    (h : FiniteSimplePlanarTwoNestExtraction) : FiniteSimpleMarkedPlanarExtraction := by
  intro H d hsimple hfull r hr u
  rcases h H d hsimple hfull r hr with hb | ⟨F,Q,hFQ⟩
  · exact Or.inl hb
  · exact Or.inr (marked_nest_of_disjoint_two_nests F Q hFQ (d.vertexPoint u))

private theorem JordanDisk.boundary_subset_closed_for_nests (D : JordanDisk) :
    D.boundary ⊆ D.closedDisk := by
  rw [D.boundary_eq_closed_sdiff_open]
  exact sdiff_subset

private theorem JordanDisk.boundary_isConnected_for_nests (D : JordanDisk) :
    IsConnected D.boundary := by
  exact Q23.External.planeHomeomorph.isConnected_preimage.mp D.boundary_isJordanCurve.isConnected

/-- In the paper's two-nest alternative one need only know that each outer
curve lies on the exterior side of the other. Disjoint boundaries plus a
single exterior witness in each is equivalent to that mutual exterior
condition; disjointness of the entire closed interiors then follows by
Jordan separation. -/
theorem JordanDisk.closedDisk_disjoint_of_boundary_exterior_witnesses (D E : JordanDisk)
    (hb : Disjoint D.boundary E.boundary)
    (hwD : ∃ p ∈ D.boundary, p ∉ E.closedDisk)
    (hwE : ∃ p ∈ E.boundary, p ∉ D.closedDisk) :
    Disjoint D.closedDisk E.closedDisk := by
  have hE : E.boundary ⊆ D.closedDiskᶜ := D.connected_avoids_boundary_outside E.boundary
    E.boundary_isConnected_for_nests.isPreconnected hb.symm hwE
  have hav : Disjoint D.closedDisk E.boundary :=
    disjoint_left.mpr fun _ hp hq => hE hq hp
  have hPc : IsPreconnected D.closedDisk := by
    rw [← D.closure_openDisk]
    exact D.openDisk_isConnected.isPreconnected.closure
  have hD := E.connected_avoids_boundary_outside D.closedDisk hPc hav
    (by obtain ⟨p,hp,he⟩ := hwD; exact ⟨p,D.boundary_subset_closed_for_nests hp,he⟩)
  exact disjoint_left.mpr fun _ hp hq => hD hp hq

/-- A practical equivalent test when the witnesses are arbitrary points in
the respective closed disks: disjoint curves and incomparable closed
interiors force disjoint closed interiors. -/
theorem JordanDisk.closedDisk_disjoint_of_disjoint_boundary_incomparable (D E : JordanDisk)
    (hb : Disjoint D.boundary E.boundary)
    (hDE : ¬ D.closedDisk ⊆ E.closedDisk) (hED : ¬ E.closedDisk ⊆ D.closedDisk) :
    Disjoint D.closedDisk E.closedDisk := by
  apply D.closedDisk_disjoint_of_boundary_exterior_witnesses E hb
  · exact not_subset.mp (fun h => hDE (D.closedDisk_subset_of_boundary_subset E h))
  · exact not_subset.mp (fun h => hED (E.closedDisk_subset_of_boundary_subset D h))

/-- Convenient exact paper vocabulary: mutual open-exterior placement of
the two outer cycles suffices, without a separate closed-disk certificate. -/
theorem JordanDisk.closedDisk_disjoint_of_boundaries_mutually_exterior (D E : JordanDisk)
    (hDE : D.boundary ⊆ E.closedDiskᶜ) (hED : E.boundary ⊆ D.closedDiskᶜ) :
    Disjoint D.closedDisk E.closedDisk := by
  apply D.closedDisk_disjoint_of_boundary_exterior_witnesses E
  · exact disjoint_left.mpr fun _ hd he => hDE hd (E.boundary_subset_closed_for_nests he)
  · obtain ⟨p,hp⟩ := D.boundary_isConnected_for_nests.nonempty
    exact ⟨p,hp,hDE hp⟩
  · obtain ⟨p,hp⟩ := E.boundary_isConnected_for_nests.nonempty
    exact ⟨p,hp,hED hp⟩

theorem marked_nest_of_two_mutually_exterior_nests {H : FiniteMultigraph}
    {d : LocalDrawing H} {r : ℕ} (F Q : AnnularUnmarkedNestedFamily d r)
    (h₁ : (F.circle (Fin.last r)).disk.boundary ⊆ (Q.circle (Fin.last r)).disk.closedDiskᶜ)
    (h₂ : (Q.circle (Fin.last r)).disk.boundary ⊆ (F.circle (Fin.last r)).disk.closedDiskᶜ)
    (u : Plane) : Nonempty (AnnularMarkedNestedFamily d r u) :=
  marked_nest_of_disjoint_two_nests F Q
    (JordanDisk.closedDisk_disjoint_of_boundaries_mutually_exterior _ _ h₁ h₂) u

end Q23.Repair
#print axioms Q23.Repair.finiteSimpleMarkedPlanarExtraction_of_two_nests
#print axioms Q23.Repair.JordanDisk.closedDisk_disjoint_of_boundary_exterior_witnesses
#print axioms Q23.Repair.marked_nest_of_two_mutually_exterior_nests
#print axioms Q23.Repair.JordanDisk.closedDisk_disjoint_of_disjoint_boundary_incomparable
