import RepairCombingCutNativeBandBags
import RepairCombingCutStarBagProjection

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

/-- Exact local bag arithmetic after suppressing auxiliary band nodes.
The actual whole-edge native cotree supplies connected traces; the
cardinality calculation charges only each projected original vertex. -/
theorem NativeAtomicFaces.triangular_native_projected_two_cap_bags
    {G K : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    [Finite G.Edge] (A : NativeAtomicFaces d a)
    (drawn : Graph.IsDrawing d.asPlaneGraph a) (simple : SimpleFiniteGraph G)
    (H : SimpleGraph G.Vertex) (hc : H.Connected)
    (covered : ∀ ⦃v w⦄, H.Adj v w → ∃ e, G.Incident e v w)
    (incident : ∀ v, ∃ e, G.IncidentAt e v)
    (cap1 cap2 : G.Vertex) (hab : cap1 ≠ cap2) (D L : ℕ)
    (hRadius : ∀ v, twoRootDistance H cap1 cap2 v ≤ D)
    (seam : Finset G.Vertex) (hS : seam.card ≤ L)
    (hDown : ∀ ⦃v w⦄, w ∈ seam → v ∈ twoRootChain hc cap1 cap2 w → v ∈ seam)
    (corner : OverlayFace A.routes.full → Fin 3 → G.Vertex)
    (cornerExact : ∀ f v, (∃ i : Fin 3, corner f i = v) ↔ d.planeVertex v ∈ closure f.val)
    (P : StarBagProjection K G) (D' L' cap : ℕ) (capacity : 5*D'+L' ≤ cap)
    (shortChain : ∀ v, (P.project (twoRootChain hc cap1 cap2 v)).card ≤ D')
    (shortSeam : (P.project seam).card ≤ L') :
    ∃ (F : Type) (_ : PartialOrder F), Nonempty (AnnularSectionBags K cap F) := by
  obtain ⟨F,ord,X,hX,hS'⟩ := A.triangular_native_two_cap_forest_template drawn simple H hc
    covered incident cap1 cap2 hab D L hRadius seam hS hDown corner cornerExact
  letI := ord
  refine ⟨F,ord,⟨P.projectTwoForestBags X D' L' cap capacity ?_ ?_⟩⟩
  · simpa only [hX] using shortChain
  · simpa only [hS'] using shortSeam

end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.triangular_native_projected_two_cap_bags
