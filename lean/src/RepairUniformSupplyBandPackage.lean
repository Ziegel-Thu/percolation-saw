import RepairUniformSupplyPieces
import RepairUniformSupplyAssembly

open Set
namespace Q23.Repair

/-- Data still required from the concrete square-shell lifts: actual graph
cycles and actual rails. Every selected bond, including subdivisions of the
local port routes, must stay in the closed annulus. -/
structure UniformSupplyLiftedBand {ω : Environment} (P : UniformSupplyLatticeGraph)
    (m q : ℕ) (ωopen : ∀ e, ω (P.bond e) = true) where
  outer : JordanDisk
  inner : JordanDisk
  inner_inside : inner.closedDisk ⊆ outer.openDisk
  all_edges_in_annulus : ∀ e, P.drawing.edgeImage e ⊆ closedAnnulus outer inner
  railData : RailedAnnulus
    {outer := outer, inner := inner, inner_inside := inner_inside, drawing := P.drawing
     edges_in_annulus := fun e _ => all_edges_in_annulus e
     interior_complete := fun _ _ _ _ => trivial} m q

/-- Once the concrete lifts provide the annular geometry, this makes the
literal physical lattice band, without assuming a further embedding or order. -/
def UniformSupplyLiftedBand.physicalBand {ω : Environment} {P : UniformSupplyLatticeGraph}
    {m q : ℕ} {ωopen : ∀ e, ω (P.bond e) = true}
    (B : UniformSupplyLiftedBand P m q ωopen) : PhysicalBand m q where
  graph := P.graph
  vertex := P.vertex
  vertex_injective := P.vertex_injective
  adjacent := P.adjacent
  annulus :=
    {outer := B.outer, inner := B.inner, inner_inside := B.inner_inside, drawing := P.drawing
     edges_in_annulus := fun e _ => B.all_edges_in_annulus e
     interior_complete := fun _ _ _ _ => trivial}
  railData := B.railData
  vertexPoint_eq := fun _ => rfl
  all_edges_drawn := rfl
  edgeImage_eq := P.drawing_edgeImage

theorem UniformSupplyLiftedBand.physicalBand_open {ω : Environment} {P : UniformSupplyLatticeGraph}
    {m q : ℕ} {ωopen : ∀ e, ω (P.bond e) = true}
    (B : UniformSupplyLiftedBand P m q ωopen) : B.physicalBand.isOpen ω := ωopen

/-- Exact pending finite-patch child with physical lattice bonds separated
from the topological order/contact/nesting obligations. -/
def UniformSupplyLiftedPatch : Prop :=
  ∃ L₀ : ℕ, ∀ (L : ℕ), L₀ ≤ L → 1 ≤ L → 4 ∣ L →
    ∀ (ω : Environment) (x : Vertex) (H : ℝ), 0 ≤ H →
      ∀ (m q : ℕ), 2 ≤ m → 2 ≤ q →
        (∀ u : Vertex, u ∈ box (0, 0) (uniformSupplyOuter L m q H) →
          ω ∈ LocalOpenCircle (uniformSupplySite L x u) L ∧
            ∀ dir : Fin 2, ω ∈ LocalLongCrossing (uniformSupplySite L x u) L dir) →
        ∃ (P : UniformSupplyLatticeGraph) (ωopen : ∀ e, ω (P.bond e) = true)
          (B : UniformSupplyLiftedBand P m q ωopen),
          geometricBox (latticePoint x) H ⊆ B.inner.openDisk ∧
          B.outer.closedDisk ⊆ geometricBox (latticePoint x) (uniformSupplyRadius L m q H)

theorem uniformSupply_patch_of_liftedPatch (h : UniformSupplyLiftedPatch) :
    UniformSupplyPatchLift := by
  obtain ⟨L₀,h⟩ := h
  refine ⟨L₀,?_⟩
  intro L h₀ h₁ h₄ ω x H hH m q hm hq hgood
  obtain ⟨P,hopen,B,hi,ho⟩ := h L h₀ h₁ h₄ ω x H hH m q hm hq hgood
  exact ⟨B.physicalBand,B.physicalBand_open,hi,ho⟩

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_patch_of_liftedPatch
