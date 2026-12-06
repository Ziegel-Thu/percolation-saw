import RepairPlane

namespace Q23.Repair

/-- Theorem 2.1 as an actual proposition over finite multigraphs and genuine
local Jordan drawings. Nothing requires the exterior graph globally planar. -/
def LocalDiskIrrelevance : Prop :=
  ∀ (G : FiniteMultigraph) (D : LocalDiskEmbedding G) (T : Set G.Vertex) (r : ℕ)
    (C : NestedJordanCycles D r) (v : G.Vertex), T.Nonempty →
    (∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk) →
    r > 7 * Nat.log 3 G.vertexCount + 8 →
    (∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk) →
    (∃ S : GraphCycle G, TerminalCycle G T S) →
    ∃ S : GraphCycle G, TerminalCycle G T S ∧ v ∉ S.vertexSet

end Q23.Repair
