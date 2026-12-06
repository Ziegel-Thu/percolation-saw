import RepairCombedDiskSpec

open Set
namespace Q23.Repair

section
variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}

/-- The actual band in the auxiliary graph, with identical clipping and rail
traces. The outer/inner disks, circle disks, and rail traces are not changed. -/
structure CombedProtectedGeometry (C : CombedBandChoice ω A n v P e)
    (G : FiniteMultigraph) where
  ann : LocalAnnulusEmbedding G
  rails : RailedAnnulus ann (bandCircleCount n) (bandRailCount n)
  trim_eq : ∀ b hfit, rails.toWeakRailedAnnulus.trimOpen b hfit =
    C.B.railData.toWeakRailedAnnulus.trimOpen b hfit
  rail_eq : ∀ j, ann.drawing.pathImage (rails.rail j) =
    C.B.annulus.drawing.pathImage (C.B.railData.rail j)

/-- Assembly at the original parent signature. The geometry and the terminal
cycle part are independent until recovery compares the actual trimmed images. -/
theorem combedProtectedBuilder_of_geometry
    (witness : ∀ {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
      {P : RepairWalk v} {e : Edge}, e ∈ defectEdges ω P.2 →
      ∀ C : CombedBandChoice ω A n v P e, ∃ G : FiniteMultigraph, ∃ T : Set G.Vertex,
        G.vertexCount ≤ n^3 ∧ T.Nonempty ∧ (∃ s : GraphCycle G, TerminalCycle G T s) ∧
        ∃ D : CombedProtectedGeometry C G,
          (∀ t ∈ T, D.ann.drawing.vertexPoint t ∉ D.ann.closedRegion) ∧
          (∀ s : GraphCycle G, TerminalCycle G T s →
            ∃ Q : RepairWalk v,
              Q.2.vertices (Fin.last Q.1) = P.2.vertices (Fin.last P.1) ∧
              (∀ f ∈ repairWalkDiff P.2 Q,
                f ∈ innerEdges (box (edgeAnchor e) (repairRadius A n : ℝ))) ∧
              defectEdges ω Q.2 ⊆ defectEdges ω P.2 ∧
              (∀ b hfit, endpointWalkTrace Q.2 ∩ C.B.railData.toWeakRailedAnnulus.trimOpen b hfit =
                D.ann.drawing.cycleImage s ∩ D.rails.toWeakRailedAnnulus.trimOpen b hfit))) :
    CombedProtectedBuilder := by
  intro ω A n v P e he C
  obtain ⟨G,T,hsize,hT,initial,D,houtside,hrecover⟩ := witness he C
  exact ⟨⟨G,D.ann,D.rails,T,hsize,hT,houtside,initial,D.trim_eq,D.rail_eq,hrecover⟩⟩

end
end Q23.Repair

#print axioms Q23.Repair.combedProtectedBuilder_of_geometry
