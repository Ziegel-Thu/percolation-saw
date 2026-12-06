import RepairCombingCutFiniteOneCap
import RepairCombingCutWholePhysicalBand

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace PlanePolylineLabelling
variable {G : FiniteMultigraph} {F : Type*} {inc : F → Set G.Vertex}
variable (P : PlanePolylineLabelling (hybridRadialGraph inc))

def terminalVertices (D : JordanDisk) (side : Bool) : Set G.Vertex :=
  {v | eucl (P.point (.inr v)) ∈ D.closedSide side}

def terminalEdges (D : JordanDisk) (side : Bool) : Set G.Edge :=
  {e | (P.closedSideGraph D side).Adj (.inr (G.src e)) (.inl (.inr e)) ∧
       (P.closedSideGraph D side).Adj (.inl (.inr e)) (.inr (G.dst e))}

theorem terminal_edge_endpoints (R : PolylineEmbedded P) {D : JordanDisk} {side : Bool}
    {e : G.Edge} (he : e ∈ P.terminalEdges D side) :
    G.src e ∈ P.terminalVertices D side ∧ G.dst e ∈ P.terminalVertices D side :=
  ⟨(DrawnTerminalCapFan.sideEnds R he.1).1,(DrawnTerminalCapFan.sideEnds R he.2).2⟩

end PlanePolylineLabelling

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {F : Type*} {d : LocalDrawing G}
variable {a : G.Edge → ℝ → E} {z : F → E} {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
variable (R : ActualHybridLabels d S b) (emb : PolylineEmbedded R.label)

theorem terminal_edge_iff_whole_carrier {D : JordanDisk} {side : Bool} (e : G.Edge) :
    e ∈ R.label.terminalEdges D side ↔ eucl '' Graph.edgeArc b (.inl e) ⊆ D.closedSide side := by
  rw [← R.oldCarrier,← R.oldHalves,cover_append,Set.image_union,Set.union_subset_iff]
  exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h => ⟨⟨Or.inl rfl,h.1⟩,⟨Or.inr rfl,h.2⟩⟩⟩

include emb in
/-- A physical old edge belongs to the side iff its actual subdivision
midpoint lies on that side. A midpoint on the seam forces both real
halves to lie on it; a strict midpoint extends on the closed side. -/
theorem terminal_edge_iff_midpoint {u : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph (nativeFaceIncidence d a z)).Walk u u)
    (pc : p.IsCycle) (D : JordanDisk) (bd : D.boundary = eucl '' cover (R.label.walkPieces p))
    (side : Bool) (e : G.Edge) :
    e ∈ R.label.terminalEdges D side ↔
      eucl (R.label.point (.inl (.inr e))) ∈ D.closedSide side := by
  constructor
  · intro h
    exact (DrawnTerminalCapFan.sideEnds emb h.1).2
  · intro h
    by_cases on : eucl (R.label.point (.inl (.inr e))) ∈ D.boundary
    · have hs := (emb.vertex_on_seam_iff p pc D bd).mpr on
      apply (R.terminal_edge_iff_whole_carrier e).mpr
      exact (Set.image_mono (R.whole_old_arc_of_midpoint_on_cycle p pc e hs)).trans
        (bd ▸ D.boundary_subset_closedSide side)
    · have hi := D.strict_of_closed_off_boundary side h on
      refine ⟨?_,?_⟩
      · exact (show (R.label.closedSideGraph D side).Adj (.inl (.inr e)) (.inr (G.src e)) from
          ⟨Or.inl rfl,emb.edge_closed_single_side p pc D side bd (Or.inl rfl) hi⟩).symm
      · exact ⟨Or.inr rfl,emb.edge_closed_single_side p pc D side bd (Or.inr rfl) hi⟩

end ActualHybridLabels

namespace DrawnTerminalCapFan
variable {G : FiniteMultigraph} {F : Type*} {inc : F → Set G.Vertex}
variable {P : PlanePolylineLabelling (hybridRadialGraph inc)}
variable {u : ((F ⊕ G.Edge) ⊕ G.Vertex)}
variable {p : (hybridRadialGraph inc).Walk u u}
variable {D : JordanDisk} {side : Bool} (A : DrawnTerminalCapFan P p D side)
variable (R : PolylineEmbedded P)
variable [Finite ((F ⊕ G.Edge) ⊕ G.Vertex)]

/-- All retained physical old edges are represented by their two
original half-links in the genuine one-cap model. No artificial
cap vertex or face center is assigned an old-graph owner. -/
noncomputable def terminalPhysicalHalfModel :
    PhysicalHalfModel G (A.finiteModel R).G (P.terminalVertices D side) (P.terminalEdges D side) := by
  let M := A.finiteModel R
  let center (v : P.terminalVertices D side) := A.oldVertex R ⟨.inr v.val,v.property⟩
  let mid (e : P.terminalEdges D side) :=
    A.oldVertex R ⟨.inl (.inr e.val),(sideEnds R e.property.1).2⟩
  have ci : Function.Injective center := by
    intro x y h
    have eq := M.vertexLabel.symm.injective h
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj eq)))
  have mi : Function.Injective mid := by
    intro x y h
    have eq := M.vertexLabel.symm.injective h
    exact Subtype.ext (Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj eq))))
  refine ⟨fun _ h => P.terminal_edge_endpoints R h,⟨center,ci⟩,⟨mid,mi⟩,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨v,rfl⟩ ⟨e,eq⟩
    have h := congrArg Subtype.val (Sum.inl.inj (M.vertexLabel.symm.injective eq))
    change (Sum.inl (.inr e.val) : (F ⊕ G.Edge) ⊕ G.Vertex) = Sum.inr v.val at h
    cases h
  · intro e
    exact ((A.old_adj R _ _).mpr e.property.1).2
  · intro e
    exact ((A.old_adj R _ _).mpr e.property.2).2

end DrawnTerminalCapFan
end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.terminal_edge_iff_midpoint
#print axioms Q23.Repair.DrawnTerminalCapFan.terminalPhysicalHalfModel
