import RepairCombingCutPolygonalArcRoute
import Schoenflies.MatchedArc
import Schoenflies.JordanSeparates

open Set Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

/-- Split a true polygonal arc at an interior point into two true
polygonal subarcs, and obtain ordered atom lists of both. Their
intersection is precisely the chosen midpoint. -/
theorem polygonal_arc_has_true_halves {A : Set E} {a b : E}
    (harc : IsArcBetween A a b) (poly : IsPolygonal A) :
    ∃ c : E, ∃ L R : List Piece,
      c ≠ a ∧ c ≠ b ∧
      DirectedPieces L a c ∧ DirectedPieces R c b ∧
      IsArcBetween (cover L) a c ∧ IsArcBetween (cover R) c b ∧
      cover L ∩ cover R = {c} ∧ cover (L ++ R) = A := by
  obtain ⟨c,hc,hn⟩ := harc.nonempty_diff
  have na : c ≠ a := fun e => hn (Or.inl e)
  have nb : c ≠ b := fun e => hn (Or.inr e)
  obtain ⟨U,V,hU,hV,un,inter⟩ := harc.exists_split hc na nb
  have up : IsPolygonal U := hU.isPolygonal_of_subset_arc harc poly
    (un ▸ subset_union_left)
  have vp : IsPolygonal V := hV.isPolygonal_of_subset_arc harc poly
    (un ▸ subset_union_right)
  obtain ⟨L,hl,covL⟩ := polygonal_arc_has_directed_pieces hU up na.symm
  obtain ⟨R,hr,covR⟩ := polygonal_arc_has_directed_pieces hV vp nb
  refine ⟨c,L,R,na,nb,hl,hr,covL.symm ▸ hU,covR.symm ▸ hV,?_,?_⟩
  · rw [covL,covR,inter]
  · rw [cover_append,covL,covR,un]

end Q23.Repair
#print axioms Q23.Repair.polygonal_arc_has_true_halves
