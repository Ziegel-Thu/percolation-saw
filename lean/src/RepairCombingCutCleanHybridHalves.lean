import RepairCombingCutTrueHybridHalves
import RepairCombingCutExactAtomicArcRoute

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

private theorem point_in_cover_from_piece {L : List Piece} {p : Piece} {x : E}
    (hp : p ∈ L) (hx : x ∈ openSegment ℝ p.1 p.2) :
    x ∈ cover L :=
  mem_cover hp (openSegment_subset_segment _ _ _ hx)

/-- Actual cut of an original edge with a clean undirected atomic list.
In particular a bend or a repeated walk cannot falsify ray parity. -/
theorem polygonal_arc_has_clean_true_halves {A : Set E} {a b : E}
    (harc : IsArcBetween A a b) (poly : IsPolygonal A) :
    ∃ c : E, ∃ L R : List Piece,
      c ≠ a ∧ c ≠ b ∧
      IsChainFrom L a c ∧ IsChainFrom R c b ∧
      IsArcBetween (cover L) a c ∧ IsArcBetween (cover R) c b ∧
      cover L ∩ cover R = {c} ∧ cover (L ++ R) = A ∧
      CleanAtomicOverlay (L ++ R) ∧
      ∀ P ∈ L ++ R, a ∉ openSegment ℝ P.1 P.2 ∧ b ∉ openSegment ℝ P.1 P.2 := by
  obtain ⟨c,hc,hn⟩ := harc.nonempty_diff
  have na : c ≠ a := fun e => hn (Or.inl e)
  have nb : c ≠ b := fun e => hn (Or.inr e)
  obtain ⟨U,V,hU,hV,un,inter⟩ := harc.exists_split hc na nb
  have up : IsPolygonal U := hU.isPolygonal_of_subset_arc harc poly (un ▸ subset_union_left)
  have vp : IsPolygonal V := hV.isPolygonal_of_subset_arc harc poly (un ▸ subset_union_right)
  obtain ⟨LL⟩ := exact_atomic_arc_route_of_polygonal hU up na.symm
  obtain ⟨RR⟩ := exact_atomic_arc_route_of_polygonal hV vp nb
  have Ucover : cover LL.W = U := LL.trace
  have Vcover : cover RR.W = V := RR.trace
  have cross (p : Piece) (hp : p ∈ LL.W) (q : Piece) (hq : q ∈ RR.W) :
      Disjoint (openSegment ℝ p.1 p.2) q.seg ∧ Disjoint (openSegment ℝ q.1 q.2) p.seg := by
    constructor <;> apply Set.disjoint_left.mpr <;> intro x h1 h2
    · have xC : x = c := by
        have hx : x ∈ U ∩ V := ⟨Ucover ▸ point_in_cover_from_piece hp h1,RR.piece_in_arc hq h2⟩
        rwa [inter] at hx
      exact LL.of_open_piece_off_vertices hp h1 (xC.symm ▸ LL.path.right_mem)
    · have xC : x = c := by
        have hx : x ∈ U ∩ V := ⟨LL.piece_in_arc hp h2,Vcover ▸ point_in_cover_from_piece hq h1⟩
        rwa [inter] at hx
      exact RR.of_open_piece_off_vertices hq h1 (xC.symm ▸ RR.path.left_mem)
  have clean : CleanAtomicOverlay (LL.W ++ RR.W) := by
    refine ⟨?_,?_,?_⟩
    · apply LL.clean.nodup.append RR.clean.nodup
      apply List.disjoint_left.mpr
      intro p hp hq
      have h := midpoint_mem_openSegment (𝕜 := ℝ) p.1 p.2
      exact Set.disjoint_left.mp (cross p hp p hq).1 h (openSegment_subset_segment _ _ _ h)
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact LL.clean.nondeg p h
      · exact RR.clean.nondeg p h
    · intro p hp q hq ne
      rcases List.mem_append.mp hp with h1|h1 <;> rcases List.mem_append.mp hq with h2|h2
      · exact LL.clean.interiors_avoid p h1 q h2 ne
      · exact (cross p h1 q h2).1
      · exact (cross q h2 p h1).2
      · exact RR.clean.interiors_avoid p h1 q h2 ne
  refine ⟨c,LL.W,RR.W,na,nb,LL.chain,RR.chain,Ucover.symm ▸ hU,Vcover.symm ▸ hV,
    by rw [Ucover,Vcover,inter],by rw [cover_append,Ucover,Vcover,un],clean,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hl|hr
  · constructor
    · intro h
      exact LL.of_open_piece_off_vertices hl h LL.path.left_mem
    · intro h
      have hb : b ∈ U ∩ V := ⟨Ucover ▸ point_in_cover_from_piece hl h,hV.right_mem⟩
      rw [inter] at hb
      exact nb hb.symm
  · constructor
    · intro h
      have ha : a ∈ U ∩ V := ⟨hU.left_mem,Vcover ▸ point_in_cover_from_piece hr h⟩
      rw [inter] at ha
      exact na ha.symm
    · intro h
      exact RR.of_open_piece_off_vertices hr h RR.path.right_mem

end Q23.Repair
#print axioms Q23.Repair.polygonal_arc_has_clean_true_halves
