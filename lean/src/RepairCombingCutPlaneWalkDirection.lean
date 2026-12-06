import RepairCombingCutPlaneWalkParity

open Set SimpleGraph Schoenflies
namespace Q23.Repair
namespace PlanePolylineLabelling

variable {V : Type*} {H : SimpleGraph V} (L : PlanePolylineLabelling H)

theorem walkPieces_mem_edge {x y : V} (w : H.Walk x y) {p : Piece}
    (hp : p ∈ L.walkPieces w) :
    ∃ u v, H.Adj u v ∧ p ∈ L.pieces u v := by
  induction w with
  | nil => cases hp
  | @cons u v z e t ih =>
    rcases List.mem_append.mp hp with h | h
    · exact ⟨u,v,e,h⟩
    · exact ih h

/-- One direction works for the entire finite overlay graph and for all
of its induced subgraphs. In particular it is not chosen after the
candidate noose, which would change the parity labels used to find it. -/
theorem exists_global_walk_direction [Finite V]
    (hne : ∀ ⦃u v⦄, H.Adj u v → ∀ p ∈ L.pieces u v, p.Nondeg) :
    ∃ dir : Plane, Plane.IsDirection dir ∧
      ∀ ⦃x y⦄ (w : H.Walk x y), ∀ p ∈ L.walkPieces w, hgt dir p.1 ≠ hgt dir p.2 := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  let E := (Finset.univ : Finset (V × V)).filter (fun uv => H.Adj uv.1 uv.2)
  let l := E.toList.flatMap (fun uv => L.pieces uv.1 uv.2)
  have hn : ∀ p ∈ l, p.Nondeg := by
    intro p hp
    obtain ⟨uv,huv,hp'⟩ := List.mem_flatMap.mp hp
    exact hne (Finset.mem_filter.mp (Finset.mem_toList.mp huv)).2 _ hp'
  obtain ⟨dir,hd,hdir⟩ := exists_direction_hgt_ne l hn
  refine ⟨dir,hd,?_⟩
  intro x y w p hp
  obtain ⟨u,v,he,hq⟩ := L.walkPieces_mem_edge w hp
  exact hdir p (List.mem_flatMap.mpr ⟨(u,v),
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩),hq⟩)

/-- Exact comparison with the two Jordan interiors when the piece list
of the actual cycle is that of a simple polygon. No geometric position
is read off from a combinatorial path without a piece witness. -/
theorem parity_odd_iff_one_mark_inside (dir a b : Plane) (hd : Plane.IsDirection dir)
    {x : V} (w : H.Walk x x) {n : ℕ} (P : ClosedPolygon n)
    (hEq : SameEdges (L.walkPieces w) P.pieces)
    (hlev : ∀ p ∈ P.pieces, hgt dir p.1 ≠ hgt dir p.2)
    (ha : a ∉ P.carrier) (hb : b ∉ P.carrier) :
    frontierWalkParity (L.label dir a b) w ≠ 0 ↔
      (a ∈ inside P.carrier ∧ b ∈ outside P.carrier) ∨
      (a ∈ outside P.carrier ∧ b ∈ inside P.carrier) := by
  rw [L.walkPieces_parity,hEq.parity_eq dir a,hEq.parity_eq dir b]
  have hsa : a ∈ inside P.carrier ∪ outside P.carrier := by
    rw [inside_union_outside]; exact ha
  have hsb : b ∈ inside P.carrier ∪ outside P.carrier := by
    rw [inside_union_outside]; exact hb
  have dis : Disjoint (inside P.carrier) (outside P.carrier) := disjoint_inside_outside
  rcases hsa with hin | hout
  · rcases hsb with hin' | hout'
    · rw [P.parity_eq_one_of_mem_inside hd hlev hin,P.parity_eq_one_of_mem_inside hd hlev hin']
      simp [add_self_zmod_two,hin,hin',dis.notMem_of_mem_left hin,
        dis.notMem_of_mem_left hin']
    · rw [P.parity_eq_one_of_mem_inside hd hlev hin,P.parity_eq_zero_of_mem_outside hd hlev hout']
      simp [hin,hout']
  · rcases hsb with hin' | hout'
    · rw [P.parity_eq_zero_of_mem_outside hd hlev hout,P.parity_eq_one_of_mem_inside hd hlev hin']
      simp [hout,hin']
    · rw [P.parity_eq_zero_of_mem_outside hd hlev hout,P.parity_eq_zero_of_mem_outside hd hlev hout']
      simp [hout,hout',dis.notMem_of_mem_right hout,
        dis.notMem_of_mem_right hout']

end PlanePolylineLabelling
end Q23.Repair
#print axioms Q23.Repair.PlanePolylineLabelling.exists_global_walk_direction
#print axioms Q23.Repair.PlanePolylineLabelling.parity_odd_iff_one_mark_inside
