import RepairCombingCutHybridWalkGap

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

private def inducedInclusion {V : Type*} (H : SimpleGraph V) (U : Set V) :
    H.induce U →g H where
  toFun := Subtype.val
  map_rel' := fun h => h

private theorem induced_pieces_eq {V : Type*} {H : SimpleGraph V} (P : PlanePolylineLabelling H)
    {U : Set V} {x y : U} (w : (H.induce U).Walk x y) :
    P.walkPieces (w.map (inducedInclusion H U)) = (P.inducedLabel U).walkPieces w := by
  induction w with
  | nil => rfl
  | cons e w ih => simp only [Walk.map,PlanePolylineLabelling.walkPieces,ih]; rfl

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable (R : PolylineEmbedded P)
include R

theorem end_mem_nonempty_carrier {x y : V} (w : H.Walk x y) (hn : 0 < w.length) :
    P.point y ∈ cover (P.walkPieces w) := by
  induction w with
  | nil => simp at hn
  | @cons a b c adj W ih =>
    rw [PlanePolylineLabelling.walkPieces,cover_append]
    cases W with
    | nil => exact Or.inl ((R.arc adj).right_mem)
    | cons e W => exact Or.inr (ih (Nat.succ_pos _))

theorem induced_walk_stays_in_gap {U : Set V} {u v : U} {e f : V}
    (w : (H.induce U).Walk u v) (p : H.Walk e e) (q : H.Walk f f)
    (hn : 0 < w.length) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q))
    (lo : Disjoint U {v | v ∈ p.support})
    (hi : Disjoint U {v | v ∈ q.support})
    (start : eucl (P.point u.val) ∈ openAnnulus B D) :
    eucl '' cover ((P.inducedLabel U).walkPieces w) ⊆ openAnnulus B D := by
  let w' := w.map (inducedInclusion H U)
  have dis (t : V) (ht : t ∈ w'.support) : t ∈ U := by
    simp only [w',Walk.support_map] at ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact x.property
  have h := R.walk_stays_in_gap w' p q
    (by simpa only [w',Walk.length_map] using hn) D B hD hB
    (Set.disjoint_left.mpr fun t ht => Set.disjoint_left.mp lo (dis t ht))
    (Set.disjoint_left.mpr fun t ht => Set.disjoint_left.mp hi (dis t ht))
    start
  simpa only [w',induced_pieces_eq] using h

/-- Every vertex in the original charged ball lies in the true band
provided the ball avoids the two actual seam supports. -/
theorem frontierBall_points_in_gap {root e f : V} (n : ℕ)
    (p : H.Walk e e) (q : H.Walk f f) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q))
    (lo : Disjoint (frontierBall H root n) {v | v ∈ p.support})
    (hi : Disjoint (frontierBall H root n) {v | v ∈ q.support})
    (start : eucl (P.point root) ∈ openAnnulus B D) :
    ∀ v ∈ frontierBall H root n, eucl (P.point v) ∈ openAnnulus B D := by
  intro v hv
  by_cases eq : v = root
  · rwa [eq]
  let V' := frontierBall H root n
  let z : V' := ⟨v,hv⟩
  obtain ⟨w,_⟩ := frontierBall_exists_short_path root n z
  have hw : 0 < w.length := Walk.not_nil_iff_lt_length.mp (fun h =>
    eq (congrArg Subtype.val (Walk.Nil.eq h).symm))
  have finish := (R.induced V').end_mem_nonempty_carrier w hw
  exact R.induced_walk_stays_in_gap w p q hw D B hD hB lo hi start ⟨_,finish,rfl⟩

end PolylineEmbedded
end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.frontierBall_points_in_gap
