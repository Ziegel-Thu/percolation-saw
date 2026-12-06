import RepairCombingCutPlaneWalkParity
import Q23SchoenfliesDisk
import Schoenflies.Concatenate

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- A polyline labelling that is an honest drawing of the labelled
simple graph. Its adjacent edge arcs are embedded and the only crossings
of different edge labels occur at common endpoint vertices. -/
structure PolylineEmbedded {V : Type*} {H : SimpleGraph V}
    (P : PlanePolylineLabelling H) : Prop where
  inj : Function.Injective P.point
  arc : ∀ ⦃x y⦄, H.Adj x y →
    IsArcBetween (cover (P.pieces x y)) (P.point x) (P.point y)
  vertexOnly : ∀ ⦃x y⦄, H.Adj x y → ∀ ⦃v⦄,
    P.point v ∈ cover (P.pieces x y) → v = x ∨ v = y
  overlap : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → s(x,y) ≠ s(u,v) →
    ∀ ⦃p⦄, p ∈ cover (P.pieces x y) → p ∈ cover (P.pieces u v) →
      p = P.point x ∨ p = P.point y

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable (R : PolylineEmbedded P)
include R

theorem vertex_in_walk_carrier {x y v : V} (W : H.Walk x y)
    (hv : P.point v ∈ cover (P.walkPieces W)) : v ∈ W.support := by
  induction W with
  | nil => simpa [PlanePolylineLabelling.walkPieces] using hv
  | @cons a b c e W ih =>
    rw [PlanePolylineLabelling.walkPieces,cover_append] at hv
    rcases hv with hv|hv
    · rcases R.vertexOnly e hv with rfl|rfl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ W.start_mem_support
    · exact List.mem_cons_of_mem _ (ih hv)

theorem edge_meets_walk_at_endpoints {a b : V} (e : H.Adj a b)
    {x y : V} (W : H.Walk x y) (miss : s(a,b) ∉ W.edges)
    {p : E} (hp : p ∈ cover (P.pieces a b)) (hw : p ∈ cover (P.walkPieces W)) :
    p = P.point a ∨ p = P.point b := by
  induction W with
  | nil => simp [PlanePolylineLabelling.walkPieces] at hw
  | @cons u v z f W ih =>
    rw [PlanePolylineLabelling.walkPieces,cover_append] at hw
    rcases hw with h|h
    · exact R.overlap e f (fun eq => miss (List.mem_cons.mpr (Or.inl eq))) hp h
    · exact ih (fun he => miss (List.mem_cons_of_mem _ he)) h

omit R in
theorem walk_edges_avoid_absent_vertex {a b x y : V} (W : H.Walk x y)
    (absent : a ∉ W.support) : s(a,b) ∉ W.edges := by
  induction W with
  | nil => simp
  | @cons u v z f W ih =>
    intro h
    rcases List.mem_cons.mp h with h|h
    · rcases Sym2.eq_iff.mp h with hh|hh
      · exact absent (hh.1.symm ▸ List.mem_cons_self)
      · exact absent (hh.1.symm ▸ List.mem_cons_of_mem u W.start_mem_support)
    · exact ih (fun he => absent (List.mem_cons_of_mem _ he)) h

/-- Every nonempty actual simple walk is an embedded arc with the same
full registered polyline carrier, not merely an odd closed chain. -/
theorem isArcBetween_walk_of_isPath {x y : V} (W : H.Walk x y)
    (hW : W.IsPath) (nonempty : 0 < W.length) :
    IsArcBetween (cover (P.walkPieces W)) (P.point x) (P.point y) := by
  induction W with
  | nil => simp at nonempty
  | @cons a b c e W ih =>
    have h := hW.support_nodup
    rw [Walk.support_cons,List.nodup_cons] at h
    by_cases ne : 0 < W.length
    · rw [PlanePolylineLabelling.walkPieces,cover_append]
      refine (R.arc e).concatenate (ih (.mk' h.2) ne) ?_
      intro p hp hw
      rcases R.edge_meets_walk_at_endpoints e W
        (walk_edges_avoid_absent_vertex W h.1) hp hw with eq|eq
      · exact (h.1 (R.vertex_in_walk_carrier W (eq ▸ hw))).elim
      · exact eq
    · have hz : W.length = 0 := by omega
      have hn := Walk.length_eq_zero_iff.mp hz
      cases W with
      | nil => simpa [PlanePolylineLabelling.walkPieces] using R.arc e
      | cons f W => simp [Walk.length_cons] at hz

/-- The short simple hybrid cycle really is a Jordan contour. Its disk
has exactly the registered walk carrier, with no visual separation
certificate assumed. -/
theorem walk_isJordanCurve {x : V} (W : H.Walk x x) (hW : W.IsCycle) :
    IsJordanCurve (cover (P.walkPieces W)) := by
  cases W with
  | nil => exact (hW.ne_nil rfl).elim
  | @cons a b c e W =>
    obtain ⟨path,dis⟩ := (Walk.cons_isCycle_iff W e).mp hW
    have pos : 0 < W.length := by have h := hW.three_le_length; simp only [Walk.length_cons] at h; omega
    rw [PlanePolylineLabelling.walkPieces,cover_append]
    exact IsJordanCurve.of_two_arcs (R.arc e) (R.isArcBetween_walk_of_isPath W path pos)
      (fun p hp hw => R.edge_meets_walk_at_endpoints e W dis hp hw)

theorem exists_disk_of_walk_cycle {x : V} (W : H.Walk x x) (hW : W.IsCycle) :
    ∃ D : JordanDisk, D.boundary = eucl '' cover (P.walkPieces W) := by
  have hh := R.walk_isJordanCurve W hW
  have pre : eucl ⁻¹' (eucl '' cover (P.walkPieces W)) = cover (P.walkPieces W) :=
    Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective
  exact Q23.External.exists_repairJordanDisk (pre.symm ▸ hh)

end PolylineEmbedded
end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.exists_disk_of_walk_cycle
