import RepairCombingCutSingleSeamClip

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H} (R : PolylineEmbedded P)

include R in
/-- At an extremal seam the bounded ambient-radius alternative clips
to the actual terminal side. On the inside one may instead reach the
true hole, whereas on the outside any such route must first hit the
extremal seam. The high-width alternative is passed through unchanged. -/
theorem terminal_side_route_or_other
    {charge : V → Bool} {budget : ℕ} {outside : Q23.Repair.Plane}
    (hole root : V) (Q : Finset (Finset V))
    (W : (s : Q) → ActualShortSeam P charge budget (eucl (P.point hole)) outside s.val)
    (i : Q) (n : ℕ) (side : Bool) (Other : Prop)
    (start : eucl (P.point root) ∈ (W i).disk.strictSide side)
    (extremal : if side then (∀ j : Q, (W i).disk.closedDisk ⊆ (W j).disk.closedDisk)
      else ∀ j : Q, (W j).disk.closedDisk ⊆ (W i).disk.closedDisk)
    (hHole : eucl (P.point hole) ∈ (W i).disk.openDisk)
    (alt : (∃ j : Q, ∃ v ∈ frontierBall H root n, v ∈ j.val) ∨
      hole ∈ frontierBall H root n ∨ Other) :
    (∃ y, (y ∈ (W i).walk.support ∨ (side = true ∧ y = hole)) ∧
      ∃ w : (P.closedSideGraph (W i).disk side).Walk root y, w.length ≤ n) ∨ Other := by
  classical
  let D := (W i).disk
  let p := (W i).walk
  have route {v : V} (hv : v ∈ frontierBall H root n) :
      ∃ y, (y ∈ p.support ∨ y = v) ∧
        ∃ w : (P.closedSideGraph D side).Walk root y, w.length ≤ n := by
    obtain ⟨w,hw⟩ := hv
    obtain ⟨y,hy,w',hw'⟩ := R.first_hit_in_closed_single_side p (W i).cycle D side
      (W i).boundary_eq w start
    exact ⟨y,hy,w',hw'.trans hw⟩
  by_cases hit : ∃ v ∈ frontierBall H root n, v ∈ i.val
  · obtain ⟨v,hv,hi⟩ := hit
    obtain ⟨y,hy,w,hw⟩ := route hv
    refine Or.inl ⟨y,Or.inl ?_,w,hw⟩
    rcases hy with h|h
    · exact h
    · exact ((W i).support_eq y).mp (h.symm ▸ hi)
  have avoid : Disjoint (frontierBall H root n) (↑i.val : Set V) :=
    Set.disjoint_left.mpr (fun x hx hi => hit ⟨x,hx,hi⟩)
  have ext : ((eucl (P.point root) ∈ (W i).disk.openDisk) ∧
      ∀ j : Q, (W i).disk.closedDisk ⊆ (W j).disk.closedDisk) ∨
    ((eucl (P.point root) ∉ (W i).disk.closedDisk) ∧
      ∀ j : Q, (W j).disk.closedDisk ⊆ (W i).disk.closedDisk) := by
    cases side
    · exact Or.inr ⟨start,extremal⟩
    · exact Or.inl ⟨start,extremal⟩
  have none := R.frontierBall_avoids_terminal_packing Q W i root n avoid ext
  rcases alt with ⟨j,v,hv,hj⟩|hh|h
  · exact (Set.disjoint_left.mp (none j.val j.property) hv hj).elim
  · cases side
    · have sideStay := R.frontierBall_stays_on_side n p D (W i).boundary_eq
        (Set.disjoint_left.mpr (fun v hv hp => hit ⟨v,hv,((W i).support_eq v).mpr hp⟩))
      have off := (sideStay hole hh).2 start
      exact (off (D.closure_openDisk ▸ subset_closure hHole)).elim
    · obtain ⟨y,hy,w,hw⟩ := route hh
      exact Or.inl ⟨y,hy.imp id (fun e => ⟨rfl,e⟩),w,hw⟩
  · exact Or.inr h

end PolylineEmbedded
end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.terminal_side_route_or_other
