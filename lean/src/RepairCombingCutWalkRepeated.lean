import RepairCombingCutShortOddWalk
import Mathlib.Combinatorics.SimpleGraph.Paths

open SimpleGraph
namespace Q23.Repair

/-- A non-simple actual walk contains a nonempty closed segment; the
prefix and suffix retain the original endpoints and exact order. -/
theorem frontierWalk_split_repeated {V : Type*} {H : SimpleGraph V}
    {x y : V} (w : H.Walk x y) (hw : ¬w.IsPath) :
    ∃ (z : V) (a : H.Walk x z) (c : H.Walk z z) (b : H.Walk z y),
      c ≠ Walk.nil ∧ w = a.append (c.append b) := by
  classical
  induction w with
  | nil => exact (hw (by simp)).elim
  | @cons u v y e w ih =>
    by_cases h : u ∈ w.support
    · let c := Walk.cons e (w.takeUntil u h)
      refine ⟨u,Walk.nil,c,w.dropUntil u h,by simp [c],?_⟩
      change Walk.cons e w = Walk.cons e ((w.takeUntil u h).append (w.dropUntil u h))
      rw [Walk.take_spec]
    · have ht : ¬w.IsPath := by
        intro htail
        apply hw
        rw [Walk.isPath_def,Walk.support_cons,List.nodup_cons]
        exact ⟨h,htail.support_nodup⟩
      obtain ⟨z,a,c,b,hc,he⟩ := ih ht
      exact ⟨z,Walk.cons e a,c,b,hc,congrArg (Walk.cons e) he⟩

end Q23.Repair
#print axioms Q23.Repair.frontierWalk_split_repeated
