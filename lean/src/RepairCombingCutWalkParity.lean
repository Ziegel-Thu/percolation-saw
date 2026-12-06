import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open SimpleGraph
namespace Q23.Repair

/-- Crossing parity of an actual walk. The geometric application will
define the edge label from a fixed transversal to the two marks. -/
def frontierWalkParity {V : Type*} {H : SimpleGraph V} (label : V → V → ZMod 2)
    {x y : V} : H.Walk x y → ZMod 2
  | .nil => 0
  | @Walk.cons _ _ u v _ _ p => label u v + frontierWalkParity label p

def frontierSwitchLabels {V : Type*} (label : V → V → ZMod 2) (p : V → ZMod 2)
    (x y : V) : ZMod 2 :=
  label x y + p x - p y

/-- Switching by vertex labels changes only the endpoints; in particular
the parity of a closed original walk is independent of the switch. -/
theorem frontierWalkParity_switch {V : Type*} {H : SimpleGraph V}
    (label : V → V → ZMod 2) (p : V → ZMod 2) {x y : V} (w : H.Walk x y) :
    frontierWalkParity (frontierSwitchLabels label p) w =
      frontierWalkParity label w + p x - p y := by
  induction w with
  | nil => simp [frontierWalkParity]
  | cons e tail ih =>
    simp only [frontierWalkParity,frontierSwitchLabels,ih]
    ring

theorem frontierWalkParity_nonzero_edge {V : Type*} {H : SimpleGraph V}
    (label : V → V → ZMod 2) {x y : V} (w : H.Walk x y)
    (hn : frontierWalkParity label w ≠ 0) :
    ∃ u v, H.Adj u v ∧ label u v ≠ 0 := by
  induction w with
  | nil => exact (hn rfl).elim
  | @cons u v z e tail ih =>
    by_cases h : label u v = 0
    · apply ih
      simpa only [frontierWalkParity,h,zero_add] using hn
    · exact ⟨u,v,e,h⟩

/-- Taking vertex labels from a rooted tree isolates some edge whose
fundamental closed walk carries the nonzero parity of the frontier. -/
theorem frontierWalkParity_closed_switch_nonzero_edge {V : Type*} {H : SimpleGraph V}
    (label : V → V → ZMod 2) (p : V → ZMod 2) {x : V} (w : H.Walk x x)
    (hn : frontierWalkParity label w ≠ 0) :
    ∃ u v, H.Adj u v ∧ frontierSwitchLabels label p u v ≠ 0 := by
  apply frontierWalkParity_nonzero_edge _ w
  rwa [frontierWalkParity_switch,add_sub_cancel_right]

end Q23.Repair
#print axioms Q23.Repair.frontierWalkParity_closed_switch_nonzero_edge
