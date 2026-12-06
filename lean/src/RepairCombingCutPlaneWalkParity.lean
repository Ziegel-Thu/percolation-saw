import RepairCombingCutOddCycle
import Schoenflies.ParitySplitting

open Set SimpleGraph Schoenflies
namespace Q23.Repair

/-- Actual directed edge polylines; the reverse traversal uses the same
unoriented pieces. No bound on the number of bends is imposed. -/
structure PlanePolylineLabelling {V : Type*} (H : SimpleGraph V) where
  point : V → Plane
  pieces : V → V → List Piece
  reversal : ∀ x y, SameEdges (pieces x y) (pieces y x)
  edgeChain : ∀ {x y}, H.Adj x y → IsChainFrom (pieces x y) (point x) (point y)

namespace PlanePolylineLabelling
variable {V : Type*} {H : SimpleGraph V} (L : PlanePolylineLabelling H)

/-- Difference of the genuine ray-crossing parities seen by two marks. -/
noncomputable def label (dir a b : Plane) (x y : V) : ZMod 2 :=
  parity dir (L.pieces x y) a + parity dir (L.pieces x y) b

theorem label_symm (dir a b : Plane) (x y : V) :
    L.label dir a b x y = L.label dir a b y x := by
  unfold label
  rw [(L.reversal x y).parity_eq dir a,(L.reversal x y).parity_eq dir b]

def walkPieces (M : PlanePolylineLabelling H) {x y : V} : H.Walk x y → List Piece
  | .nil => []
  | @Walk.cons _ _ v w _ _ p => M.pieces v w ++ walkPieces M p

theorem walkPieces_chain {x y : V} (w : H.Walk x y) :
    IsChainFrom (L.walkPieces w) (L.point x) (L.point y) := by
  induction w with
  | nil => exact isChainFrom_nil _
  | cons e p ih => exact (L.edgeChain e).append ih

theorem walkPieces_closed {x : V} (w : H.Walk x x) : IsClosedChain (L.walkPieces w) :=
  isChainFrom_self_iff.mp (L.walkPieces_chain w)

theorem walkPieces_parity (dir a b : Plane) {x y : V} (w : H.Walk x y) :
    frontierWalkParity (L.label dir a b) w =
      parity dir (L.walkPieces w) a + parity dir (L.walkPieces w) b := by
  induction w with
  | nil => simp [frontierWalkParity,walkPieces,parity]
  | cons e p ih =>
    simp only [frontierWalkParity,walkPieces,label,parity_append,ih]
    ring

/-- A nonzero walk weight gives honest geometric separation: no
connected subset of the complement of the actual closed polyline can
contain both marks. The conclusion does not mention a chosen
parametrization or an abstract face label. -/
theorem marks_separated (dir a b : Plane) (hd : Plane.IsDirection dir)
    {x : V} (w : H.Walk x x)
    (hne : ∀ p ∈ L.walkPieces w, hgt dir p.1 ≠ hgt dir p.2)
    (hOdd : frontierWalkParity (L.label dir a b) w ≠ 0)
    {S : Set Plane} (hS : IsPreconnected S) (havoid : S ⊆ (cover (L.walkPieces w))ᶜ)
    (ha : a ∈ S) (hb : b ∈ S) : False := by
  have eq := parity_eq_of_isPreconnected hd hne (L.walkPieces_closed w) hS
    (fun _ h => havoid h) ha hb
  apply hOdd
  rw [L.walkPieces_parity,eq,add_self_zmod_two]

end PlanePolylineLabelling
end Q23.Repair
#print axioms Q23.Repair.PlanePolylineLabelling.marks_separated
