import RepairCombingCutSmallNoose
import Mathlib.Combinatorics.SimpleGraph.Paths

open Set SimpleGraph Schoenflies
namespace Q23.Repair

def frontierBall {V : Type*} (G : SimpleGraph V) (r : V) (D : ℕ) : Set V :=
  {v | ∃ p : G.Walk r v, p.length ≤ D}

theorem frontierBall_mem_root {V : Type*} (G : SimpleGraph V) (r : V) (D : ℕ) :
    r ∈ frontierBall G r D := ⟨Walk.nil, Nat.zero_le _⟩

private theorem frontierBall_contains_walk {V : Type*} {G : SimpleGraph V}
    {r v : V} {D : ℕ} (p : G.Walk r v) (hp : p.length ≤ D) :
    ∀ x ∈ p.support, x ∈ frontierBall G r D := by
  classical
  intro x hx
  refine ⟨p.takeUntil x hx,?_⟩
  have hh := congrArg Walk.length (p.take_spec hx)
  rw [Walk.length_append] at hh
  omega

private theorem walk_induce_length_exact {V : Type*} {G : SimpleGraph V}
    {s : Set V} {x y : V} (p : G.Walk x y) (h : ∀ u ∈ p.support, u ∈ s) :
    (p.induce s h).length = p.length := by
  induction p with
  | nil => rfl
  | cons e t ih => simp only [Walk.induce_cons,Walk.length_cons,ih]

theorem frontierBall_exists_short_path {V : Type*} {G : SimpleGraph V}
    (r : V) (D : ℕ) (v : frontierBall G r D) :
    ∃ p : (G.induce (frontierBall G r D)).Walk
        ⟨r,frontierBall_mem_root G r D⟩ v, p.length ≤ D := by
  obtain ⟨p,hp⟩ := v.property
  have h := frontierBall_contains_walk p hp
  exact ⟨p.induce (frontierBall G r D) h, (walk_induce_length_exact p h).trans_le hp⟩

/-- A witnessed odd closed walk in the actual BFS ball yields a short
simple separating cycle within that same ball. All root paths are
now constructed, with no extra small-radius path interface. -/
theorem frontierBall_short_separating_cycle {V : Type*} {G : SimpleGraph V}
    (r : V) (D : ℕ)
    (L : PlanePolylineLabelling (G.induce (frontierBall G r D)))
    (dir a b : Plane) (hd : Plane.IsDirection dir)
    (hlev : ∀ ⦃u v⦄ (p : (G.induce (frontierBall G r D)).Walk u v),
      ∀ t ∈ L.walkPieces p, hgt dir t.1 ≠ hgt dir t.2)
    {x : frontierBall G r D} (w : (G.induce (frontierBall G r D)).Walk x x)
    (hw : frontierWalkParity (L.label dir a b) w ≠ 0) :
    ∃ (y : frontierBall G r D) (C : (G.induce (frontierBall G r D)).Walk y y),
      C.IsCycle ∧ C.length ≤ 2*D+1 ∧ frontierWalkParity (L.label dir a b) C ≠ 0 ∧
      ∀ S : Set Plane, IsPreconnected S → S ⊆ (cover (L.walkPieces C))ᶜ →
        a ∈ S → b ∉ S := by
  classical
  choose P hP using frontierBall_exists_short_path (G := G) r D
  exact L.short_cycle_separates_marks dir a b hd hlev _ D P hP w hw

end Q23.Repair
#print axioms Q23.Repair.frontierBall_short_separating_cycle
