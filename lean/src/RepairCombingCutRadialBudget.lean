import RepairCombingCutBFSBallNoose
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open Set SimpleGraph Schoenflies
namespace Q23.Repair

/-- Exact charge to original endpoints in an alternating list of radial
darts; the only correction comes from the endpoints of an open walk. -/
theorem radialSourceCount_balance {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring Bool) {u v : V} (p : G.Walk u v) :
    2 * (p.darts.countP fun d => c d.fst) + (if c v then 1 else 0) =
      p.length + (if c u then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons u w v e q ih =>
    have h := c.valid e
    simp only [Walk.darts_cons,List.countP_cons,Walk.length_cons]
    change 2 * ((q.darts.countP fun d => c d.fst) + (if c u then 1 else 0)) +
      (if c v then 1 else 0) = q.length + 1 + (if c u then 1 else 0)
    cases hu : c u <;> cases hw : c w <;> simp_all <;> omega

theorem radialSourceCount_cycle {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring Bool) {u : V} (p : G.Walk u u) (D : ℕ)
    (h : p.length ≤ 2*D+1) :
    (p.darts.countP fun d => c d.fst) ≤ D := by
  have hh := radialSourceCount_balance c p
  omega

/-- The short marked noose in a bipartite radial ball charges at most the
ball radius in original vertices (one radial dart source per cycle vertex). -/
theorem frontierBall_short_separating_cycle_radial_budget {V : Type*} {G : SimpleGraph V}
    (r : V) (D : ℕ)
    (L : PlanePolylineLabelling (G.induce (frontierBall G r D)))
    (color : (G.induce (frontierBall G r D)).Coloring Bool)
    (dir a b : Plane) (hd : Plane.IsDirection dir)
    (hlev : ∀ ⦃u v⦄ (p : (G.induce (frontierBall G r D)).Walk u v),
      ∀ t ∈ L.walkPieces p, hgt dir t.1 ≠ hgt dir t.2)
    {x : frontierBall G r D} (w : (G.induce (frontierBall G r D)).Walk x x)
    (hw : frontierWalkParity (L.label dir a b) w ≠ 0) :
    ∃ (y : frontierBall G r D) (C : (G.induce (frontierBall G r D)).Walk y y),
      C.IsCycle ∧ (C.darts.countP fun d => color d.fst) ≤ D ∧
      frontierWalkParity (L.label dir a b) C ≠ 0 ∧
      ∀ S : Set Plane, IsPreconnected S → S ⊆ (cover (L.walkPieces C))ᶜ →
        a ∈ S → b ∉ S := by
  obtain ⟨y,C,hC,len,par,sep⟩ := frontierBall_short_separating_cycle r D L dir a b hd hlev w hw
  exact ⟨y,C,hC,radialSourceCount_cycle color C D len,par,sep⟩
end Q23.Repair
#print axioms Q23.Repair.frontierBall_short_separating_cycle_radial_budget
