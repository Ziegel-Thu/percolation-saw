import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Set SimpleGraph
namespace Q23.Repair
variable {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}

/-- Edgewise identification (as opposed to an injective graph map)
still pushes walks forward without increasing their length. -/
theorem walk_length_le_of_weak_hom (f : V → W)
    (adj : ∀ ⦃x y⦄, H.Adj x y → f x = f y ∨ K.Adj (f x) (f y))
    {x y : V} (p : H.Walk x y) :
    ∃ q : K.Walk (f x) (f y), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil,le_rfl⟩
  | @cons x z y h p ih =>
    obtain ⟨q,hq⟩ := ih
    rcases adj h with eq|he
    · rw [eq]
      exact ⟨q,by simpa using hq.trans (Nat.le_succ p.length)⟩
    · exact ⟨.cons he q,by simpa using Nat.succ_le_succ hq⟩

/-- One side of an actual single-gate separation, including its gate.
Every edge from this side to its complement leaves at that gate. -/
structure GateSide (H : SimpleGraph V) where
  side : Set V
  gate : V
  has_gate : gate ∈ side
  edge_exit : ∀ ⦃x y⦄, H.Adj x y → x ∈ side → y ∉ side → x = gate

namespace GateSide
variable (S : GateSide H)

noncomputable def project (x : V) : S.side := by
  classical
  exact if hx : x ∈ S.side then ⟨x,hx⟩ else ⟨S.gate,S.has_gate⟩

@[simp] theorem project_inside {x : V} (h : x ∈ S.side) :
    S.project x = ⟨x,h⟩ := by
  simp [project,h]

@[simp] theorem project_outside {x : V} (h : x ∉ S.side) :
    S.project x = ⟨S.gate,S.has_gate⟩ := by
  simp [project,h]

theorem project_weak_hom {x y : V} (he : H.Adj x y) :
    S.project x = S.project y ∨ (H.induce S.side).Adj (S.project x) (S.project y) := by
  by_cases hx : x ∈ S.side <;> by_cases hy : y ∈ S.side
  · rw [S.project_inside hx,S.project_inside hy]
    exact Or.inr he
  · rw [S.project_inside hx,S.project_outside hy]
    exact Or.inl (Subtype.ext (S.edge_exit he hx hy))
  · rw [S.project_outside hx,S.project_inside hy]
    exact Or.inl (Subtype.ext (S.edge_exit he.symm hy hx).symm)
  · rw [S.project_outside hx,S.project_outside hy]
    exact Or.inl rfl

theorem project_walk {x y : V} (p : H.Walk x y) :
    ∃ q : (H.induce S.side).Walk (S.project x) (S.project y), q.length ≤ p.length :=
  walk_length_le_of_weak_hom S.project (fun {_ _} h => S.project_weak_hom h) p

theorem induced_connected (hc : H.Connected) : (H.induce S.side).Connected := by
  apply (H.induce S.side).connected_iff_exists_forall_reachable.mpr
  refine ⟨⟨S.gate,S.has_gate⟩,fun y => ?_⟩
  obtain ⟨p⟩ := hc.preconnected S.gate y.val
  obtain ⟨q,_⟩ := S.project_walk p
  have hq : (H.induce S.side).Reachable (S.project S.gate) (S.project y.val) := ⟨q⟩
  simpa only [S.project_inside S.has_gate,S.project_inside y.property] using hq

theorem projected_dist_le (hc : H.Connected) (x y : V) :
    (H.induce S.side).dist (S.project x) (S.project y) ≤ H.dist x y := by
  obtain ⟨p,hp⟩ := (hc.preconnected x y).exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := S.project_walk p
  exact (SimpleGraph.dist_le q).trans (hq.trans_eq hp)

theorem inherits_short_two_roots (a b : V) (D : ℕ)
    (radius : ∀ x, (∃ p : H.Walk x a, p.length ≤ D) ∨
      (∃ p : H.Walk x b, p.length ≤ D)) :
    ∀ x : S.side, (∃ p : (H.induce S.side).Walk x (S.project a), p.length ≤ D) ∨
      (∃ p : (H.induce S.side).Walk x (S.project b), p.length ≤ D) := by
  intro x
  have one (z : V) (p : H.Walk x.val z) (h : p.length ≤ D) :
      ∃ q : (H.induce S.side).Walk x (S.project z), q.length ≤ D := by
    obtain ⟨q,hq⟩ := S.project_walk p
    have hq' : ∃ q' : (H.induce S.side).Walk (S.project x.val) (S.project z), q'.length ≤ D :=
      ⟨q,hq.trans h⟩
    exact Eq.mp (congrArg (fun u : S.side => ∃ q : (H.induce S.side).Walk u (S.project z), q.length ≤ D)
      (show S.project x.val = x from S.project_inside x.property)) hq'
  rcases radius x.val with ⟨p,hp⟩|⟨p,hp⟩
  · exact Or.inl (one _ p hp)
  · exact Or.inr (one _ p hp)

end GateSide
end Q23.Repair

#print axioms Q23.Repair.walk_length_le_of_weak_hom
#print axioms Q23.Repair.GateSide.induced_connected
#print axioms Q23.Repair.GateSide.projected_dist_le
#print axioms Q23.Repair.GateSide.inherits_short_two_roots
