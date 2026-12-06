import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Connected.Basic

open Set Metric SimpleGraph
namespace Q23.Repair

/-- A dense set of regular path times can carry the dual faces. If at
every time all nearby regular faces lie in one dual reachability class,
then the endpoints do also. No global enumeration/order of the finite
exceptional times is needed. -/
theorem dual_reachable_of_locally_linked_samples
    {X F : Type*} [PseudoMetricSpace X] {H : SimpleGraph F}
    {K A : Set X} (hK : IsPreconnected K)
    (near : ∀ t ∈ K, ∀ ε : ℝ, 0 < ε → ∃ x : A, dist x.val t < ε)
    (face : A → F)
    (linked : ∀ t ∈ K, ∃ ε : ℝ, 0 < ε ∧ ∀ x y : A,
      dist x.val t < ε → dist y.val t < ε → H.Reachable (face x) (face y))
    {a b : A} (ha : a.val ∈ K) (hb : b.val ∈ K) :
    H.Reachable (face a) (face b) := by
  classical
  let f (x : A) : Prop := H.Reachable (face a) (face x)
  let O (side : Bool) : Set X := {t | ∃ ε : ℝ, 0 < ε ∧ ∀ x : A,
    dist x.val t < ε → (f x ↔ side = true)}
  have hopen (side : Bool) : IsOpen (O side) := by
    apply Metric.isOpen_iff.2
    rintro t ⟨ε,hε,hh⟩
    refine ⟨ε/2,half_pos hε,?_⟩
    intro t' ht'
    rw [mem_ball] at ht'
    refine ⟨ε/2,half_pos hε,?_⟩
    intro x hx
    apply hh
    have htri := dist_triangle x.val t' t
    linarith
  have hcover : K ⊆ O true ∪ O false := by
    intro t ht
    obtain ⟨ε,hε,hh⟩ := linked t ht
    obtain ⟨x,hx⟩ := near t ht ε hε
    by_cases hf : f x
    · exact Or.inl ⟨ε,hε,fun y hy => ⟨fun _ => rfl,fun _ => hf.trans (hh x y hx hy)⟩⟩
    · exact Or.inr ⟨ε,hε,fun y hy =>
        iff_of_false (fun hyf => hf (hyf.trans (hh y x hy hx))) (by decide)⟩
  have ha' : a.val ∈ O true := by
    obtain ⟨ε,hε,h⟩ := linked a.val ha
    refine ⟨ε,hε,?_⟩
    intro x hx
    exact ⟨fun _ => rfl,fun _ => h a x (by simpa using hε) hx⟩
  by_contra hn
  have hb' : b.val ∈ O false := by
    obtain ⟨ε,hε,h⟩ := linked b.val hb
    refine ⟨ε,hε,?_⟩
    intro x hx
    exact iff_of_false (fun hfx => hn (hfx.trans (h x b hx (by simpa using hε)))) (by decide)
  obtain ⟨t,ht,ht₁,ht₂⟩ := hK _ _ (hopen true) (hopen false) hcover
    ⟨a.val,ha,ha'⟩ ⟨b.val,hb,hb'⟩
  obtain ⟨δ,hδ,h₁⟩ := ht₁
  obtain ⟨ε,hε,h₂⟩ := ht₂
  obtain ⟨x,hx⟩ := near t ht (min δ ε) (lt_min hδ hε)
  have hf := (h₁ x (hx.trans_le (min_le_left _ _))).2 rfl
  exact Bool.false_ne_true ((h₂ x (hx.trans_le (min_le_right _ _))).1 hf)

end Q23.Repair
#print axioms Q23.Repair.dual_reachable_of_locally_linked_samples
