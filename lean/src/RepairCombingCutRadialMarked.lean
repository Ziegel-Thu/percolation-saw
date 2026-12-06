import RepairCombingCutRadialLayers
import RepairCombingCutFrontierOdd
import Mathlib.Combinatorics.SimpleGraph.Metric

open Set SimpleGraph
namespace Q23.Repair

/-- Two incident faces are one step apart in the graph relevant to even
primal radius layers, regardless of how many darts meet at the vertex. -/
def faceContactGraph {F V : Type*} (inc : F → Set V) : SimpleGraph F where
  Adj a b := a ≠ b ∧ ∃ x : V, x ∈ inc a ∧ x ∈ inc b
  symm := by
    constructor
    rintro a b ⟨h,x,ha,hb⟩
    exact ⟨h.symm,x,hb,ha⟩
  loopless.irrefl := fun _ h => h.1 rfl

theorem faceContact_dist_le {F V : Type*} (inc : F → Set V) (root : F)
    {a b : F} {x : V} (ha : x ∈ inc a) (hb : x ∈ inc b) :
    (faceContactGraph inc).dist root a ≤ (faceContactGraph inc).dist root b + 1 := by
  by_cases h : a = b
  · rw [h]; omega
  · have ha : (faceContactGraph inc).Adj a b := ⟨h,x,ha,hb⟩
    have hdist := ha.diff_dist_adj (u := root)
    omega

theorem radial_distinct_levels_are_vertex_disjoint
    {G : FiniteMultigraph} {F : Type*}
    (left right : G.Edge → F) (inc : F → Set G.Vertex) (root : F)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ inc (left e) ∧ v ∈ inc (right e))
    {n m : ℕ} (hne : n ≠ m) {e f : G.Edge}
    (he : e ∈ radialLayerFrontier left right ((faceContactGraph inc).dist root) n)
    (hf : f ∈ radialLayerFrontier left right ((faceContactGraph inc).dist root) m)
    (v : G.Vertex) (hev : G.IncidentAt e v) (hfv : G.IncidentAt f v) : False := by
  apply radialLayerFrontier_incidence_disjoint left right _ _ hne he hf v hev hfv
  intro w i j hi hj u hu z hz
  have hm {e : G.Edge} {x : F} (h : G.IncidentAt e w)
      (hh : x ∈ ({left e,right e} : Set F)) : w ∈ inc x := by
    rcases hh with rfl | hh
    · exact (incident _ _ h).1
    · obtain rfl : x = right e := hh
      exact (incident _ _ h).2
  exact faceContact_dist_le inc root (hm hi hu) (hm hj hz)

private theorem sum_add_neq_zero_iff_ne (a b : ZMod 2) : a+b ≠ 0 ↔ a ≠ b := by decide +revert

/-- Three-mark alternative on a single actual even frontier. Given that
the center and exterior marks have different total parity, some simple
cycle either separates the two protected ends, or distinguishes the
center from both. In the geometric application the exterior marker is
outside every retained cycle. -/
theorem radial_frontier_three_mark_cycle
    {G : FiniteMultigraph} (E : Finset G.Edge)
    (hE : ∀ v, frontierDegreeParity E v = 0)
    (hnoloop : ∀ e ∈ E, G.src e ≠ G.dst e)
    (center a exterior : G.Edge → ZMod 2)
    (hOdd : (∑ e ∈ E, (center e + exterior e)) ≠ 0) :
    ∃ C : GraphCycle G, C.edgeFinset ⊆ E ∧
      ((∑ e ∈ C.edgeFinset, a e) ≠ (∑ e ∈ C.edgeFinset, exterior e) ∨
       ((∑ e ∈ C.edgeFinset, center e) ≠ (∑ e ∈ C.edgeFinset, a e) ∧
        (∑ e ∈ C.edgeFinset, center e) ≠ (∑ e ∈ C.edgeFinset, exterior e))) := by
  classical
  obtain ⟨C,hCE,hC⟩ := evenFrontier_odd_cycle E hE hnoloop (fun e => center e + exterior e) hOdd
  rw [Finset.sum_add_distrib,sum_add_neq_zero_iff_ne] at hC
  refine ⟨C,hCE,?_⟩
  by_cases hc : (∑ e ∈ C.edgeFinset, a e) = (∑ e ∈ C.edgeFinset, exterior e)
  · exact Or.inr ⟨by rwa [hc],hC⟩
  · exact Or.inl hc

end Q23.Repair
#print axioms Q23.Repair.radial_distinct_levels_are_vertex_disjoint
#print axioms Q23.Repair.radial_frontier_three_mark_cycle
