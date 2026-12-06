import RepairCombingCutRadialMetric
import RepairCombingCutRadialBudget
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

open Set SimpleGraph
namespace Q23.Repair

/-- In addition to original face centers, put an auxiliary midpoint
on each original edge. This lets original frontier curves remain actual
curves, with a bipartite budget and without moving them across a mark. -/
def hybridIncidence {F : Type*} {G : FiniteMultigraph}
    (inc : F → Set G.Vertex) : F ⊕ G.Edge → Set G.Vertex
  | .inl f => inc f
  | .inr e => {v | G.IncidentAt e v}

abbrev hybridRadialGraph {F : Type*} {G : FiniteMultigraph}
    (inc : F → Set G.Vertex) := originalRadialGraph (hybridIncidence inc)

def faceIntoHybrid {F : Type*} {G : FiniteMultigraph}
    (inc : F → Set G.Vertex) : originalRadialGraph inc →g hybridRadialGraph inc where
  toFun x := match x with
    | .inl f => .inl (.inl f)
    | .inr v => .inr v
  map_rel' := by
    rintro (a|a) (b|b) h <;> exact h

def hybridOriginalColor {F : Type*} {G : FiniteMultigraph}
    (inc : F → Set G.Vertex) : (hybridRadialGraph inc).Coloring Bool :=
  Coloring.mk (fun x => match x with | .inl _ => false | .inr _ => true) (by
    rintro (a|a) (b|b) h
    · exact h.elim
    · exact Bool.false_ne_true
    · exact Ne.symm Bool.false_ne_true
    · exact h.elim)

theorem contact_face_path_hybrid {F : Type*} {G : FiniteMultigraph} (inc : F → Set G.Vertex)
    {a b : F} (P : (faceContactGraph inc).Walk a b) :
    ∃ w : (hybridRadialGraph inc).Walk (Sum.inl (.inl a)) (Sum.inl (.inl b)),
      w.length = 2*P.length := by
  obtain ⟨w,hw⟩ := face_walk_expands_radial inc P
  exact ⟨w.map (faceIntoHybrid inc), (Walk.length_map (faceIntoHybrid inc) w).trans hw⟩

/-- A face incident to a vertex contributes exactly one step beyond its
contact-shell budget. The corresponding old edge midpoint costs at most
one more. This bound uses original incidences, not polygonal bend vertices. -/
theorem hybrid_edge_in_ball_of_incident_low_face {F : Type*} {G : FiniteMultigraph}
    (inc : F → Set G.Vertex) {a b : F} (P : (faceContactGraph inc).Walk a b)
    {e : G.Edge} (h1 : G.src e ∈ inc b) (h2 : G.dst e ∈ inc b) :
    Sum.inr (G.src e) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl a)) (2*P.length+1) ∧
    Sum.inr (G.dst e) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl a)) (2*P.length+1) ∧
    Sum.inl (.inr e) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl a)) (2*P.length+2) := by
  obtain ⟨Q,len⟩ := contact_face_path_hybrid inc P
  have src : (hybridRadialGraph inc).Adj (Sum.inl (.inl b)) (Sum.inr (G.src e)) := h1
  have dst : (hybridRadialGraph inc).Adj (Sum.inl (.inl b)) (Sum.inr (G.dst e)) := h2
  have mid : (hybridRadialGraph inc).Adj (Sum.inr (G.src e)) (Sum.inl (.inr e)) := Or.inl rfl
  exact ⟨⟨Q.concat src,by simp [len]⟩,⟨Q.concat dst,by simp [len]⟩,
    ⟨(Q.concat src).concat mid,by simp [len,Nat.add_assoc]⟩⟩

/-- All three indexed positions of an actual old frontier edge are inside
the radius-2k hybrid ball. This is what turns a potentially very long
frontier circuit into a short separating noose without changing parity. -/
theorem hybrid_frontier_in_ball {F : Type*} {G : FiniteMultigraph}
    (inc : F → Set G.Vertex) (left right : G.Edge → F) (a : F)
    (reach : ∀ b, (faceContactGraph inc).Reachable a b)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ inc (left e) ∧ v ∈ inc (right e))
    {k : ℕ} {e : G.Edge}
    (he : e ∈ radialLayerFrontier left right ((faceContactGraph inc).dist a) k) :
    ∀ v, G.IncidentAt e v →
      Sum.inr v ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl a)) (2*k) ∧
      Sum.inl (.inr e) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl a)) (2*k) := by
  intro v hv
  obtain ⟨b,lb,src,dst⟩ : ∃ b, (faceContactGraph inc).dist a b < k ∧
      G.src e ∈ inc b ∧ G.dst e ∈ inc b := by
    rcases he with h|h
    · exact ⟨left e,h.1,(incident e _ (Or.inl rfl)).1,(incident e _ (Or.inr rfl)).1⟩
    · exact ⟨right e,h.1,(incident e _ (Or.inl rfl)).2,(incident e _ (Or.inr rfl)).2⟩
  obtain ⟨P,len⟩ := (reach b).exists_walk_length_eq_dist
  obtain ⟨⟨q,hq⟩,⟨r,hr⟩,⟨s,hs⟩⟩ := hybrid_edge_in_ball_of_incident_low_face inc P src dst
  refine ⟨?_,⟨s,by omega⟩⟩
  rcases hv with e1|e2
  · rw [← e1]
    exact ⟨q,hq.trans (by omega)⟩
  · rw [← e2]
    exact ⟨r,hr.trans (by omega)⟩

end Q23.Repair
#print axioms Q23.Repair.hybrid_edge_in_ball_of_incident_low_face
#print axioms Q23.Repair.hybrid_frontier_in_ball
