import RepairCombingCutHybridRadius
import RepairCombingCutCycleIncidence
import RepairCombingCutIndexedWalk

open Set SimpleGraph Schoenflies
namespace Q23.Repair

/-- Concatenate indexed *walks* rather than just adjacent pairs. Useful
when a single exact original edge becomes two hybrid radial steps. -/
theorem indexed_walks_parity {V : Type*} {H : SimpleGraph V}
    (label : V → V → ZMod 2) (n : ℕ) (v : Fin (n+1) → V)
    (step : ∀ i : Fin n, H.Walk (v i.castSucc) (v i.succ)) :
    ∃ w : H.Walk (v 0) (v (Fin.last n)),
      frontierWalkParity label w = ∑ i : Fin n, frontierWalkParity label (step i) := by
  induction n with
  | zero =>
    have h : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h]
    exact ⟨.nil,by simp [frontierWalkParity]⟩
  | succ n ih =>
    let a (i : Fin (n+1)) := v i.castSucc
    let P (i : Fin n) : H.Walk (a i.castSucc) (a i.succ) := step i.castSucc
    obtain ⟨q,hq⟩ := ih a P
    let p : H.Walk (a (Fin.last n)) (v (Fin.last (n+1))) := step (Fin.last n)
    refine ⟨q.append p,?_⟩
    change frontierWalkParity label (q.append p) = _
    calc
      frontierWalkParity label (q.append p) =
          frontierWalkParity label q + frontierWalkParity label p :=
        frontierWalkParity_append label q p
      _ = _ := by rw [hq,Fin.sum_univ_castSucc]; rfl

/-- The odd labelled original frontier cycle lifts to a same-ball odd
closed walk without pushing any old edge across a face or changing sides. -/
theorem GraphCycle.hybrid_odd_walk_in_ball
    {F : Type*} {G : FiniteMultigraph} (inc : F → Set G.Vertex)
    (C : GraphCycle G) (root : F) (D : ℕ)
    (within : ∀ i : Fin C.length,
      (Sum.inr (C.vertex i)) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) D)
    (withinMid : ∀ i : Fin C.length,
      (Sum.inl (.inr (C.edge i))) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) D)
    (label : frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) D →
       frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) D → ZMod 2)
    (weight : G.Edge → ZMod 2)
    (transfer : ∀ i : Fin C.length,
      label ⟨Sum.inr (C.vertex i),within i⟩ ⟨Sum.inl (.inr (C.edge i)),withinMid i⟩ +
        label ⟨Sum.inl (.inr (C.edge i)),withinMid i⟩
          ⟨Sum.inr (C.vertex (cycleNext C.length (by have := C.length_ge_two; omega) i)),
            within (cycleNext C.length (by have := C.length_ge_two; omega) i)⟩ = weight (C.edge i))
    (odd : (∑ e ∈ C.edgeFinset, weight e) ≠ 0) :
    ∃ (x : frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) D)
      (w : ((hybridRadialGraph inc).induce (frontierBall (hybridRadialGraph inc)
        (Sum.inl (.inl root)) D)).Walk x x), frontierWalkParity label w ≠ 0 := by
  let H := hybridRadialGraph inc
  let S := frontierBall H (Sum.inl (.inl root)) D
  let A := H.induce S
  let z : Fin C.length := ⟨0,by have := C.length_ge_two; omega⟩
  let pos (i : Fin C.length) : S := ⟨Sum.inr (C.vertex i),within i⟩
  let m (i : Fin C.length) : S := ⟨Sum.inl (.inr (C.edge i)),withinMid i⟩
  let v : Fin (C.length+1) → S := Fin.lastCases (pos z) pos
  have h0 : v 0 = pos z := by
    have he : (0 : Fin (C.length+1)) = z.castSucc := by apply Fin.ext; rfl
    rw [he]
    exact Fin.lastCases_castSucc _
  have hlast : v (Fin.last C.length) = pos z := Fin.lastCases_last
  have hs (i : Fin C.length) :
      v i.succ = pos (cycleNext C.length (by have := C.length_ge_two; omega) i) := by
    by_cases hi : i.val+1 = C.length
    · have e₁ : i.succ = Fin.last C.length := Fin.ext hi
      have e₂ : cycleNext C.length (by have := C.length_ge_two; omega) i = z := by
        apply Fin.ext
        change (i.val+1)%C.length = 0
        rw [hi,Nat.mod_self]
      rw [e₁,hlast,e₂]
    · have hp : i.val+1 < C.length := by have := i.isLt; omega
      let j : Fin C.length := ⟨i.val+1,hp⟩
      have e₁ : i.succ = j.castSucc := Fin.ext rfl
      have e₂ : cycleNext C.length (by have := C.length_ge_two; omega) i = j := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hp
      rw [e₁,e₂]
      exact Fin.lastCases_castSucc _
  have hv (i : Fin C.length) : v i.castSucc = pos i := Fin.lastCases_castSucc _
  have e1 (i : Fin C.length) : A.Adj (v i.castSucc) (m i) := by
    rw [hv]
    rcases C.incidence i with h|h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have e2 (i : Fin C.length) : A.Adj (m i) (v i.succ) := by
    rw [hs]
    rcases C.incidence i with h|h
    · exact Or.inr h.2
    · exact Or.inl h.1
  let step (i : Fin C.length) : A.Walk (v i.castSucc) (v i.succ) :=
    Walk.cons (e1 i) (Walk.cons (e2 i) Walk.nil)
  have val (i : Fin C.length) : frontierWalkParity label (step i) = weight (C.edge i) := by
    change label (v i.castSucc) (m i) + (label (m i) (v i.succ) + 0) = _
    rw [add_zero,hv,hs]
    exact transfer i
  obtain ⟨p,hp⟩ := indexed_walks_parity label C.length v step
  have hsum : (∑ i : Fin C.length, weight (C.edge i)) =
      ∑ e ∈ C.edgeFinset, weight e := by
    letI : DecidableEq G.Edge := inferInstanceAs (DecidableEq (Fin G.edgeCount))
    exact (Finset.sum_image (fun _ _ _ _ he => C.edge_injective he)).symm
  simp_rw [val,hsum] at hp
  revert p
  rw [h0,hlast]
  exact fun p hp => ⟨pos z,p,hp ▸ odd⟩

theorem hybrid_half_tags_equal_original
    {V : Type*} {H : SimpleGraph V} (P : PlanePolylineLabelling H)
    (dir m o : Schoenflies.Plane) (x y z : V) (edge : List Piece)
    (exactPieces : SameEdges (P.pieces x y ++ P.pieces y z) edge) :
    P.label dir m o x y + P.label dir m o y z =
      parity dir edge m + parity dir edge o := by
  unfold PlanePolylineLabelling.label
  rw [← exactPieces.parity_eq dir m,← exactPieces.parity_eq dir o]
  simp only [parity_append]
  ring

/-- A long essential original frontier forces a genuinely short hybrid
separating curve. Exactly the visited original vertices are charged; the
auxiliary face centers and true old edge midpoints are not charged. -/
theorem hybrid_frontier_has_short_essential_separator
    {F : Type*} {G : FiniteMultigraph} (inc : F → Set G.Vertex)
    (left right : G.Edge → F) (root : F) (k : ℕ) (C : GraphCycle G)
    (reach : ∀ b, (faceContactGraph inc).Reachable root b)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ inc (left e) ∧ v ∈ inc (right e))
    (front : C.edgeSet ⊆ radialLayerFrontier left right ((faceContactGraph inc).dist root) k)
    (P : PlanePolylineLabelling ((hybridRadialGraph inc).induce
      (frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) (2*k))))
    (dir m o : Schoenflies.Plane) (hd : Schoenflies.Plane.IsDirection dir)
    (gen : ∀ ⦃x y⦄ (w : ((hybridRadialGraph inc).induce
       (frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) (2*k))).Walk x y),
         ∀ t ∈ P.walkPieces w, hgt dir t.1 ≠ hgt dir t.2)
    (weight : G.Edge → ZMod 2)
    (registered : ∀ (i : Fin C.length)
      (h₁ : (Sum.inr (C.vertex i)) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) (2*k))
      (h₂ : (Sum.inl (.inr (C.edge i))) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) (2*k))
      (h₃ : (Sum.inr (C.vertex (cycleNext C.length (by have := C.length_ge_two; omega) i))) ∈
        frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) (2*k)),
      P.label dir m o ⟨_,h₁⟩ ⟨_,h₂⟩ + P.label dir m o ⟨_,h₂⟩ ⟨_,h₃⟩ = weight (C.edge i))
    (odd : (∑ e ∈ C.edgeFinset, weight e) ≠ 0) :
    let H := hybridRadialGraph inc
    let S := frontierBall H (Sum.inl (.inl root)) (2*k)
    ∃ (x : S) (w : (H.induce S).Walk x x), w.IsCycle ∧
      (w.darts.countP fun d => hybridOriginalColor inc d.fst.val) ≤ 2*k ∧
      frontierWalkParity (P.label dir m o) w ≠ 0 ∧
      ∀ U : Set Schoenflies.Plane, IsPreconnected U → U ⊆ (cover (P.walkPieces w))ᶜ →
        m ∈ U → o ∉ U := by
  let S := frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) (2*k)
  have h (i : Fin C.length) : G.IncidentAt (C.edge i) (C.vertex i) := by
    rcases C.incidence i with hh|hh
    · exact Or.inl hh.1
    · exact Or.inr hh.2
  have aVertex (i : Fin C.length) : Sum.inr (C.vertex i) ∈ S :=
    (hybrid_frontier_in_ball inc left right root reach incident (front ⟨i,rfl⟩) _ (h i)).1
  have aMid (i : Fin C.length) : Sum.inl (.inr (C.edge i)) ∈ S :=
    (hybrid_frontier_in_ball inc left right root reach incident (front ⟨i,rfl⟩) _ (h i)).2
  obtain ⟨_,W,hOdd⟩ := C.hybrid_odd_walk_in_ball inc root (2*k) aVertex aMid
    (P.label dir m o) weight (fun i => registered i _ _ _) odd
  let color : ((hybridRadialGraph inc).induce S).Coloring Bool :=
    Coloring.mk (fun x => hybridOriginalColor inc x.val)
      (fun ee => (hybridOriginalColor inc).valid ee)
  exact frontierBall_short_separating_cycle_radial_budget (Sum.inl (Sum.inl root) : (F ⊕ G.Edge) ⊕ G.Vertex) (2*k) P
    color dir m o hd gen W hOdd

end Q23.Repair
#print axioms Q23.Repair.GraphCycle.hybrid_odd_walk_in_ball
#print axioms Q23.Repair.hybrid_frontier_has_short_essential_separator
