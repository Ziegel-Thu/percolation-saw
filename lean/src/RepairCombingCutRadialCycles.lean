import RepairCombingCutRadialParityTransfer

open Set SimpleGraph Schoenflies
namespace Q23.Repair

/-- Exact single-level composition from actual rotation and dual face
access. The output is an original simple graph cycle, not a dual curve
or an unordered collection of primal arcs. Its two possible parity
types isolate precisely the essential-versus-contractible decision. -/
theorem radial_frontier_marked_cycle_of_dual_access
    {G : FiniteMultigraph} {F : Type*}
    (left right : G.Edge → F) (level : F → ℕ) (n : ℕ)
    (rot : ∀ v : G.Vertex, IsEmpty (PrimalIncidentDart G v) ∨
      Nonempty (DualFaceRotation left right v))
    (E : Finset G.Edge) (hE : (↑E : Set G.Edge) = radialLayerFrontier left right level n)
    (hnoloop : ∀ e ∈ E, G.src e ≠ G.dst e)
    (point : G.Vertex → Schoenflies.Plane) (pieces : G.Edge → List Piece)
    (hchain : ∀ e ∈ E, IsChainFrom (pieces e) (point (G.src e)) (point (G.dst e)))
    (sample : F → Schoenflies.Plane) (dir a : Schoenflies.Plane)
    (hd : Schoenflies.Plane.IsDirection dir)
    (hlev : ∀ p ∈ E.toList.flatMap pieces, hgt dir p.1 ≠ hgt dir p.2)
    (steps : ∀ ⦃u v⦄, (dualSelectedGraph left right univ).Adj u v →
      FrontierDualStep dir (E.toList.flatMap pieces) (sample u) (sample v)
        (decide ((level u < n) ≠ (level v < n))))
    {u v : F} (w : (dualSelectedGraph left right univ).Walk u v)
    (hU : level u < n) (hV : n ≤ level v) :
    ∃ C : GraphCycle G, C.edgeFinset ⊆ E ∧
      (parity dir (C.edgeFinset.toList.flatMap pieces) a ≠
          parity dir (C.edgeFinset.toList.flatMap pieces) (sample v) ∨
       (parity dir (C.edgeFinset.toList.flatMap pieces) (sample u) ≠
          parity dir (C.edgeFinset.toList.flatMap pieces) a ∧
        parity dir (C.edgeFinset.toList.flatMap pieces) (sample u) ≠
          parity dir (C.edgeFinset.toList.flatMap pieces) (sample v))) := by
  classical
  let b (f : F) : Bool := decide (level f < n)
  have hb : b u ≠ b v := by simp [b,hU,not_lt.mpr hV]
  have hsteps : ∀ ⦃x y⦄, (dualSelectedGraph left right univ).Adj x y →
      FrontierDualStep dir (E.toList.flatMap pieces) (sample x) (sample y)
        (decide (b x ≠ b y)) := by
    intro x y hxy
    have eq : decide (b x ≠ b y) = decide ((level x < n) ≠ (level y < n)) := by
      dsimp [b]
      by_cases hx : level x < n <;> by_cases hy : level y < n <;> simp_all
    rw [eq]
    exact steps hxy
  have he := radialLayerFrontier_even left right level n rot E hE
  have hC := evenFrontier_polygonal_closed E he point pieces hchain
  have ho := radialFrontier_odd_of_dual_access E pieces sample b dir hd hlev hC hsteps w hb
  obtain ⟨C,hCE,hC'⟩ := radial_frontier_three_mark_cycle E he hnoloop
    (fun e => parity dir (pieces e) (sample u)) (fun e => parity dir (pieces e) a)
    (fun e => parity dir (pieces e) (sample v)) ho
  refine ⟨C,hCE,?_⟩
  simpa only [frontier_parity_flatMap] using hC'

/-- Simple cycles chosen on distinct exact face-contact distance layers
are disjoint in the original vertex labels. -/
theorem radial_layer_cycles_vertex_disjoint
    {G : FiniteMultigraph} {F : Type*}
    (left right : G.Edge → F) (inc : F → Set G.Vertex) (root : F)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ inc (left e) ∧ v ∈ inc (right e))
    {n m : ℕ} (hne : n ≠ m) {C K : GraphCycle G}
    (hC : C.edgeSet ⊆ radialLayerFrontier left right ((faceContactGraph inc).dist root) n)
    (hK : K.edgeSet ⊆ radialLayerFrontier left right ((faceContactGraph inc).dist root) m) :
    Disjoint C.vertexSet K.vertexSet := by
  rw [Set.disjoint_left]
  rintro x ⟨i,rfl⟩ ⟨j,hj⟩
  have hi : G.IncidentAt (C.edge i) (C.vertex i) :=
    (C.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hj' : G.IncidentAt (K.edge j) (C.vertex i) := by
    rw [← hj]
    exact (K.incidence j).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  exact radial_distinct_levels_are_vertex_disjoint left right inc root incident hne
    (hC ⟨i,rfl⟩) (hK ⟨j,rfl⟩) _ hi hj'

end Q23.Repair
#print axioms Q23.Repair.radial_frontier_marked_cycle_of_dual_access
#print axioms Q23.Repair.radial_layer_cycles_vertex_disjoint
