import RepairCombingCutDualCotree

open Set SimpleGraph
namespace Q23.Repair

local instance (G : FiniteMultigraph) : Fintype G.Edge :=
  inferInstanceAs (Fintype (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

/-- Distinguish the two ends of a primal edge even when it is a loop. -/
def dartEndpoint (G : FiniteMultigraph) (k : G.Edge × Bool) : G.Vertex :=
  if k.2 then G.src k.1 else G.dst k.1

abbrev PrimalIncidentDart (G : FiniteMultigraph) (v : G.Vertex) :=
  {k : G.Edge × Bool // dartEndpoint G k = v}

/-- The exact edge-end incidences, in cyclic order, and their actual
intervening face corners. Each corner is shared by two successive darts
including the wrap; no linear ordering can be substituted for it. -/
structure DualFaceRotation {F : Type*} {G : FiniteMultigraph}
    (left right : G.Edge → F) (v : G.Vertex) where
  n : ℕ
  dart : Fin (n+1) ≃ PrimalIncidentDart G v
  corner : Fin (n+1) → F
  adjacent : ∀ i, let e := (dart i).val.1
    (left e = corner i ∧ right e = corner (i+1)) ∨
    (right e = corner i ∧ left e = corner (i+1))

theorem primal_dart_sum {G : FiniteMultigraph} (v : G.Vertex) (w : G.Edge → ZMod 2)
    [Fintype (PrimalIncidentDart G v)] :
    (∑ k : PrimalIncidentDart G v, w k.val.1) =
      ∑ e : G.Edge, ((if G.src e = v then w e else 0) +
        (if G.dst e = v then w e else 0)) := by
  classical
  let s := Finset.univ.filter (fun k : G.Edge × Bool => dartEndpoint G k = v)
  have hs (k : G.Edge × Bool) : k ∈ s ↔ dartEndpoint G k = v := by simp [s]
  rw [← Finset.sum_subtype s hs (fun k => w k.1)]
  change (∑ k ∈ Finset.univ.filter (fun k : G.Edge × Bool => dartEndpoint G k = v), w k.1) = _
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.univ_bool, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    Finset.sum_singleton]
  unfold dartEndpoint
  split_ifs <;> simp_all

theorem dual_frontier_even_of_rotation {F : Type*} {G : FiniteMultigraph}
    (left right : G.Edge → F)
    (rot : ∀ v : G.Vertex, IsEmpty (PrimalIncidentDart G v) ∨
      Nonempty (DualFaceRotation left right v))
    (side : F → Bool) (v : G.Vertex) :
    frontierDegreeParity (Finset.univ.filter (fun e => side (left e) ≠ side (right e))) v = 0 := by
  classical
  letI : Fintype (PrimalIncidentDart G v) := Fintype.ofFinite _
  let b (f : F) : ZMod 2 := if side f then 1 else 0
  let w (e : G.Edge) : ZMod 2 := if side (left e) ≠ side (right e) then 1 else 0
  have ht (e : G.Edge) : w e = b (left e) + b (right e) := by
    cases h1 : side (left e) <;> cases h2 : side (right e) <;> simp [w,b,h1,h2] <;> decide
  have hsum : frontierDegreeParity (Finset.univ.filter (fun e => side (left e) ≠ side (right e))) v =
      ∑ k : PrimalIncidentDart G v, w k.val.1 := by
    rw [primal_dart_sum]
    unfold frontierDegreeParity
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : side (left e) = side (right e) <;> simp [w,h]
  rw [hsum]
  rcases rot v with hempty | hcv
  · letI : IsEmpty (PrimalIncidentDart G v) := hempty
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
  · obtain ⟨cv⟩ := hcv
    rw [← Equiv.sum_comp cv.dart (fun k : PrimalIncidentDart G v => w k.val.1)]
    have term (i : Fin (cv.n+1)) : w (cv.dart i).val.1 =
        b (cv.corner i) + b (cv.corner (i+1)) := by
      rw [ht]
      rcases cv.adjacent i with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2]
      · rw [h1,h2,add_comm]
    simp only [term,Finset.sum_add_distrib]
    have he : (∑ i : Fin (cv.n+1), b (cv.corner (i+1))) = ∑ i : Fin (cv.n+1), b (cv.corner i) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (cv.n+1))) (fun i => b (cv.corner i))
    rw [he,← two_mul,show (2:ZMod 2) = 0 by decide,zero_mul]

theorem dual_complement_reachable_of_rotation {F : Type*} {G : FiniteMultigraph}
    (left right : G.Edge → F) (T : Set G.Edge)
    (full : ∀ f g, (dualSelectedGraph left right univ).Reachable f g)
    (rot : ∀ v : G.Vertex, IsEmpty (PrimalIncidentDart G v) ∨
      Nonempty (DualFaceRotation left right v))
    (tree_bridge : ∀ e ∈ T, ∀ P : GraphPath G, P.start = G.src e → P.finish = G.dst e →
      ¬ P.edgeSet ⊆ T \ {e}) :
    ∀ f g, (dualSelectedGraph left right Tᶜ).Reachable f g :=
  dual_complement_reachable left right T full (dual_frontier_even_of_rotation left right rot) tree_bridge

end Q23.Repair
#print axioms Q23.Repair.dual_complement_reachable_of_rotation
