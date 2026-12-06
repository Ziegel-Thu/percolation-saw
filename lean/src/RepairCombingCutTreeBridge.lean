import RepairCombingCutDualTreeCount
import RepairNormalizationData

open Set SimpleGraph
namespace Q23.Repair

/-- Exact primal tree bridge property transported back to named original
edges. Simplicity is used only to ensure that deleting one original
edge deletes precisely the associated unordered pair. -/
theorem primal_treeBridge_of_simpleGraph {G : FiniteMultigraph} (hG : SimpleFiniteGraph G)
    (T : SimpleGraph G.Vertex) (hT : T.IsAcyclic)
    (e : G.Edge) (he : T.Adj (G.src e) (G.dst e)) (P : GraphPath G)
    (hs : P.start = G.src e) (ht : P.finish = G.dst e)
    (hP : P.edgeSet ⊆ {f | T.Adj (G.src f) (G.dst f)} \ {e}) : False := by
  have hb := SimpleGraph.isBridge_iff.mp ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT) he)
  apply hb
  let R := T.deleteEdges {s(G.src e,G.dst e)}
  have H (i : ℕ) (hi : i < P.length+1) :
      R.Reachable (P.vertex 0) (P.vertex ⟨i,hi⟩) := by
    induction i with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      let j : Fin P.length := ⟨n,by omega⟩
      have hEdge := hP ⟨j,rfl⟩
      have hstep : R.Adj (P.vertex j.castSucc) (P.vertex j.succ) := by
        apply SimpleGraph.deleteEdges_adj.mpr
        have hA : T.Adj (G.src (P.edge j)) (G.dst (P.edge j)) := hEdge.1
        have hB : P.edge j ≠ e := hEdge.2
        rcases P.incidence j with ⟨h1,h2⟩|⟨h1,h2⟩
        · rw [← h1,← h2]
          refine ⟨hA,?_⟩
          intro hx
          have eq : s(G.src (P.edge j),G.dst (P.edge j)) = s(G.src e,G.dst e) := hx
          exact hB (hG.2 _ _ (Sym2.eq_iff.mp eq))
        · rw [← h1,← h2]
          refine ⟨hA.symm,?_⟩
          intro hx
          have eq : s(G.dst (P.edge j),G.src (P.edge j)) = s(G.src e,G.dst e) := hx
          exact hB (hG.2 _ _ (Sym2.eq_iff.mp (Sym2.eq_swap.trans eq)))
      exact (ih (by omega)).trans hstep.reachable
  have h' : R.Reachable P.start P.finish := H P.length (by omega)
  rw [hs,ht] at h'
  exact h' 

/-- Fully check the abstract dual-tree condition from a genuine original
primal tree and an exact cyclic-incidence rotation certificate. The
Euler count is exposed explicitly, not hidden inside a width assumption. -/
theorem exact_dual_cotree {G : FiniteMultigraph} {F : Type*} [Finite F] [Nonempty F]
    (hG : SimpleFiniteGraph G) (T : SimpleGraph G.Vertex) (hT : T.IsTree)
    (left right : G.Edge → F)
    (full : ∀ f g, (dualSelectedGraph left right univ).Reachable f g)
    (rot : ∀ v : G.Vertex, IsEmpty (PrimalIncidentDart G v) ∨
      Nonempty (DualFaceRotation left right v))
    (heuler : Nat.card {e : G.Edge | ¬ T.Adj (G.src e) (G.dst e)} + 1 ≤ Nat.card F) :
    (dualSelectedGraph left right {e | ¬ T.Adj (G.src e) (G.dst e)}).IsTree := by
  let S : Set G.Edge := {e | T.Adj (G.src e) (G.dst e)}
  exact dual_complement_isTree_of_euler left right S full rot
    (fun e he P hs ht hP => primal_treeBridge_of_simpleGraph hG T hT.isAcyclic e he P hs ht hP) heuler

end Q23.Repair
#print axioms Q23.Repair.exact_dual_cotree
