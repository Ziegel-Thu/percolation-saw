import RepairCombingCutTwoRootPaths
import RepairPlane
import Mathlib.Data.List.OfFn

open SimpleGraph
namespace Q23.Repair

/-- A sequence of adjacent points lifts to the actual simple graph
walk with exactly its ordered vertex list. -/
theorem indexed_walk_exact_support
    {V : Type*} {H : SimpleGraph V} (n : ℕ) (v : Fin (n+1) → V)
    (hadj : ∀ i : Fin n, H.Adj (v i.castSucc) (v i.succ)) :
    ∃ p : H.Walk (v 0) (v (Fin.last n)), p.support = List.ofFn v := by
  induction n with
  | zero =>
    have h : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h]
    exact ⟨.nil,by simp [List.ofFn_succ]⟩
  | succ n ih =>
    let a (i : Fin (n+1)) := v i.succ
    have adj (i : Fin n) : H.Adj (a i.castSucc) (a i.succ) := hadj i.succ
    obtain ⟨p,hp⟩ := ih a adj
    have e : H.Adj (v 0) (a 0) := hadj 0
    have heq : a (Fin.last n) = v (Fin.last (n+1)) := Fin.succ_last n ▸ rfl
    let q := p.copy rfl heq
    refine ⟨.cons e q,?_⟩
    rw [Walk.support_cons,List.ofFn_succ]
    congr 1

/-- A simple original-edge path inside a specified simple subgraph is
an actual simple graph path with no loss of vertex labels. -/
theorem GraphPath.to_simpleGraph_exact_support
    {G : FiniteMultigraph} (P : GraphPath G) {H : SimpleGraph G.Vertex}
    (adj : ∀ i : Fin P.length, H.Adj (P.vertex i.castSucc) (P.vertex i.succ)) :
    ∃ q : H.Path P.start P.finish, q.val.support = List.ofFn P.vertex := by
  obtain ⟨w,hw⟩ := indexed_walk_exact_support P.length P.vertex adj
  have hpath : w.IsPath := by
    rw [Walk.isPath_def,hw,List.nodup_ofFn]
    exact P.vertex_injective
  exact ⟨⟨w,hpath⟩,hw⟩

theorem GraphPath.vertices_in_joined_short_chains
    {G : FiniteMultigraph} (P : GraphPath G) {H : SimpleGraph G.Vertex}
    (hc : H.Connected) (a b u v : G.Vertex) (e : H.Adj u v)
    (hab : a ≠ b) (hu : twoRootCap hc a b u = a) (hv : twoRootCap hc a b v = b)
    (adj : ∀ i : Fin P.length,
      (twoRootForest hc a b ⊔ SimpleGraph.edge u v).Adj (P.vertex i.castSucc) (P.vertex i.succ)) :
    ∀ z ∈ P.vertexSet, z ∈ twoRootChain hc a b P.start ∨ z ∈ twoRootChain hc a b P.finish ∨
      z ∈ twoRootChain hc a b u ∨ z ∈ twoRootChain hc a b v := by
  obtain ⟨q,hq⟩ := P.to_simpleGraph_exact_support adj
  rintro z ⟨i,rfl⟩
  apply twoRootForest_tree_path_support hc a b e hab hu hv q _ 
  rw [hq,List.mem_ofFn]
  exact ⟨i,rfl⟩

end Q23.Repair
#print axioms Q23.Repair.GraphPath.vertices_in_joined_short_chains
