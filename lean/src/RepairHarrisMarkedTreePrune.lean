import RepairHarrisMarkedComponent
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Set SimpleGraph
namespace Q23.RepairPercolation.Harris

structure MarkedTreePruning {V : Type} (G : SimpleGraph V) (B : Finset V) where
  carrier : Set V
  T : SimpleGraph carrier
  tree : T.IsTree
  edge : ∀ {x y : carrier}, T.Adj x y → G.Adj x.val y.val
  marks : ∀ v ∈ B, v ∈ carrier
  degreeTwo : ∀ v : carrier, v.val ∉ B →
    ∃ x y : carrier, x ≠ y ∧ T.Adj v x ∧ T.Adj v y

/-- Choose an actual spanning tree, then keep the carrier of the simple
paths from one boundary mark to all the others. Non-marks on that carrier
are strictly internal to a path and retain two distinct neighbors. -/
theorem actual_marked_tree_pruning {V : Type} [Fintype V] (G : SimpleGraph V)
    (hg : G.Connected) (B : Finset V) (hB : B.Nonempty) :
    Nonempty (MarkedTreePruning G B) := by
  classical
  obtain ⟨root, hr⟩ := hB
  obtain ⟨T,hT,hTree⟩ := hg.exists_isTree_le
  have pathE (b : B) : ∃ p : T.Walk root b.val, p.IsPath :=
    (hTree.existsUnique_path root b.val).exists
  choose P hp using pathE
  let W : Set V := {x | ∃ b : B, x ∈ (P b).support}
  have hroot : root ∈ W := ⟨⟨root,hr⟩,(P ⟨root,hr⟩).start_mem_support⟩
  have markW (b : V) (hb : b ∈ B) : b ∈ W := ⟨⟨b,hb⟩,(P ⟨b,hb⟩).end_mem_support⟩
  have hWalk (x : W) : (T.induce W).Reachable ⟨root,hroot⟩ x := by
    obtain ⟨b,hx⟩ := x.property
    let q := (P b).takeUntil x.val hx
    exact ⟨q.induce W (fun y hy => ⟨b,(P b).support_takeUntil_subset_support hx hy⟩)⟩
  have hConn : (T.induce W).Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨root,hroot⟩,hWalk⟩
  refine ⟨⟨W,T.induce W,⟨hConn,hTree.isAcyclic.induce W⟩,fun h => hT h,markW,?_⟩⟩
  intro x hxB
  obtain ⟨b,hxb⟩ := x.property
  obtain ⟨i,hi,ile⟩ := Walk.mem_support_iff_exists_getVert.mp hxb
  have hpos : 0 < i := by
    by_contra! h
    have e : i = 0 := by omega
    rw [e,Walk.getVert_zero] at hi
    exact hxB (hi ▸ hr)
  have hib : i < (P b).length := by
    by_contra! h
    have e : i = (P b).length := by omega
    rw [e,Walk.getVert_length] at hi
    exact hxB (hi ▸ b.property)
  let xl : W := ⟨(P b).getVert (i-1),b,(P b).getVert_mem_support _⟩
  let xr : W := ⟨(P b).getVert (i+1),b,(P b).getVert_mem_support _⟩
  refine ⟨xl,xr,?_,?_,?_⟩
  · intro he
    have h' := (hp b).getVert_injOn (show i-1 ≤ (P b).length by omega)
      (show i+1 ≤ (P b).length by omega) (congrArg (fun z : W => z.val) he)
    omega
  · change T.Adj x.val ((P b).getVert (i-1))
    rw [← hi]
    have hen : i-1+1 = i := by omega
    exact Adj.symm (hen ▸ (P b).adj_getVert_succ (by omega : i-1 < (P b).length))
  · change T.Adj x.val ((P b).getVert (i+1))
    rw [← hi]
    exact (P b).adj_getVert_succ hib

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_marked_tree_pruning
