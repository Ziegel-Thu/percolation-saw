import RepairDualCoverRaySpec
import Mathlib.Combinatorics.SimpleGraph.Paths

open Set SimpleGraph
namespace Q23.RepairPercolation

private theorem bond_dual_adj (e : CoverDualBond) :
    latticeAdj (coverDualSrc e) (coverDualDst e) := by
  rcases e with ⟨b,x,y⟩
  cases b <;> simp [coverDualSrc,coverDualDst,latticeAdj,
    show x-(x+1) = -1 by omega,show y-(y+1) = -1 by omega]

private theorem bond_primal_adj (e : CoverDualBond) :
    latticeAdj (coverPrimalSrc e) (coverPrimalDst e) := by
  rcases e with ⟨b,x,y⟩
  cases b <;> simp [coverPrimalSrc,coverPrimalDst,latticeAdj,
    show x-(x+1) = -1 by omega,show y-(y+1) = -1 by omega]

private theorem lattice_symm_dual_cover {x y : Vertex} (h : latticeAdj x y) : latticeAdj y x := by
  unfold latticeAdj at h ⊢
  rw [← Int.natAbs_neg (y.1-x.1),neg_sub,← Int.natAbs_neg (y.2-x.2),neg_sub]
  exact h

private theorem bond_physical_match (e : CoverDualBond) :
    dualEdge (edgeOfAdjacent (coverPrimalSrc e) (coverPrimalDst e) (bond_primal_adj e)) =
      edgeOfAdjacent (coverDualSrc e) (coverDualDst e) (bond_dual_adj e) := by
  rcases e with ⟨b,x,y⟩
  cases b
  · have H := dual_vertical (x+1,y)
    change dualEdge (edgeOfAdjacent (x+1,y) (x+1,y+1) _) =
      edgeOfAdjacent (x,y) (x+1,y) _
    simp only [Prod.fst, Prod.snd, add_sub_cancel_right] at H
    convert H using 1 <;> rfl
  · have H := dual_horizontal (x,y+1)
    change dualEdge (edgeOfAdjacent (x,y+1) (x+1,y+1) _) =
      edgeOfAdjacent (x,y) (x,y+1) _
    simp only [Prod.fst, Prod.snd, add_sub_cancel_right] at H
    convert H using 1 <;> rfl

private theorem boundary_physical_closed {S : Finset Vertex} {e : CoverDualBond}
    {ω : Environment} (he : coverFrontier S e)
    (hclosed : ∀ x ∈ S, ∀ y, openAdj ω x y → y ∈ S) :
    ω (edgeOfAdjacent (coverPrimalSrc e) (coverPrimalDst e) (bond_primal_adj e)) = false := by
  by_contra! h
  have hop : openAdj ω (coverPrimalSrc e) (coverPrimalDst e) :=
    ⟨bond_primal_adj e,Bool.eq_true_of_not_eq_false h⟩
  have hadj := lattice_symm_dual_cover (bond_primal_adj e)
  have flipped : openAdj ω (coverPrimalDst e) (coverPrimalSrc e) := by
    refine ⟨hadj,?_⟩
    have eq : edgeOfAdjacent (coverPrimalDst e) (coverPrimalSrc e) hadj =
        edgeOfAdjacent (coverPrimalSrc e) (coverPrimalDst e) (bond_primal_adj e) :=
      Subtype.ext Sym2.eq_swap
    rw [eq]
    exact Bool.eq_true_of_not_eq_false h
  exact he ⟨fun hp => hclosed _ hp _ hop,fun hd => hclosed _ hd _ flipped⟩

private theorem frontier_adj_is_lattice {E : Finset CoverDualBond} {x y : Vertex}
    (h : coverBondAdj E x y) : latticeAdj x y := by
  obtain ⟨e,_,hxy⟩ := h
  rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bond_dual_adj e
  · exact lattice_symm_dual_cover (bond_dual_adj e)

private theorem frontier_adj_is_closed {S : Finset Vertex} {E : Finset CoverDualBond}
    {ω : Environment} {x y : Vertex}
    (hclosed : ∀ x ∈ S, ∀ y, openAdj ω x y → y ∈ S)
    (hE : ∀ e ∈ E, coverFrontier S e) (h : coverBondAdj E x y)
    (hxy : latticeAdj x y) :
    ∃ e : Edge, ω e = false ∧ dualEdge e = edgeOfAdjacent x y hxy := by
  obtain ⟨e,he,r⟩ := h
  refine ⟨_,boundary_physical_closed (hE e he) hclosed,?_⟩
  rw [bond_physical_match]
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · apply Subtype.ext
    exact Sym2.eq_swap

theorem actual_cover_boundary_walk_adapter : CoverBoundaryWalkAdapter := by
  classical
  intro S E ω L hclosed hE k l hk hl hconn
  let G : SimpleGraph Vertex := {
    Adj := coverBondAdj E
    symm := ⟨fun _ _ ⟨e,he,h⟩ => ⟨e,he,h.symm⟩⟩
    loopless := ⟨fun x h => by have hh := frontier_adj_is_lattice h; simp [latticeAdj] at hh⟩ }
  obtain ⟨w⟩ := (G.reachable_iff_reflTransGen (k,0) (l,0)).mpr hconn
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  let γ : SAW (k,0) p.length :=
    ⟨fun i => p.getVert i.val,p.getVert_zero,
      fun i => frontier_adj_is_lattice (p.adj_getVert_succ i.isLt),
      fun i j h => Fin.ext (hp.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h)⟩
  let r := k.natAbs
  have rk : (r : ℤ) = k := Int.ofNat_natAbs_of_nonneg (by omega)
  have hr : L ≤ r := by omega
  refine ⟨r,hr,(k,0),?_,p.length,γ,?_,?_⟩
  · have hr' : (r : ℝ) = (k : ℝ) := by exact_mod_cast rk
    simp only [box,Set.mem_setOf_eq,Int.cast_zero,sub_zero]
    have hk0 : 0 ≤ (k : ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
    simp only [abs_of_nonneg hk0,abs_zero]
    constructor <;> linarith
  · intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact frontier_adj_is_closed hclosed hE (p.adj_getVert_succ i.isLt) (γ.adjacent i)
  · change p.getVert p.length ∉ box (k,0) (r : ℝ)
    rw [p.getVert_length]
    intro hb
    have hr' : (r : ℝ) = (k : ℝ) := by exact_mod_cast rk
    have hl' : (l : ℝ) < 0 := by exact_mod_cast (show l < 0 by omega)
    change |(l : ℝ)-(k : ℝ)| ≤ (r : ℝ) ∧ _ at hb
    have hh := (abs_le.mp hb.1).1
    linarith

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.actual_cover_boundary_walk_adapter
