import Schoenflies.FaceCyclesProof
import RepairCombingCutExactHybridMidpoint

open Set Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

/-- An ordered chain of nondegenerate straight pieces. Unlike the
algebraic boundary condition, this remembers the geometric starting
endpoint of the first atom, which is needed to split a true old edge. -/
inductive DirectedPieces : List Piece → E → E → Prop
  | nil (a : E) : DirectedPieces [] a a
  | cons {a b z : E} {L : List Piece} : a ≠ b →
      DirectedPieces L b z → DirectedPieces ((a,b)::L) a z

theorem DirectedPieces.isChainFrom {L : List Piece} {a b : E} (h : DirectedPieces L a b) :
    IsChainFrom L a b := by
  induction h with
  | nil x => exact isChainFrom_nil x
  | @cons a b z L ne hd ih =>
    have h₁ : IsChainFrom [(a,b)] a b := by intro f; simp
    exact h₁.append ih

theorem DirectedPieces.nondeg {L : List Piece} {a b : E} (h : DirectedPieces L a b) :
    ∀ p ∈ L, p.Nondeg := by
  induction h with
  | nil => simp
  | @cons a b z L ne hd ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ne
    · exact ih p hp

theorem DirectedPieces.splitHead {L : List Piece} {a b : E} (h : DirectedPieces L a b)
    (ne : a ≠ b) :
    ∃ (x : E) (T : List Piece), L = (a,x)::T ∧ a ≠ x ∧ DirectedPieces T x b := by
  cases h with
  | nil => exact (ne rfl).elim
  | cons h1 h2 => exact ⟨_,_,rfl,h1,h2⟩

theorem overlay_walk_directed_pieces {pieces : List Piece} {points : List E}
    (hd : Graph.IsDrawing (overlayGraph pieces points) segmentDrawing) {a b : E}
    {W : List Piece} (P : (overlayGraph pieces points).IsWalk a W b) :
    ∃ L : List Piece, DirectedPieces L a b ∧ cover L = Graph.edgesCover segmentDrawing W := by
  induction P with
  | nil h => exact ⟨[],.nil _,by simp⟩
  | @cons u w v e W hl P ih =>
    obtain ⟨L,D,cov⟩ := ih
    have he : Graph.edgeArc segmentDrawing e = segment ℝ u w := by
      rw [edgeArc_segmentDrawing]
      rcases (overlayGraph_isLink.mp hl).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact segment_symm ℝ _ _
    refine ⟨(u,w)::L,.cons (hd.ne_of_isLink hl) D,?_⟩
    rw [cover_cons,Graph.edgesCover_cons,he,cov]
    rfl

/-- An arbitrary finite polygonal carrier which is an actual arc has an
ordered nondegenerate atom chain. We select a true simple overlay path,
not an arbitrary polygonal walk which could backtrack. -/
theorem polygonal_arc_has_directed_pieces {A : Set E} {a b : E}
    (harc : IsArcBetween A a b) (poly : IsPolygonal A) (ne : a ≠ b) :
    ∃ L : List Piece, DirectedPieces L a b ∧ cover L = A := by
  classical
  obtain ⟨vs,rfl⟩ := poly
  let pieces := segsOf vs
  have cov : cover pieces = Schoenflies.poly vs := cover_segsOf_eq harc.left_mem harc.right_mem ne
  obtain ⟨pts₀,hEnds₀,hMeets₀⟩ := exists_cut_points pieces
  let pts := a :: b :: pts₀
  have hEnds : EndsAreCut pieces pts := fun P hP z hz => by simp [pts,hEnds₀ P hP z hz]
  have hMeets : MeetsAreCut pieces pts := by
    intro P hP Q hQ hPQ hne
    obtain ⟨u,v,huv,hu,hv⟩ := hMeets₀ P hP Q hQ hPQ hne
    exact ⟨u,v,huv,by simp [pts,hu],by simp [pts,hv]⟩
  have hnd : ∀ p ∈ pieces, p.Nondeg := segsOf_nondeg _
  have hd := overlayGraph_isDrawing pieces pts hnd hEnds hMeets
  obtain ⟨W,path⟩ := (overlayGraph_reaches hnd (cov.symm ▸ harc.isArc.isConnected.isPreconnected)
    hEnds hMeets (by simp [pts]) (by simp [pts])
    (cov.symm ▸ harc.left_mem) (cov.symm ▸ harc.right_mem)).exists_isPath
  have hW : W ≠ [] := fun h => ne ((h ▸ path.isWalk).eq_of_nil)
  have hsub : Graph.edgesCover segmentDrawing W ⊆ Schoenflies.poly vs := by
    rw [← cov, ← overlayGraph_pointSet pieces pts]
    exact Graph.edgesCover_subset_pointSet (fun e he => path.edge_mem he)
  have e := harc.eq_of_subset (hd.path_isArcBetween path hW) hsub
  obtain ⟨L,D,hL⟩ := overlay_walk_directed_pieces hd path.isWalk
  exact ⟨L,D,hL.trans e⟩

/-- A genuine split of a polygonal arc into registered half-polylines,
using the first nondegenerate piece, not a chord approximating the arc. -/
theorem polygonal_arc_has_registered_halves {A : Set E} {a b : E}
    (harc : IsArcBetween A a b) (poly : IsPolygonal A) (ne : a ≠ b) :
    ∃ c : E, ∃ first tail : List Piece, ∃ x : E,
      c ∈ openSegment ℝ a x ∧ first = [(a,c)] ∧ tail.head? = some (c,x) ∧
      cover (first ++ tail) = A ∧ IsChainFrom first a c ∧ IsChainFrom tail c b ∧
      ∃ old : List Piece, cover old = A ∧
        ∀ dir p q : E, hgt dir a ≠ hgt dir x →
          (parity dir first p+parity dir first q)+(parity dir tail p+parity dir tail q) =
            parity dir old p+parity dir old q := by
  obtain ⟨L,D,hL⟩ := polygonal_arc_has_directed_pieces harc poly ne
  obtain ⟨x,T,rfl,nx,DT⟩ := D.splitHead ne
  let c := midpoint ℝ a x
  have hc : c ∈ openSegment ℝ a x := by
    exact midpoint_mem_openSegment (𝕜 := ℝ) a x
  obtain ⟨h₁,h₂,h₃,h₄⟩ := split_old_polyline_for_hybrid hc D.isChainFrom
  exact ⟨c,[(a,c)],(c,x)::T,x,hc,rfl,rfl,h₃.trans hL,h₁,h₂,(a,x)::T,hL,h₄⟩

end Q23.Repair
#print axioms Q23.Repair.polygonal_arc_has_directed_pieces
#print axioms Q23.Repair.polygonal_arc_has_registered_halves
