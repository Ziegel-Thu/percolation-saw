import Schoenflies.Graph.CycleJordan

open Set Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair

local notation "E" => Schoenflies.Plane

/-- Same-time parameters for a pair of actual drawable arcs. The safety
predicate is propagated locally from individual matched edge traversals. -/
structure MatchedDrawnArc (A B : Set E) (a b : E) (safe : E → E → Prop) where
  left : ℝ → E
  right : ℝ → E
  leftC : ContinuousOn left I
  rightC : ContinuousOn right I
  leftI : InjOn left I
  rightI : InjOn right I
  leftImg : left '' I = A
  rightImg : right '' I = B
  leftStart : left 0 = a
  rightStart : right 0 = a
  leftEnd : left 1 = b
  rightEnd : right 1 = b
  matched : ∀ t ∈ I, safe (left t) (right t)

theorem matchedConcatenate_compat {safe : E → E → Prop} {f g f' g' : ℝ → E}
    (left : ∀ t ∈ I, safe (f t) (f' t)) (right : ∀ t ∈ I, safe (g t) (g' t)) :
    ∀ t ∈ I, safe (concatenate f g t) (concatenate f' g' t) := by
  intro t ht
  by_cases h : t ≤ 1/2
  · rw [concatenate_of_le h,concatenate_of_le h]
    exact left _ (double_mem_I ⟨ht.1,h⟩)
  · rw [concatenate_of_not_le h,concatenate_of_not_le h]
    exact right _ (doubleBack_mem_I ⟨(not_le.mp h).le,ht.2⟩)

theorem MatchedDrawnArc.nonempty_of_arcs {A B : Set E} {a b : E} {safe : E → E → Prop}
    (hA : IsArcBetween A a b) (hB : IsArcBetween B a b)
    (hs : ∀ x ∈ A, ∀ y ∈ B, safe x y) :
    Nonempty (MatchedDrawnArc A B a b safe) := by
  obtain ⟨f,fc,fi,fr,f0,f1⟩ := hA
  obtain ⟨g,gc,gi,gr,g0,g1⟩ := hB
  refine ⟨⟨f,g,fc,gc,fi,gi,fr,gr,f0,g0,f1,g1,fun t ht => ?_⟩⟩
  exact hs _ (fr ▸ ⟨t,ht,rfl⟩) _ (gr ▸ ⟨t,ht,rfl⟩)

noncomputable def MatchedDrawnArc.append {A B C D : Set E} {a b c : E} {safe : E → E → Prop}
    (P : MatchedDrawnArc A B a b safe) (Q : MatchedDrawnArc C D b c safe)
    (hm : ∀ z ∈ A, z ∈ C → z = b) (hm' : ∀ z ∈ B, z ∈ D → z = b) :
    MatchedDrawnArc (A ∪ C) (B ∪ D) a c safe := by
  have lmid := P.leftEnd.trans Q.leftStart.symm
  have rmid := P.rightEnd.trans Q.rightStart.symm
  refine ⟨concatenate P.left Q.left,concatenate P.right Q.right,
    continuousOn_concatenate P.leftC Q.leftC lmid, continuousOn_concatenate P.rightC Q.rightC rmid,
    injOn_concatenate P.leftI Q.leftI lmid ?_,injOn_concatenate P.rightI Q.rightI rmid ?_,
    ?_,?_,?_,?_,?_,?_,matchedConcatenate_compat P.matched Q.matched⟩
  · intro y h1 h2
    exact (hm y (P.leftImg ▸ h1) (Q.leftImg ▸ h2)).trans P.leftEnd.symm
  · intro y h1 h2
    exact (hm' y (P.rightImg ▸ h1) (Q.rightImg ▸ h2)).trans P.rightEnd.symm
  · rw [image_concatenate lmid,P.leftImg,Q.leftImg]
  · rw [image_concatenate rmid,P.rightImg,Q.rightImg]
  · rw [concatenate_zero,P.leftStart]
  · rw [concatenate_zero,P.rightStart]
  · rw [concatenate_one,Q.leftEnd]
  · rw [concatenate_one,Q.rightEnd]

/-- Traverse both drawings of the same nonempty indexed graph path, with
a common recursive subdivision. No untracked reparametrization is used. -/
theorem paired_drawn_path {β : Type*} {G : Graph E β} {f g : β → ℝ → E}
    (hf : Graph.IsDrawing G f) (hg : Graph.IsDrawing G g) {u v : E} {L : List β}
    (P : G.IsPath u L v) (nonempty : L ≠ []) (safe : E → E → Prop)
    (perEdge : ∀ e ∈ L, ∀ x ∈ Graph.edgeArc f e, ∀ y ∈ Graph.edgeArc g e, safe x y) :
    Nonempty (MatchedDrawnArc (Graph.edgesCover f L) (Graph.edgesCover g L) u v safe) := by
  induction P with
  | nil => exact absurd rfl nonempty
  | @cons u w v e W hl hP hfresh ih =>
    obtain ⟨A⟩ := MatchedDrawnArc.nonempty_of_arcs (hf.edge_isArcBetween hl) (hg.edge_isArcBetween hl)
      (perEdge e (List.mem_cons_self ..))
    rcases eq_or_ne W [] with rfl|hW
    · obtain rfl : w = v := hP.isWalk.eq_of_nil
      exact ⟨by simpa using A⟩
    · obtain ⟨B⟩ := ih hW (fun e he => perEdge e (List.mem_cons_of_mem _ he))
      rw [Graph.edgesCover_cons,Graph.edgesCover_cons]
      exact ⟨A.append B
        (fun z h1 h2 => hf.first_edge_meets_rest hl (fun e he => hP.edge_mem he) hfresh h1 h2)
        (fun z h1 h2 => hg.first_edge_meets_rest hl (fun e he => hP.edge_mem he) hfresh h1 h2)⟩

/-- Shared closed parametrization for the exact same labelled cycle in two
plane drawings, with edgewise interpolant safety for the common times. -/
theorem paired_drawn_cycle {β : Type*} {G : Graph E β} {f g : β → ℝ → E}
    (hf : Graph.IsDrawing G f) (hg : Graph.IsDrawing G g) {e : β} {u v : E} {L : List β}
    (P : G.IsCycleThrough e u v L) (safe : E → E → Prop)
    (perEdge : ∀ b ∈ e :: L, ∀ x ∈ Graph.edgeArc f b, ∀ y ∈ Graph.edgeArc g b, safe x y) :
    ∃ F H : ℝ → E, IsLoop F ∧ IsLoop H ∧ F '' I = Graph.edgesCover f (e :: L) ∧
      H '' I = Graph.edgesCover g (e :: L) ∧ ∀ t ∈ I, safe (F t) (H t) := by
  have nonempty : L ≠ [] := fun h => hf.ne_of_isLink P.isLink ((h ▸ P.isPath.isWalk).eq_of_nil)
  obtain ⟨A⟩ := paired_drawn_path hf hg P.isPath nonempty safe
    (fun b hb => perEdge b (List.mem_cons_of_mem _ hb))
  obtain ⟨B⟩ := MatchedDrawnArc.nonempty_of_arcs
    (hf.edge_isArcBetween P.isLink).reverse (hg.edge_isArcBetween P.isLink).reverse
    (perEdge e (List.mem_cons_self ..))
  have lmid := A.leftEnd.trans B.leftStart.symm
  have rmid := A.rightEnd.trans B.rightStart.symm
  refine ⟨concatenate A.left B.left,concatenate A.right B.right,
    IsLoop.concatenate A.leftC A.leftI B.leftC B.leftI lmid (B.leftEnd.trans A.leftStart.symm) ?_,
    IsLoop.concatenate A.rightC A.rightI B.rightC B.rightI rmid (B.rightEnd.trans A.rightStart.symm) ?_,
    ?_,?_,matchedConcatenate_compat A.matched B.matched⟩
  · intro z hz hz'
    rw [A.leftImg] at hz
    rw [B.leftImg] at hz'
    rw [A.leftStart,A.leftEnd]
    exact hf.detour_meets_edge P hz hz'
  · intro z hz hz'
    rw [A.rightImg] at hz
    rw [B.rightImg] at hz'
    rw [A.rightStart,A.rightEnd]
    exact hg.detour_meets_edge P hz hz'
  · rw [image_concatenate lmid,A.leftImg,B.leftImg,Graph.edgesCover_cons,union_comm]
  · rw [image_concatenate rmid,A.rightImg,B.rightImg,Graph.edgesCover_cons,union_comm]
end Q23.Repair
#print axioms Q23.Repair.paired_drawn_cycle
