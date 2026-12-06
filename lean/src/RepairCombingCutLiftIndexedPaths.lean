import RepairCombingCutUniformSubdivisionChains
import Schoenflies.Graph.CycleJordan

open Set Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

theorem drawn_edgesCover_append {β : Type*} (a : β → ℝ → E) (W L : List β) :
    Graph.edgesCover a (W ++ L) = Graph.edgesCover a W ∪ Graph.edgesCover a L := by
  ext x
  simp only [Graph.mem_edgesCover_iff,List.mem_append,Set.mem_union]
  aesop

theorem drawn_edgesCover_reverse {β : Type*} (a : β → ℝ → E) (W : List β) :
    Graph.edgesCover a W.reverse = Graph.edgesCover a W := by
  ext x
  simp [Graph.mem_edgesCover_iff]

theorem path_append_single_junction {α β : Type*} {G : Graph α β}
    {x y z : α} {W L : List β} (P : G.IsPath x W y) (Q : G.IsPath y L z)
    (meet : ∀ p ∈ G.walkVertices x W, p ∈ G.walkVertices y L → p = y) :
    G.IsPath x (W ++ L) z := by
  induction P with
  | nil hx => simpa using Q
  | @cons x t y e W hl P fresh ih =>
    have hne : x ≠ y := fun he => fresh (he.symm ▸ P.target_mem_walkVertices)
    refine Graph.IsPath.cons hl
      (ih Q (fun p hp hq => meet p (Graph.mem_walkVertices_cons_of_mem hl hp) hq)) ?_
    intro hm
    rcases Graph.mem_walkVertices_iff.mp hm with e'|hm
    · exact fresh (e' ▸ Graph.mem_walkVertices_self)
    change x ∈ G.coveredVertices (W ++ L) at hm
    rw [Graph.coveredVertices_append] at hm
    rcases hm with h1|h2
    · exact fresh (Graph.mem_walkVertices_of_mem_covered h1)
    · exact hne (meet x Graph.mem_walkVertices_self (Graph.mem_walkVertices_of_mem_covered h2))

theorem drawn_walk_vertices_mem_cover {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) {x y : E} {L : List β} (P : G.IsWalk x L y) (ne : L ≠ [])
    {p : E} (hp : p ∈ G.walkVertices x L) : p ∈ Graph.edgesCover a L := by
  rcases Graph.mem_walkVertices_iff.mp hp with rfl|⟨e,he,w,hw⟩
  · exact P.left_mem_edgesCover h ne
  · exact Graph.mem_edgesCover he (h.edge_isArcBetween hw).left_mem

theorem lifted_edge_indexed_chain {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) {e : β} {u v : E} (hl : G.IsLink e u v) {n : ℕ} (hn : 0 < n) :
    ∃ W : List (IndexedSliceEdge G n),
      (indexedSliceGraph G n a).IsPath u W v ∧
      Graph.edgesCover (indexedSliceArc n a) W = Graph.edgeArc a e ∧
      (∀ q ∈ W, q.1.val = e) := by
  let old : ↑E(G) := ⟨e,hl.edge_mem⟩
  let W := indexedSliceChain old n 0 n (by omega)
  obtain ⟨P,hCover⟩ := indexedSliceChain_full h old hn
  have labels (q : IndexedSliceEdge G n) (hq : q ∈ W) : q.1.val = e :=
    congrArg Subtype.val ((indexedSliceChain_mem_iff old (by omega) q).mp hq).1
  rcases (h.edge_param hl.edge_mem).2.2.eq_and_eq_or_eq_and_eq hl with ⟨e0,e1⟩|⟨e0,e1⟩
  · rw [e0,e1] at P
    exact ⟨W,P,hCover,labels⟩
  · rw [e0,e1] at P
    exact ⟨W.reverse,P.reverse,(drawn_edgesCover_reverse _ _).trans hCover,
      fun q hq => labels q (List.mem_reverse.mp hq)⟩

/-- Arbitrary original simple paths, with reversed traversals allowed, lift
to actual simple indexed slice paths of identical complete geometric carrier.
Labels project onto original edge membership, independently of directions. -/
theorem lifted_path_indexed_subdivision {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) {u v : E} {L : List β} (P : G.IsPath u L v) {n : ℕ} (hn : 0 < n) :
    ∃ W : List (IndexedSliceEdge G n),
      (indexedSliceGraph G n a).IsPath u W v ∧
      Graph.edgesCover (indexedSliceArc n a) W = Graph.edgesCover a L ∧
      (∀ q ∈ W, q.1.val ∈ L) := by
  induction P with
  | nil hu =>
    exact ⟨[],.nil (Or.inl hu),by simp,by simp⟩
  | @cons u w v e L hl P fresh ih =>
    obtain ⟨A,PA,HA,la⟩ := lifted_edge_indexed_chain h hl hn
    obtain ⟨B,PB,HB,lb⟩ := ih
    have nonA : A ≠ [] := by
      intro hem
      exact h.ne_of_isLink hl ((hem ▸ PA.isWalk).eq_of_nil)
    have meet (x : E) (hx : x ∈ (indexedSliceGraph G n a).walkVertices u A)
        (hx' : x ∈ (indexedSliceGraph G n a).walkVertices w B) : x = w := by
      by_cases nonB : B = []
      · rwa [nonB,Graph.walkVertices_nil,Set.mem_singleton_iff] at hx'
      have hd := indexedSliceGraph_isDrawing (n := n) h
      have he := HA ▸ drawn_walk_vertices_mem_cover hd PA.isWalk nonA hx
      have hh := HB ▸ drawn_walk_vertices_mem_cover hd PB.isWalk nonB hx'
      exact h.first_edge_meets_rest hl (fun b hb => P.edge_mem hb) fresh he hh
    refine ⟨A++B,path_append_single_junction PA PB meet,?_,?_⟩
    · rw [drawn_edgesCover_append,HA,HB,Graph.edgesCover_cons]
    · intro q hq
      rcases List.mem_append.mp hq with hA|hB
      · exact List.mem_cons.mpr (Or.inl (la q hA))
      · exact List.mem_cons_of_mem _ (lb q hB)

end Q23.Repair
#print axioms Q23.Repair.lifted_path_indexed_subdivision
