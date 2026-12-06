import RepairCombingCutLiftIndexedPaths

open Set Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- Lift every actual original cycle through uniform subdivision, keeping
the exact original geometric carrier. A slice of the distinguished original
edge is the new distinguished edge. The two endpoints of the original
detour are threaded in the true orientation of that first slice. -/
theorem lifted_cycle_indexed_subdivision {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) {e : β} {u v : E} {L : List β}
    (P : G.IsCycleThrough e u v L) {n : ℕ} (hn : 0 < n) :
    ∃ (e' : IndexedSliceEdge G n) (u' v' : E) (W : List (IndexedSliceEdge G n)),
      e'.1.val = e ∧ (indexedSliceGraph G n a).IsCycleThrough e' u' v' W ∧
      Graph.edgesCover (indexedSliceArc n a) (e' :: W) = Graph.edgesCover a (e :: L) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let n := k+1
  let old : ↑E(G) := ⟨e,P.isLink.edge_mem⟩
  let E0 : IndexedSliceEdge G n := (old,⟨0,by omega⟩)
  let G' := indexedSliceGraph G n a
  let p := indexedSplitVertex a e n
  let T := indexedSliceChain old n 1 k (by omega)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have p0 : p 0 = a e 0 := by simp [p,indexedSplitVertex]
  have pn : p n = a e 1 := by simp [p,indexedSplitVertex,hnR.ne']
  obtain ⟨PT,VT⟩ := indexedSliceChain_path_vertices h old hn 1 k (by omega)
  have PT' : G'.IsPath (p 1) T (a e 1) := by
    change G'.IsPath (p 1) T (p (1+k)) at PT
    rwa [show 1+k=n by omega,pn] at PT
  have e0Link : G'.IsLink E0 (a e 0) (p 1) := by
    apply Or.inl
    simp [E0,old,p,indexedSliceArc,indexedSplitTime,indexedSplitVertex]
  obtain ⟨B,PB,HB,labelB⟩ := lifted_path_indexed_subdivision h P.isPath hn
  have hEnds : (a e 0 = u ∧ a e 1 = v) ∨ (a e 0 = v ∧ a e 1 = u) :=
    (h.edge_param P.isLink.edge_mem).2.2.eq_and_eq_or_eq_and_eq P.isLink
  have detour : ∃ C : List (IndexedSliceEdge G n), G'.IsPath (a e 1) C (a e 0) ∧
      Graph.edgesCover (indexedSliceArc n a) C = Graph.edgesCover a L ∧
      ∀ q ∈ C, q.1.val ∈ L := by
    rcases hEnds with ⟨e0,e1⟩|⟨e0,e1⟩
    · refine ⟨B.reverse,?_,(drawn_edgesCover_reverse _ _).trans HB,
        fun q hq => labelB q (List.mem_reverse.mp hq)⟩
      rw [e0,e1]
      exact PB.reverse
    · refine ⟨B,?_,HB,labelB⟩
      rwa [e0,e1]
  obtain ⟨C,PC,HC,labelC⟩ := detour
  have distinct : a e 0 ≠ a e 1 :=
    h.ne_of_isLink (h.edge_param P.isLink.edge_mem).2.2
  have nonC : C ≠ [] := fun hC => distinct ((hC ▸ PC.isWalk).eq_of_nil.symm)
  have hmeet (x : E) (hT : x ∈ G'.walkVertices (p 1) T)
      (hC : x ∈ G'.walkVertices (a e 1) C) : x = a e 1 := by
    obtain ⟨j,j1,jN,jx⟩ := (VT x).1 hT
    have ht : (j:ℝ)/n ∈ I :=
      ⟨by positivity,(div_le_one hnR).mpr (by exact_mod_cast (show j ≤ n by omega))⟩
    have hx : x ∈ Graph.edgeArc a e := ⟨_,ht,jx⟩
    have hxD := HC ▸ drawn_walk_vertices_mem_cover (indexedSliceGraph_isDrawing h) PC.isWalk nonC hC
    have hh := h.detour_meets_edge P hxD hx
    have eh : x = a e 0 ∨ x = a e 1 := by
      rcases hEnds with ⟨e0,e1⟩|⟨e0,e1⟩
      · rwa [e0,e1]
      · rwa [e0,e1,or_comm]
    rcases eh with eq|eq
    · have ez : (j:ℝ)/n = 0 := (h.edge_param P.isLink.edge_mem).2.1 ht zero_mem_I (jx.trans eq)
      have j0 : (0:ℝ) < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
      exact ((div_pos j0 hnR).ne' ez).elim
    · exact eq
  have e0not : E0 ∉ T ++ C := by
    intro he
    rcases List.mem_append.mp he with hT|hC
    · have h0 := (indexedSliceChain_mem_iff old (by omega) E0).mp hT
      exact (by decide : ¬ (1:ℕ) ≤ 0) h0.2.1
    · exact P.notMem (labelC E0 hC)
  refine ⟨E0,a e 0,p 1,(T++C).reverse,rfl,
      ⟨e0Link,(path_append_single_junction PT' PC hmeet).reverse,?_⟩,?_⟩
  · exact fun he => e0not (List.mem_reverse.mp he)
  · rw [Graph.edgesCover_cons,drawn_edgesCover_reverse,drawn_edgesCover_append,HC]
    obtain ⟨_,hWhole⟩ := indexedSliceChain_full h old hn
    have hh : Graph.edgeArc (indexedSliceArc n a) E0 ∪
        Graph.edgesCover (indexedSliceArc n a) T = Graph.edgeArc a e := by
      exact (Graph.edgesCover_cons (drawing:=indexedSliceArc n a) (e:=E0) (W:=T)).symm.trans hWhole
    rw [← union_assoc,hh,Graph.edgesCover_cons]

end Q23.Repair
#print axioms Q23.Repair.lifted_cycle_indexed_subdivision
