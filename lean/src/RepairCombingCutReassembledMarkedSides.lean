import RepairCombingCutReassembleRadialGraph

open Set Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- Equality of actual old carriers identifies the same set of indexed slices.
There cannot be a substitute covering a slice midpoint with another label. -/
theorem indexedSlices_mem_iff_of_cover_eq {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    (ho : Graph.IsDrawing G a) {n : ℕ} (hn : 0 < n)
    (W : List (IndexedSliceEdge G n)) (L : List β) (hL : ∀ e ∈ L, e ∈ E(G))
    (hCover : Graph.edgesCover (indexedSliceArc n a) W = Graph.edgesCover a L)
    (q : IndexedSliceEdge G n) : q ∈ W ↔ q.1.val ∈ L := by
  have mid : (1/2:ℝ) ∈ I := by constructor <;> norm_num
  let p := indexedSliceArc n a q (1/2)
  have hp : p ∈ Graph.edgeArc (indexedSliceArc n a) q := ⟨_,mid,rfl⟩
  constructor
  · intro hq
    have hpL := hCover ▸ Graph.mem_edgesCover hq hp
    obtain ⟨e,he,hpe⟩ := Graph.mem_edgesCover_iff.mp hpL
    let e' : ↑E(G) := ⟨e,hL e he⟩
    have he' : p ∈ ⋃ j : Fin n, Graph.edgeArc (indexedSliceArc n a) (e',j) :=
      (indexedSliceArc_iUnion hn e').symm ▸ hpe
    obtain ⟨j,hj⟩ := mem_iUnion.mp he'
    have same := indexedSliceInterior_unique ho mid (by norm_num) (by norm_num) hj
    exact (congrArg (fun w : IndexedSliceEdge G n => w.1.val) same).symm ▸ he
  · intro he
    have hqL := Graph.mem_edgesCover he (indexedSliceArc_subset q hp)
    obtain ⟨r,hr,hm⟩ := Graph.mem_edgesCover_iff.mp (hCover.symm ▸ hqL)
    have same := indexedSliceInterior_unique ho mid (by norm_num) (by norm_num) hm
    exact same.symm ▸ hr

theorem reassembledMarkedArc_cover_eq {β : Type*} {G : Graph E β} {n : ℕ}
    (hn : 0 < n) {old : β → ℝ → E} (ho : Graph.IsDrawing G old)
    {new : IndexedSliceEdge G n → ℝ → E}
    (hd : Graph.IsDrawing (indexedSliceGraph G n old) new) (L : List β)
    (W : List (IndexedSliceEdge G n)) (hL : ∀ e ∈ L, e ∈ E(G))
    (hCover : Graph.edgesCover (indexedSliceArc n old) W = Graph.edgesCover old L) :
    Graph.edgesCover (reassembledMarkedArc hn ho hd) L = Graph.edgesCover new W := by
  ext p
  constructor
  · intro hp
    obtain ⟨e,he,hpe⟩ := Graph.mem_edgesCover_iff.mp hp
    let e' : ↑E(G) := ⟨e,hL e he⟩
    have hp' : p ∈ Graph.edgesCover new (fullIndexedChain n e') :=
      (reassembledMarkedArc_spec hn ho hd e').2.2.1 ▸ hpe
    obtain ⟨q,hq,hpq⟩ := Graph.mem_edgesCover_iff.mp hp'
    have label : q.1 = e' := ((indexedSliceChain_mem_iff e' (by omega) q).mp hq).1
    have hq' := (indexedSlices_mem_iff_of_cover_eq ho hn W L hL hCover q).2
      ((congrArg Subtype.val label).symm ▸ he)
    exact Graph.mem_edgesCover hq' hpq
  · intro hp
    obtain ⟨q,hq,hpq⟩ := Graph.mem_edgesCover_iff.mp hp
    have he := (indexedSlices_mem_iff_of_cover_eq ho hn W L hL hCover q).1 hq
    have hChain : q ∈ fullIndexedChain n q.1 :=
      (indexedSliceChain_mem_iff q.1 (by omega) q).2 ⟨rfl,by omega,by simpa using q.2.isLt⟩
    exact Graph.mem_edgesCover he
      ((reassembledMarkedArc_spec hn ho hd q.1).2.2.1.symm ▸ Graph.mem_edgesCover hChain hpq)

/-- Controlled marked polygonal redrawing on exactly the original vertex
and edge sets. No quantitative graph budget is spent on subdivisions. -/
theorem exists_original_graph_polygonal_marked_redraw {β : Type*}
    {G : Graph E β} [G.Finite] {a : β → ℝ → E} (ho : Graph.IsDrawing G a)
    (marks : Set E) (finite : marks.Finite) (off : Disjoint (Graph.pointSet G a) marks) :
    ∃ new : β → ℝ → E, Graph.IsDrawing G new ∧
      (∀ e ∈ E(G), IsPolygonal (Graph.edgeArc new e)) ∧
      ∀ ⦃e u v L⦄, G.IsCycleThrough e u v L → ∀ D : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover a (e :: L) →
        ∃ B : JordanDisk, B.boundary = eucl '' Graph.edgesCover new (e :: L) ∧
          ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ B.openDisk := by
  obtain ⟨n,hn,new,_,_,hd,poly,side⟩ := exists_indexed_redraw_preserving_original_cycles ho marks finite off
  refine ⟨reassembledMarkedArc hn ho hd,reassembledMarkedArc_isDrawing hn ho hd,
    reassembledMarkedArc_polygonal hn ho hd poly,?_⟩
  intro e u v L P D bd
  obtain ⟨q,x,y,W,B,eq,P',carrier,hB,hside⟩ := side P D bd
  have hL (f : β) (hf : f ∈ e::L) : f ∈ E(G) := by
    rcases List.mem_cons.mp hf with rfl|hf
    · exact P.isLink.edge_mem
    · exact P.isPath.edge_mem hf
  have hEq := reassembledMarkedArc_cover_eq hn ho hd (e::L) (q::W) hL carrier
  exact ⟨B,by rw [hEq]; exact hB,hside⟩

end Q23.Repair
#print axioms Q23.Repair.exists_original_graph_polygonal_marked_redraw
