import RepairCombingCutOriginalCycleMarkedRedraw

open Set Schoenflies unitInterval
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

abbrev fullIndexedChain {β : Type*} {G : Graph E β} (n : ℕ) (e : ↑E(G)) :=
  indexedSliceChain e n 0 n (by omega)

theorem fullIndexedChain_nonempty {β : Type*} {G : Graph E β} {n : ℕ} (hn : 0 < n)
    (e : ↑E(G)) : fullIndexedChain n e ≠ [] := by
  intro h
  have e0 := (indexedSliceChain_mem_iff e (i:=0) (k:=n) (by omega) (e,⟨0,hn⟩)).mpr ⟨rfl,by omega,by simpa using hn⟩
  change (e,⟨0,hn⟩) ∈ fullIndexedChain n e at e0
  rw [h] at e0
  simpa using e0

theorem fullIndexedChain_redraw_arc {β : Type*} {G : Graph E β} {n : ℕ}
    (hn : 0 < n) {old : β → ℝ → E} (ho : Graph.IsDrawing G old)
    {new : IndexedSliceEdge G n → ℝ → E}
    (hd : Graph.IsDrawing (indexedSliceGraph G n old) new) (e : ↑E(G)) :
    IsArcBetween (Graph.edgesCover new (fullIndexedChain n e)) (old e.val 0) (old e.val 1) :=
  hd.path_isArcBetween (indexedSliceChain_full ho e hn).1 (fullIndexedChain_nonempty hn e)

/-- Suppress all artificial subdivision vertices after redrawing. The
reassembled edge label is the old one, not a new radial graph vertex. -/
noncomputable def reassembledMarkedArc {β : Type*} {G : Graph E β} {n : ℕ}
    (hn : 0 < n) {old : β → ℝ → E} (ho : Graph.IsDrawing G old)
    {new : IndexedSliceEdge G n → ℝ → E}
    (hd : Graph.IsDrawing (indexedSliceGraph G n old) new) (e : β) : ℝ → E := by
  classical
  exact if h : e ∈ E(G) then (fullIndexedChain_redraw_arc hn ho hd ⟨e,h⟩).choose else old e

theorem reassembledMarkedArc_spec {β : Type*} {G : Graph E β} {n : ℕ}
    (hn : 0 < n) {old : β → ℝ → E} (ho : Graph.IsDrawing G old)
    {new : IndexedSliceEdge G n → ℝ → E}
    (hd : Graph.IsDrawing (indexedSliceGraph G n old) new) (e : ↑E(G)) :
    let a := reassembledMarkedArc hn ho hd e.val
    ContinuousOn a I ∧ InjOn a I ∧ Graph.edgeArc (reassembledMarkedArc hn ho hd) e.val =
      Graph.edgesCover new (fullIndexedChain n e) ∧ a 0 = old e.val 0 ∧ a 1 = old e.val 1 := by
  change _ ∧ _ ∧ (reassembledMarkedArc hn ho hd e.val '' I) = _ ∧ _ ∧ _
  simp only [reassembledMarkedArc,dif_pos e.property]
  exact (fullIndexedChain_redraw_arc hn ho hd e).choose_spec

private theorem slice_near_original_support {β : Type*} {G : Graph E β} {n : ℕ}
    {a : β → ℝ → E} (q : IndexedSliceEdge G n) {p : E}
    (inc : (indexedSliceGraph G n a).Inc q p) : p ∈ Graph.edgeArc a q.1.val := by
  obtain ⟨x,he⟩ := inc
  rcases he with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact indexedSliceArc_subset q ⟨0,zero_mem_I,rfl⟩
  · exact indexedSliceArc_subset q ⟨1,one_mem_I,rfl⟩

private theorem old_vertex_mem_reassembled {β : Type*} {G : Graph E β} {n : ℕ}
    (hn : 0 < n) {old : β → ℝ → E} (ho : Graph.IsDrawing G old)
    {new : IndexedSliceEdge G n → ℝ → E} (hd : Graph.IsDrawing (indexedSliceGraph G n old) new)
    {e : β} {u v p : E} (he : G.IsLink e u v) (hp : p ∈ V(G))
    (hnew : p ∈ Graph.edgeArc (reassembledMarkedArc hn ho hd) e) :
    p = u ∨ p = v := by
  rw [(reassembledMarkedArc_spec hn ho hd ⟨e,he.edge_mem⟩).2.2.1] at hnew
  obtain ⟨q,hq,hp'⟩ := Graph.mem_edgesCover_iff.mp hnew
  have label : q.1.val = e :=
    congrArg Subtype.val ((indexedSliceChain_mem_iff ⟨e,he.edge_mem⟩ (by omega) q).mp hq).1
  have ql := (hd.edge_param (by rw [indexedSliceGraph_edgeSet]; exact mem_univ q)).2.2
  have hV' : p ∈ V(indexedSliceGraph G n old) := Or.inl hp
  have hqinc : (indexedSliceGraph G n old).Inc q p := by
    rcases hd.vertex_mem_edgeArc ql hV' hp' with rfl|rfl
    · exact ql.inc_left
    · exact ql.inc_right
  have ho' := slice_near_original_support q hqinc
  rw [label] at ho'
  exact ho.vertex_mem_edgeArc he hp ho'

/-- A genuine polygonal drawing on the original abstract graph, so all
graph distances and width budgets use original vertices exactly. -/
theorem reassembledMarkedArc_isDrawing {β : Type*} {G : Graph E β} {n : ℕ}
    (hn : 0 < n) {old : β → ℝ → E} (ho : Graph.IsDrawing G old)
    {new : IndexedSliceEdge G n → ℝ → E} (hd : Graph.IsDrawing (indexedSliceGraph G n old) new) :
    Graph.IsDrawing G (reassembledMarkedArc hn ho hd) := by
  constructor
  · intro e he
    obtain ⟨h1,h2,_,h4,h5⟩ := reassembledMarkedArc_spec hn ho hd ⟨e,he⟩
    exact ⟨h1,h2,by rw [h4,h5]; exact (ho.edge_param he).2.2⟩
  · intro e u v p he hV hp
    exact old_vertex_mem_reassembled hn ho hd he hV hp
  · intro e f he hf ef p hp hq
    rw [(reassembledMarkedArc_spec hn ho hd ⟨e,he⟩).2.2.1] at hp
    rw [(reassembledMarkedArc_spec hn ho hd ⟨f,hf⟩).2.2.1] at hq
    obtain ⟨qe,hqe,hpe⟩ := Graph.mem_edgesCover_iff.mp hp
    obtain ⟨qf,hqf,hpf⟩ := Graph.mem_edgesCover_iff.mp hq
    have le : qe.1.val = e :=
      congrArg Subtype.val ((indexedSliceChain_mem_iff ⟨e,he⟩ (by omega) qe).mp hqe).1
    have lf : qf.1.val = f :=
      congrArg Subtype.val ((indexedSliceChain_mem_iff ⟨f,hf⟩ (by omega) qf).mp hqf).1
    have hne : qe ≠ qf := fun h => ef (le.symm.trans ((congrArg (fun j : IndexedSliceEdge G n => j.1.val) h).trans lf))
    obtain ⟨_,ie,if'⟩ := hd.edge_inter
      (by rw [indexedSliceGraph_edgeSet]; exact mem_univ qe)
      (by rw [indexedSliceGraph_edgeSet]; exact mem_univ qf) hne hpe hpf
    have oe := slice_near_original_support qe ie
    have of' := slice_near_original_support qf if'
    rw [le] at oe
    rw [lf] at of'
    exact ho.edge_inter he hf ef oe of'

theorem reassembledMarkedArc_polygonal {β : Type*} {G : Graph E β} {n : ℕ}
    (hn : 0 < n) {old : β → ℝ → E} (ho : Graph.IsDrawing G old)
    {new : IndexedSliceEdge G n → ℝ → E}
    (hd : Graph.IsDrawing (indexedSliceGraph G n old) new)
    (poly : ∀ e ∈ E(indexedSliceGraph G n old), IsPolygonal (Graph.edgeArc new e)) :
    ∀ e ∈ E(G), IsPolygonal (Graph.edgeArc (reassembledMarkedArc hn ho hd) e) := by
  intro e he
  rw [(reassembledMarkedArc_spec hn ho hd ⟨e,he⟩).2.2.1]
  exact hd.isPolygonal_edgesCover poly
    (indexedSliceChain_full ho ⟨e,he⟩ hn).1.isWalk (fullIndexedChain_nonempty hn ⟨e,he⟩)

end Q23.Repair
#print axioms Q23.Repair.reassembledMarkedArc_isDrawing
