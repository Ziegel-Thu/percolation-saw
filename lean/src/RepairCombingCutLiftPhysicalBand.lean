import RepairCombingCutWholePhysicalBand

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

namespace ScopedEdgeModel
variable {G : FiniteMultigraph} {U : Set G.Vertex} {L : Set G.Edge} (M : ScopedEdgeModel G U L)

def vertices : M.K.Vertex ↪ G.Vertex := M.vl.toEmbedding.trans (Function.Embedding.subtype _)

/-- Recover bags on the original graph labels, covering exactly the
tracked physical edge scope and introducing no vertex outside its band. -/
def liftBags {K : Type} [PartialOrder K] {cap : ℕ}
    (X : PlacedBandBags M.K univ cap K) : PlacedBandBags G L cap K where
  root := X.root
  offset := X.offset
  depth := X.depth
  depth_strict := X.depth_strict
  depth_lt := X.depth_lt
  ancestors := X.ancestors
  bag j := (X.bag j).map M.vertices
  size := fun j => (Finset.card_map _).le.trans (X.size j)
  trace := by
    intro v hv
    obtain ⟨j,hj⟩ := hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hj
    have eq : {j | M.vertices x ∈ (X.bag j).map M.vertices} = {j | x ∈ X.bag j} := by
      ext j
      exact Finset.mem_map' M.vertices
    rw [eq]
    exact X.trace x ⟨j,hx⟩
  edge_support := by
    intro e he
    let z := M.el.symm ⟨e,he⟩
    obtain ⟨j,hs,ht⟩ := X.edge_support z (mem_univ _)
    have eq : M.el z = ⟨e,he⟩ := M.el.apply_symm_apply _
    refine ⟨j,Finset.mem_map.mpr ⟨_,hs,?_⟩,Finset.mem_map.mpr ⟨_,ht,?_⟩⟩
    · exact (M.source z).trans (congrArg (fun t => G.src t.val) eq)
    · exact (M.target z).trans (congrArg (fun t => G.dst t.val) eq)

theorem liftBags_vertices {K : Type} [PartialOrder K] {cap : ℕ}
    (X : PlacedBandBags M.K univ cap K) (j : K) {x : G.Vertex}
    (hx : x ∈ (M.liftBags X).bag j) : x ∈ U := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
  exact (M.vl v).property

theorem liftBags_has_vertex {K : Type} [PartialOrder K] {cap : ℕ}
    (X : PlacedBandBags M.K univ cap K) (j : K) {x : G.Vertex} (hx : x ∈ U)
    (h : M.vl.symm ⟨x,hx⟩ ∈ X.bag j) : x ∈ (M.liftBags X).bag j := by
  exact Finset.mem_map.mpr ⟨_,h,congrArg Subtype.val (M.vl.apply_symm_apply ⟨x,hx⟩)⟩

end ScopedEdgeModel

theorem closed_walk_mem_tail {V : Type*} {H : SimpleGraph V} {u x : V}
    (p : H.Walk u u) (hp : ¬ p.Nil) (hx : x ∈ p.support) : x ∈ p.support.tail := by
  rw [← List.cons_head_tail (p.support_ne_nil)] at hx
  rcases List.mem_cons.mp hx with eq|h
  · have ho : p.support.head p.support_ne_nil = u := by simp
    exact (eq.trans ho).symm ▸ Walk.end_mem_tail_support hp
  · exact h

/-- Old vertices on either seam, in the target finite graph's actual
labels. Counting within the two true list supports bounds the glue. -/
noncomputable def ScopedEdgeModel.physicalSeam
    {G : FiniteMultigraph} {U : Set G.Vertex} {L : Set G.Edge} (M : ScopedEdgeModel G U L)
    {F : Type*} {inc : F → Set G.Vertex} {s t : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph inc).Walk s s) (q : (hybridRadialGraph inc).Walk t t) :
    Finset M.K.Vertex := by
  classical
  letI : Fintype M.K.Vertex := inferInstanceAs (Fintype (Fin M.K.vertexCount))
  exact Finset.univ.filter (fun v => (.inr (M.vl v).val : (F ⊕ G.Edge) ⊕ G.Vertex) ∈ p.support ∨
    (.inr (M.vl v).val : (F ⊕ G.Edge) ⊕ G.Vertex) ∈ q.support)

theorem ScopedEdgeModel.physicalSeam_mem
    {G : FiniteMultigraph} {U : Set G.Vertex} {L : Set G.Edge} (M : ScopedEdgeModel G U L)
    {F : Type*} {inc : F → Set G.Vertex} {s t : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph inc).Walk s s) (q : (hybridRadialGraph inc).Walk t t) (v : M.K.Vertex) :
    v ∈ M.physicalSeam p q ↔ (.inr (M.vl v).val : (F ⊕ G.Edge) ⊕ G.Vertex) ∈ p.support ∨
      (.inr (M.vl v).val : (F ⊕ G.Edge) ⊕ G.Vertex) ∈ q.support := by
  classical
  simp [ScopedEdgeModel.physicalSeam]

theorem ScopedEdgeModel.physicalSeam_capacity
    {G : FiniteMultigraph} {U : Set G.Vertex} {L : Set G.Edge} (M : ScopedEdgeModel G U L)
    {F : Type*} {inc : F → Set G.Vertex} {s t : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph inc).Walk s s) (q : (hybridRadialGraph inc).Walk t t)
    (pc : p.IsCycle) (qc : q.IsCycle) :
    (M.physicalSeam p q).card ≤ p.length + q.length := by
  classical
  let f (x : M.K.Vertex) : (F ⊕ G.Edge) ⊕ G.Vertex := .inr (M.vl x).val
  have inj : Function.Injective f := fun _ _ h => M.vl.injective (Subtype.ext (Sum.inr.inj h))
  have near := Finset.card_le_card_of_injOn f
    (s := M.physicalSeam p q) (t := p.support.tail.toFinset ∪ q.support.tail.toFinset)
    (by
      intro v hv
      rcases (M.physicalSeam_mem p q v).mp hv with h|h
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (closed_walk_mem_tail p pc.not_nil h))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (closed_walk_mem_tail q qc.not_nil h)))
    inj.injOn
  have hp : p.support.tail.toFinset.card ≤ p.length := by
    calc
      _ ≤ p.support.tail.length := List.toFinset_card_le _
      _ = p.length := by simp [Walk.length_support]
  have hq : q.support.tail.toFinset.card ≤ q.length := by
    calc
      _ ≤ q.support.tail.length := List.toFinset_card_le _
      _ = q.length := by simp [Walk.length_support]
  exact near.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hp hq))

/-- Count only the originally coloured seam support. The packing
bounds charged darts, not the full alternating cycle length. -/
theorem ScopedEdgeModel.physicalSeam_capacity_charged
    {G : FiniteMultigraph} {U : Set G.Vertex} {L : Set G.Edge} (M : ScopedEdgeModel G U L)
    {F : Type*} {inc : F → Set G.Vertex} {s t : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph inc).Walk s s) (q : (hybridRadialGraph inc).Walk t t)
    (pc : p.IsCycle) (qc : q.IsCycle) :
    (M.physicalSeam p q).card ≤
      p.darts.countP (fun d => hybridOriginalColor inc d.fst) +
      q.darts.countP (fun d => hybridOriginalColor inc d.fst) := by
  classical
  let f (x : M.K.Vertex) : (F ⊕ G.Edge) ⊕ G.Vertex := .inr (M.vl x).val
  let vertices {v : (F ⊕ G.Edge) ⊕ G.Vertex} (w : (hybridRadialGraph inc).Walk v v) :=
    ((w.darts.filter (fun d => hybridOriginalColor inc d.fst)).map (fun d => d.fst)).toFinset
  have put {v : (F ⊕ G.Edge) ⊕ G.Vertex} (w : (hybridRadialGraph inc).Walk v v)
      (hc : w.IsCycle) (x : M.K.Vertex) (hx : f x ∈ w.support) : f x ∈ vertices w := by
    have h := w.tail_support_perm_dropLast_support.mem_iff.mp (closed_walk_mem_tail w hc.not_nil hx)
    rw [← Walk.map_fst_darts] at h
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨e,List.mem_filter.mpr ⟨he,?_⟩,eq⟩
    rw [eq]
    rfl
  have lim {v : (F ⊕ G.Edge) ⊕ G.Vertex} (w : (hybridRadialGraph inc).Walk v v) :
      (vertices w).card ≤ w.darts.countP (fun d => hybridOriginalColor inc d.fst) := by
    exact (List.toFinset_card_le _).trans_eq (by rw [List.length_map,List.countP_eq_length_filter])
  have inj : Function.Injective f := fun _ _ h => M.vl.injective (Subtype.ext (Sum.inr.inj h))
  have near := Finset.card_le_card_of_injOn f (s := M.physicalSeam p q)
    (t := vertices p ∪ vertices q) (by
      intro v hv
      rcases (M.physicalSeam_mem p q v).mp hv with h|h
      · exact Finset.mem_union_left _ (put p pc v h)
      · exact Finset.mem_union_right _ (put q qc v h)) inj.injOn
  exact near.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (lim p) (lim q)))

end Q23.Repair
#print axioms Q23.Repair.ScopedEdgeModel.liftBags
#print axioms Q23.Repair.ScopedEdgeModel.physicalSeam_capacity

#print axioms Q23.Repair.ScopedEdgeModel.physicalSeam_capacity_charged
