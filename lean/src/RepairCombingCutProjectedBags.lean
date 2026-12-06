import RepairCombingCutProjectedMultiplicity

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s} {hw : 4 ≤ a}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  {H : FiniteMultigraph} {k : ℕ} {J : Type*} [PartialOrder J]

/-- Exact projected capacity data; unlike the old quotient interface, this
allows any original off-source vertex to persist as its own fibre. -/
structure AnnularProjectedBags (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S)
    (D : AnnularSectionBags H k J) where
  vertex : G.Vertex → H.Vertex
  fiber : ∀ x, (∃ i : Fin B.count, vertex ⁻¹' {x} = (B.branch i).vertexSet) ∨
    (Disjoint (vertex ⁻¹' {x}) S.vertexSet ∧ (vertex ⁻¹' {x}).Subsingleton)
  edge : ∀ e ∈ S.edgeSet ∪ annularWorkZeroEdges R, e ∈ A.drawing.localEdges →
    ∃ n, vertex (G.src e) ∈ D.bags n ∧ vertex (G.dst e) ∈ D.bags n

namespace AnnularProjectedBags
variable {D : AnnularSectionBags H k J} (X : AnnularProjectedBags B D)

theorem path_trace (P : GraphPath G) (hP : P.edgeSet ⊆ S.edgeSet ∪ annularWorkZeroEdges R)
    (hl : P.edgeSet ⊆ A.drawing.localEdges) :
    RootedBagSubtree (D.trace (X.vertex '' P.vertexSet)) := by
  have hh : X.vertex '' P.vertexSet = range (fun i => X.vertex (P.vertex i)) := by
    ext v; constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩; exact ⟨i,h⟩
    · rintro ⟨i,h⟩; exact ⟨_,⟨i,rfl⟩,h⟩
  rw [hh]
  apply D.trace_of_cooccurring_seq
  intro j
  obtain ⟨n,hn,hn'⟩ := X.edge (P.edge j) (hP ⟨j,rfl⟩) (hl ⟨j,rfl⟩)
  rcases P.incidence j with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact ⟨n,hs ▸ hn,ht ▸ hn'⟩
  · exact ⟨n,ht ▸ hn',hs ▸ hn⟩

theorem row_trace (j : Fin a) (hj : 0 < j.val ∧ j.val+1 < a) :
    RootedBagSubtree (D.trace (X.vertex '' (R.circle j).cycle.vertexSet)) := by
  let C := R.circle j
  let i : Fin C.cycle.length := ⟨0,by have := C.cycle.length_ge_two; omega⟩
  obtain ⟨P,hV,hE⟩ := AnnularContactFiber.single_row_path C.cycle (C.cycle.edge i) ⟨i,rfl⟩
  rw [← hV]
  have hs : P.edgeSet ⊆ C.cycle.edgeSet := by rw [hE]; exact sdiff_subset
  exact X.path_trace P
    (fun e he => Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hs he⟩⟩))
    (hs.trans C.edges_local)

theorem active_row_bramble_bound (X : AnnularProjectedBags B D)
    (O : PendantGraphInput.SpliceOrder B) {m : ℕ}
    (F : Fin m → AnnularActivePiece R hw S) (hF : Function.Injective F)
    (row : Fin m → Fin a) (hrow : Function.Injective row)
    (hrowW : ∀ i, 0 < (row i).val ∧ (row i).val+1 < a)
    (hrowO : ∀ i, row i ≠ R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
    (hrowI : ∀ i, row i ≠ R.toWeakRailedAnnulus.trimInnerIndex 1 hw)
    (htouch : ∀ i j : Fin m, i.val ≤ j.val →
      (((F j).val.path S).vertexSet ∩ (R.circle (row i)).cycle.vertexSet).Nonempty) :
    m ≤ 2*k := by
  let w := X.vertex
  let U (i : Fin m) := w '' ((F i).val.path S).vertexSet
  let V (i : Fin m) := w '' (R.circle (row i)).cycle.vertexSet
  let C (i : Fin m) := U i ∪ V i
  have hTraceU (i : Fin m) : RootedBagSubtree (D.trace (U i)) :=
    X.path_trace _ (fun e h => Or.inl ((F i).val.path_edgeSet_subset S h))
      ((F i).geometry R hw S).1
  have hTraceV (i : Fin m) : RootedBagSubtree (D.trace (V i)) :=
    X.row_trace _ (hrowW i)
  have htouch' (i j : Fin m) (hij : i.val ≤ j.val) : (U j ∩ V i).Nonempty := by
    obtain ⟨v,hp,hc⟩ := htouch i j hij
    exact ⟨w v,⟨v,hp,rfl⟩,⟨v,hc,rfl⟩⟩
  have hTrace (i : Fin m) : RootedBagSubtree (D.trace (C i)) := by
    rw [show C i = _ from rfl,D.trace_union]
    exact (hTraceU i).union_of_inter D.ancestors (hTraceV i)
      (D.trace_nonempty_inter (htouch' i i le_rfl))
  have hpair (i j : Fin m) : (C i ∩ C j).Nonempty := by
    rcases le_total i.val j.val with h|h
    · obtain ⟨v,hv,hw⟩ := htouch' i j h
      exact ⟨v,Or.inr hw,Or.inl hv⟩
    · obtain ⟨v,hv,hw⟩ := htouch' j i h
      exact ⟨v,Or.inl hv,Or.inr hw⟩
  have hmult (x : H.Vertex)
      (i j l : Fin m) (hi : x ∈ C i) (hj : x ∈ C j) (hl : x ∈ C l) :
      i = j ∨ i = l ∨ j = l := by
    rcases X.fiber x with ⟨b,hb⟩ | ⟨hd,hs⟩
    · have hmem {Y : Set G.Vertex} (hx : x ∈ w '' Y) :
          (Y ∩ (B.branch b).vertexSet).Nonempty := by
        obtain ⟨v,hv,he⟩ := hx
        exact ⟨v,hv,hb ▸ (show v ∈ w ⁻¹' {x} from he)⟩
      have hRR (u v z : Fin m) (hu : x ∈ U u) (hv : x ∈ U v) (hz : x ∈ V z) : u = v :=
        hF (annular_strict_fiber_active_unique b (row z) (hrowO z) (hrowI z) (hmem hz)
          (F u) (F v) (hmem hu) (hmem hv))
      have hCC (u v : Fin m) (hu : x ∈ V u) (hv : x ∈ V v) : u = v :=
        hrow (annular_fiber_row_unique b (row u) (row v) (hmem hu) (hmem hv))
      rcases hi with hi|hi <;> rcases hj with hj|hj <;> rcases hl with hl|hl
      · exact (annular_active_normalized_fiber_multiplicity_without_spanning O b (F i) (F j) (F l)
          (hmem hi) (hmem hj) (hmem hl)).imp (fun h => hF h) (fun h => h.imp (fun h => hF h) (fun h => hF h))
      · exact Or.inl (hRR i j l hi hj hl)
      · exact Or.inr (Or.inl (hRR i l j hi hl hj))
      · exact Or.inr (Or.inr (hCC j l hj hl))
      · exact Or.inr (Or.inr (hRR j l i hj hl hi))
      · exact Or.inr (Or.inl (hCC i l hi hl))
      · exact Or.inl (hCC i j hi hj)
      · exact Or.inl (hCC i j hi hj)
    · have hNot (u : Fin m) (h : x ∈ U u) : False := by
        obtain ⟨v,hv,hx⟩ := h
        exact disjoint_left.mp hd (show v ∈ w ⁻¹' {x} from hx)
          ((F u).val.path_vertexSet_subset S hv)
      have hUni (u v : Fin m) (hu : x ∈ V u) (hv : x ∈ V v) : u = v := by
        obtain ⟨p,hp,hx⟩ := hu
        obtain ⟨q,hq,hy⟩ := hv
        have he : p = q := hs (show p ∈ w ⁻¹' {x} from hx) (show q ∈ w ⁻¹' {x} from hy)
        subst q
        by_contra hn
        exact disjoint_left.mp (R.circle_vertices_disjoint _ _ (hrow.ne hn)) hp hq
      rcases hi with hi|hi
      · exact (hNot i hi).elim
      rcases hj with hj|hj
      · exact (hNot j hj).elim
      exact Or.inl (hUni i j hi hj)
  exact annular_bramble_member_count_le_double_bag D C hTrace hpair hmult
end AnnularProjectedBags
end Q23.Repair
#print axioms Q23.Repair.AnnularProjectedBags.active_row_bramble_bound
