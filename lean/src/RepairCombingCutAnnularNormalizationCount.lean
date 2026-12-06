import RepairCombingCutAnnularNormalizationStrictFiber

open Set
namespace Q23.Repair
namespace AnnularContactFiber

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s} {hw : 4 ≤ a}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

theorem normalized_active_row_bramble_bound (hspan : S.vertexSet = univ)
    (O : PendantGraphInput.SpliceOrder B) {k m : ℕ} {N : Type*} [PartialOrder N]
    (D : AnnularSectionBags ((B.annularQuotient hspan).annularSection (X.localRetained hspan)) k N)
    (F : Fin m → AnnularActivePiece R hw S) (hF : Function.Injective F)
    (row : Fin m → Fin a) (hrow : Function.Injective row)
    (hrowW : ∀ i, 0 < (row i).val ∧ (row i).val+1 < a)
    (hrowO : ∀ i, row i ≠ R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
    (hrowI : ∀ i, row i ≠ R.toWeakRailedAnnulus.trimInnerIndex 1 hw)
    (htouch : ∀ i j : Fin m, i.val ≤ j.val →
      (((F j).val.path S).vertexSet ∩ (R.circle (row i)).cycle.vertexSet).Nonempty) :
    m ≤ 2*k := by
  let w : G.Vertex → ((B.annularQuotient hspan).annularSection (X.localRetained hspan)).Vertex :=
    oldVertex (B := B) hspan
  let U (i : Fin m) := w '' ((F i).val.path S).vertexSet
  let V (i : Fin m) := w '' (R.circle (row i)).cycle.vertexSet
  let C (i : Fin m) := U i ∪ V i
  have hTraceU (i : Fin m) : RootedBagSubtree (D.trace (U i)) :=
    X.old_path_bag_trace hspan D _ (fun e h => Or.inl ((F i).val.path_edgeSet_subset S h))
      ((F i).geometry R hw S).1
  have hTraceV (i : Fin m) : RootedBagSubtree (D.trace (V i)) :=
    X.original_work_row_bag_trace hspan D _ (hrowW i)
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
  have hmem {x : ((B.annularQuotient hspan).annularSection (X.localRetained hspan)).Vertex}
      {Y : Set G.Vertex} (hx : x ∈ w '' Y) : (Y ∩ (B.branch x).vertexSet).Nonempty := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨v,hv,B.annularBranchAt_mem v (hspan.symm ▸ mem_univ _)⟩
  have hmult (x : ((B.annularQuotient hspan).annularSection (X.localRetained hspan)).Vertex)
      (i j l : Fin m) (hi : x ∈ C i) (hj : x ∈ C j) (hl : x ∈ C l) :
      i = j ∨ i = l ∨ j = l := by
    have hRR (u v z : Fin m) (hu : x ∈ U u) (hv : x ∈ U v) (hz : x ∈ V z) : u = v :=
      hF (annular_strict_fiber_active_unique x (row z) (hrowO z) (hrowI z) (hmem hz)
        (F u) (F v) (hmem hu) (hmem hv))
    have hCC (u v : Fin m) (hu : x ∈ V u) (hv : x ∈ V v) : u = v :=
      hrow (annular_fiber_row_unique x (row u) (row v) (hmem hu) (hmem hv))
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rcases hl with hl|hl
    · exact (annular_active_normalized_fiber_multiplicity hspan O x (F i) (F j) (F l)
        (hmem hi) (hmem hj) (hmem hl)).imp (fun h => hF h) (fun h => h.imp (fun h => hF h) (fun h => hF h))
    · exact Or.inl (hRR i j l hi hj hl)
    · exact Or.inr (Or.inl (hRR i l j hi hl hj))
    · exact Or.inr (Or.inr (hCC j l hj hl))
    · exact Or.inr (Or.inr (hRR j l i hj hl hi))
    · exact Or.inr (Or.inl (hCC i l hi hl))
    · exact Or.inl (hCC i j hi hj)
    · exact Or.inl (hCC i j hi hj)
  exact annular_bramble_member_count_le_double_bag D C hTrace hpair hmult

end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.normalized_active_row_bramble_bound
