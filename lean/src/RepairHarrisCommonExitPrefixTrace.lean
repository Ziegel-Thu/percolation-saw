import RepairHarrisCommonExitWalkOps

open Set
open scoped unitInterval
namespace Q23.RepairPercolation.Harris
namespace FirstOuterCut

variable {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4}
    {w : ActualExitData n d ω s} {R : ℝ}

/-- The actual full open edges supporting the route from the tip to
the clipped outside hit. The last vertex can lie outside the disk. -/
def supportingWalk (cut : FirstOuterCut w R) : OpenTraceWalk d ω where
  length := cut.index + 1
  vertices j := w.ray j.val
  isOpen j := (w.tail j.val).1

@[simp] theorem supportingWalk_start (cut : FirstOuterCut w R) :
    cut.supportingWalk.start = w.tip := w.atTip

theorem tip_mem_prefixCarrier (cut : FirstOuterCut w R) :
    exitPoint d w.tip ∈ cut.prefixCarrier :=
  Or.inl (Or.inl (right_mem_segment ℝ _ _))

theorem tip_mem_supportingWalk (cut : FirstOuterCut w R) :
    exitPoint d w.tip ∈ cut.supportingWalk.carrier := by
  rw [← w.atTip]
  exact mem_iUnion.mpr ⟨(0 : Fin (cut.index+1)),left_mem_segment ℝ _ _⟩

theorem tip_mem_outerStrictDisc (cut : FirstOuterCut w R) :
    exitPoint d w.tip ∈ outerStrictDisc R :=
  cut.clippedInitial (right_mem_segment ℝ _ _)

/-- The exact ray portion from the named tip to its named cut,
strictly inside until its endpoint, supported by full actual open edges. -/
theorem prefix_path (cut : FirstOuterCut w R) (hg : ∃ m : ℕ, R = exitRadius m) :
    ∃ p : Path (exitPoint d w.tip) cut.hit,
      range p ⊆ cut.prefixCarrier ∧ range p ⊆ cut.supportingWalk.carrier ∧
      ∀ t : I, (t : ℝ) < 1 → p t ∈ outerStrictDisc R := by
  let A := exitPoint d (w.ray cut.index)
  have no : A ≠ cut.hit := by
    obtain ⟨m,rfl⟩ := hg
    intro e
    apply physical_vertices_off_commonBoundary m d (w.ray cut.index)
    change A.1^2+A.2^2 = (exitRadius m)^2
    rw [e]
    exact cut.onCircle
  have hA : A ∈ outerStrictDisc R :=
    cut.clippedLast ⟨left_mem_segment ℝ _ _,no⟩
  obtain ⟨base,hbase⟩ := OpenTraceWalk.geometric
    (fun j : Fin (cut.index+1) => exitPoint d (w.ray j.val))
  let f : Path (exitPoint d w.tip) A := base.cast
    (congrArg (exitPoint d) w.atTip.symm) rfl
  have fparts : range f ⊆ {exitPoint d w.tip} ∪
      ⋃ i : Fin cut.index, segment ℝ (exitPoint d (w.ray i.val)) (exitPoint d (w.ray (i.val+1))) := by
    intro x hx
    have yy := hbase (show x ∈ range base from hx)
    simpa only [Fin.val_zero,Fin.val_castSucc,Fin.val_succ,w.atTip] using yy
  have fprefix : range f ⊆ cut.prefixCarrier := by
    intro x hx
    obtain hx | hx := fparts hx
    · rw [mem_singleton_iff.mp hx]
      exact cut.tip_mem_prefixCarrier
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨i.isLt,hi⟩⟩))
  have fsupport : range f ⊆ cut.supportingWalk.carrier := by
    intro x hx
    obtain hx | hx := fparts hx
    · rw [mem_singleton_iff.mp hx]
      exact cut.tip_mem_supportingWalk
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.castSucc,hi⟩
  have finside : range f ⊆ outerStrictDisc R := by
    intro x hx
    obtain hx | hx := fparts hx
    · rw [mem_singleton_iff.mp hx]
      exact cut.tip_mem_outerStrictDisc
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact cut.earlier i i.isLt hi
  let g := Path.segment A cut.hit
  have gprefix : range g ⊆ cut.prefixCarrier := by
    rw [Path.range_segment]
    exact subset_union_right
  have gsupport : range g ⊆ cut.supportingWalk.carrier := by
    rw [Path.range_segment]
    have hh := (convex_segment (𝕜 := ℝ) A (exitPoint d (w.ray (cut.index+1)))).segment_subset
      (left_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _ cut.onActualEdge)
    intro x hx
    exact mem_iUnion.mpr ⟨Fin.last cut.index,hh hx⟩
  have ginside (t : I) (ht : (t : ℝ) < 1) : g t ∈ outerStrictDisc R := by
    apply cut.clippedLast
    refine ⟨?_,?_⟩
    · rw [← Path.range_segment]
      exact mem_range_self t
    · intro h
      have hval : g t = g 1 := (mem_singleton_iff.mp h).trans g.target.symm
      have e := Path.segment_injective_of_ne no hval
      exact (ne_of_lt ht) (congrArg Subtype.val e)
  refine ⟨f.trans g,?_,?_,?_⟩
  · rw [Path.trans_range]
    exact union_subset fprefix gprefix
  · rw [Path.trans_range]
    exact union_subset fsupport gsupport
  · intro t ht
    rw [Path.trans_apply]
    split_ifs
    · exact finside (mem_range_self _)
    · exact ginside _ (by dsimp; linarith)

end FirstOuterCut
end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.FirstOuterCut.prefix_path
