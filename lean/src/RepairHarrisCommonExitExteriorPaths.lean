import RepairHarrisCommonExitPrefixTrace

open Set
open scoped unitInterval
namespace Q23.RepairPercolation.Harris

variable {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4}
    {w : ActualExitData n d ω s}

theorem FirstOuterCut.prefixCarrier_subset_ray {R : ℝ} (cut : FirstOuterCut w R) :
    cut.prefixCarrier ⊆ w.carrier := by
  intro x hx
  rcases hx with (h|h)|h
  · exact Or.inl h
  · obtain ⟨k,h⟩ := mem_iUnion.mp h
    obtain ⟨_,h⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨k,h⟩)
  · apply Or.inr
    refine mem_iUnion.mpr ⟨cut.index,?_⟩
    exact (convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _)
      (openSegment_subset_segment ℝ _ _ cut.onActualEdge) h

theorem ActualExitData.carrier_in_closed_exterior (z : ActualExitData n d ω s)
    {x : ExitPlane} (hx : x ∈ z.carrier) :
    (exitRadius n)^2 ≤ x.1^2+x.2^2 := by
  rcases hx with h|h
  · by_cases he : x = z.point
    · have hq : z.point ∈ commonBoundary n := z.sector.1
      subst x
      exact (show z.point.1^2+z.point.2^2 = (exitRadius n)^2 from hq).ge
    · exact le_of_lt (lt_of_not_ge (z.clipped ⟨h,he⟩))
  · obtain ⟨k,h⟩ := mem_iUnion.mp h
    exact le_of_lt (lt_of_not_ge ((z.tail k).2 h))

/-- All initial outward segments of the actual ray lie in its carrier;
the result also covers a point in the middle of an edge. -/
theorem ActualExitData.path_to_carrier (z : ActualExitData n d ω s)
    {x : ExitPlane} (hx : x ∈ z.carrier) :
    ∃ p : Path z.point x, range p ⊆ z.carrier := by
  rcases hx with h|h
  · refine ⟨Path.segment _ _,?_⟩
    rw [Path.range_segment]
    exact (convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _) h |>.trans subset_union_left
  · obtain ⟨k,h⟩ := mem_iUnion.mp h
    obtain ⟨base,hbase⟩ := OpenTraceWalk.geometric (fun j : Fin (k+1) => exitPoint d (z.ray j.val))
    let p : Path (exitPoint d z.tip) (exitPoint d (z.ray k)) :=
      base.cast (congrArg (exitPoint d) z.atTip.symm) rfl
    have hp : range p ⊆ z.carrier := by
      intro y hy
      have hh := hbase (show y ∈ range base from hy)
      rcases hh with hh|hh
      · have hh' : y = exitPoint d z.tip := by
          simpa only [Fin.val_zero,z.atTip,mem_singleton_iff] using hh
        exact Or.inl (hh'.symm ▸ right_mem_segment ℝ _ _)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hh
        exact Or.inr (mem_iUnion.mpr ⟨i.val,hi⟩)
    refine ⟨(Path.segment _ _).trans (p.trans (Path.segment _ _)),?_⟩
    rw [Path.trans_range,Path.trans_range,Path.range_segment,Path.range_segment]
    refine union_subset subset_union_left (union_subset hp ?_)
    intro y hy
    exact Or.inr (mem_iUnion.mpr ⟨k,
      (convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _) h hy⟩)

/-- A finite annular connector is made of the initial clipped edge
followed by the tip-to-first-cut path, using the original carriers. -/
theorem FirstOuterCut.annulus_path {R : ℝ} (cut : FirstOuterCut w R)
    (hg : ∃ m : ℕ, R = exitRadius m) :
    ∃ p : Path w.point cut.hit, range p ⊆ w.carrier ∧
      ∀ t, (exitRadius n)^2 ≤ (p t).1^2+(p t).2^2 ∧ (p t).1^2+(p t).2^2 ≤ R^2 := by
  obtain ⟨q,hq,_,hqi⟩ := cut.prefix_path hg
  let b := Path.segment w.point (exitPoint d w.tip)
  have hb : range b ⊆ segment ℝ w.point (exitPoint d w.tip) := by rw [Path.range_segment]
  let p := b.trans q
  have hp : range p ⊆ w.carrier := by
    rw [Path.trans_range]
    exact union_subset (hb.trans subset_union_left) (hq.trans cut.prefixCarrier_subset_ray)
  refine ⟨p,hp,fun t => ⟨w.carrier_in_closed_exterior (hp (mem_range_self t)),?_⟩⟩
  have gq : ∀ t, (q t).1^2+(q t).2^2 ≤ R^2 := by
    intro t
    by_cases he : t = 1
    · subst t
      rw [q.target,cut.onCircle]
    · exact (hqi t (lt_of_le_of_ne t.2.2 (fun h => he (Subtype.ext h)))).le
  change ((b.trans q) t).1^2+((b.trans q) t).2^2 ≤ R^2
  rw [Path.trans_apply]
  split_ifs
  · exact (cut.clippedInitial (hb (mem_range_self _)) : _ < R^2).le
  · exact gq _

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.ActualExitData.path_to_carrier
#print axioms Q23.RepairPercolation.Harris.ActualExitData.carrier_in_closed_exterior
#print axioms Q23.RepairPercolation.Harris.FirstOuterCut.annulus_path
