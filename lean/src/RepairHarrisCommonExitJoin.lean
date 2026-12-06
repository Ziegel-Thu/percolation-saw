import RepairHarrisCommonExitPrefixTrace

open Set
open scoped unitInterval
namespace Q23.RepairPercolation.Harris

/-- Real clipping leaves a continuous path in the two named ray
prefixes and the supplied same-colour open connector. Its supporting
walk can contain full last edges, but the trace cannot go outside. -/
theorem join_pair_of_named_cuts
    {n : ℕ} {d : Bool} {ω : Environment} {i j : Fin 4} {R : ℝ}
    {a : ActualExitData n d ω i} {b : ActualExitData n d ω j}
    (u : FirstOuterCut a R) (v : FirstOuterCut b R) (hg : ∃ m : ℕ, R = exitRadius m)
    (c : OpenTraceWalk d ω) (hc₀ : c.start = a.tip) (hc₁ : c.finish = b.tip)
    (inside : c.carrier ⊆ outerStrictDisc R) :
    ∃ p : OuterOpenPath d ω R u.hit v.hit,
      range p.trace ⊆ u.prefixCarrier ∪ c.carrier ∪ v.prefixCarrier := by
  obtain ⟨p,hpc,hpw,hpi⟩ := u.prefix_path hg
  obtain ⟨q,hqc,hqw,hqi⟩ := v.prefix_path hg
  obtain ⟨mt,hmt⟩ := OpenTraceWalk.geometric (fun k => exitPoint d (c.vertices k))
  let m : Path (exitPoint d a.tip) (exitPoint d b.tip) :=
    mt.cast (congrArg (exitPoint d) hc₀.symm) (congrArg (exitPoint d) hc₁.symm)
  have hm : range m ⊆ {exitPoint d a.tip} ∪ c.carrier := by
    change range mt ⊆ {exitPoint d a.tip} ∪ c.carrier
    rw [← hc₀]
    exact hmt
  have hmi (x : I) : m x ∈ outerStrictDisc R := by
    obtain hx | hx := hm (mem_range_self x)
    · rw [mem_singleton_iff.mp hx]
      exact u.tip_mem_outerStrictDisc
    · exact inside hx
  have he₀ : u.supportingWalk.reverse.finish = c.start := by simpa using hc₀.symm
  let left := u.supportingWalk.reverse.append c he₀
  have he₁ : left.finish = v.supportingWalk.start := by simpa [left] using hc₁
  let walk := left.append v.supportingWalk he₁
  have hpu : u.supportingWalk.carrier ⊆ walk.carrier := by
    rw [← u.supportingWalk.carrier_reverse]
    exact (u.supportingWalk.reverse.left_carrier_subset_append c he₀).trans
      (left.left_carrier_subset_append v.supportingWalk he₁)
  have hcv : c.carrier ⊆ walk.carrier :=
    (u.supportingWalk.reverse.right_carrier_subset_append c he₀).trans
      (left.left_carrier_subset_append v.supportingWalk he₁)
  have hqv : v.supportingWalk.carrier ⊆ walk.carrier :=
    left.right_carrier_subset_append v.supportingWalk he₁
  let t := p.symm.trans (m.trans q)
  have tr : range t = range p ∪ (range m ∪ range q) := by
    simp only [t,Path.trans_range,Path.symm_range]
  have hti (z : I) (hz₀ : 0 < (z : ℝ)) (hz₁ : (z : ℝ) < 1) :
      t z ∈ outerStrictDisc R := by
    have tail (s : I) (hs : (s : ℝ) < 1) : (m.trans q) s ∈ outerStrictDisc R := by
      rw [Path.trans_apply]
      split_ifs
      · exact hmi _
      · exact hqi _ (by dsimp; linarith)
    change (p.symm.trans (m.trans q)) z ∈ outerStrictDisc R
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.symm_apply]
      apply hpi
      rw [unitInterval.coe_symm_eq]
      dsimp
      linarith
    · exact tail _ (by dsimp; linarith)
  refine ⟨⟨walk,t,t.continuous,t.source,t.target,?_,hti⟩,?_⟩
  · rw [tr]
    rintro x (hx | hx | hx)
    · exact hpu (hpw hx)
    · obtain hx | hx := hm hx
      · rw [mem_singleton_iff.mp hx]
        exact hpu u.tip_mem_supportingWalk
      · exact hcv hx
    · exact hqv (hqw hx)
  · rw [tr]
    rintro x (hx | hx | hx)
    · exact Or.inl (Or.inl (hpc hx))
    · obtain hx | hx := hm hx
      · rw [mem_singleton_iff.mp hx]
        exact Or.inl (Or.inl u.tip_mem_prefixCarrier)
      · exact Or.inl (Or.inr hx)
    · exact Or.inr (hqc hx)

theorem actual_join_named_outer_cut_paths : JoinNamedOuterCutPaths := by
  intro n ω w cuts
  let c := cuts.connectors
  obtain ⟨p,hp⟩ := join_pair_of_named_cuts cuts.west cuts.east cuts.genericRadius
    c.primal c.primal_first c.primal_last c.primal_inside
  obtain ⟨q,hq⟩ := join_pair_of_named_cuts cuts.north cuts.south cuts.genericRadius
    c.dual c.dual_first c.dual_last c.dual_inside
  exact ⟨p,q,hp,hq⟩

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.actual_join_named_outer_cut_paths
