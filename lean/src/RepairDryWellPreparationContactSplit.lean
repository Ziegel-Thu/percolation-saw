import RepairDryWellPreparationLayerContacts

open Set Metric
namespace Q23.Repair

private theorem interval_open_left {U : Set UnitInterval} (hU : IsOpen U) {x : UnitInterval}
    (hx : x ∈ U) (h : 0 < x.val) : ∃ w ∈ U, w < x := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let c : ℝ := min ε x.val / 2
  have hc : 0 < c := half_pos (lt_min hε h)
  have hcx : c < x.val := by dsimp [c]; have := min_le_right ε x.val; linarith
  have hcε : c < ε := by dsimp [c]; have := min_le_left ε x.val; linarith
  let w : UnitInterval := ⟨x.val-c,⟨by linarith,by linarith [x.property.2]⟩⟩
  refine ⟨w,hsub ?_,?_⟩
  · change dist (x.val-c) x.val < ε
    rw [Real.dist_eq,show x.val-c-x.val = -c by ring,abs_neg,abs_of_pos hc]
    exact hcε
  · change x.val-c < x.val
    linarith

private theorem interval_open_right {U : Set UnitInterval} (hU : IsOpen U) {x : UnitInterval}
    (hx : x ∈ U) (h : x.val < 1) : ∃ w ∈ U, x < w := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let c : ℝ := min ε (1-x.val) / 2
  have hc : 0 < c := half_pos (lt_min hε (by linarith))
  have hcx : c < 1-x.val := by dsimp [c]; have := min_le_right ε (1-x.val); linarith
  have hcε : c < ε := by dsimp [c]; have := min_le_left ε (1-x.val); linarith
  let w : UnitInterval := ⟨x.val+c,⟨by linarith [x.property.1],by linarith⟩⟩
  refine ⟨w,hsub ?_,?_⟩
  · change dist (x.val+c) x.val < ε
    rw [Real.dist_eq,show x.val+c-x.val = c by ring,abs_of_pos hc]
    exact hcε
  · change x.val < x.val+c
    linarith

/-- Inside a compact inner parameter interval, a nonempty open connected
subinterval cuts its closed parameter interval into exactly two closed
endpoint intervals, both nonempty even when one is a point. -/
theorem compact_parameter_sdiff_open_eq_two_closed {s t : UnitInterval}
    (hs : 0 < s.val) (ht : t.val < 1) (U : Set UnitInterval)
    (hU : IsOpen U) (hCon : IsConnected U) (hsub : U ⊆ Icc s t) :
    ∃ a b : UnitInterval, s ≤ a ∧ a < b ∧ b ≤ t ∧
      U = Ioo a b ∧ Icc s t \ U = Icc s a ∪ Icc b t := by
  have hC : IsCompact (closure U) := isClosed_closure.isCompact
  have hK := hCon.nonempty.mono subset_closure
  obtain ⟨a,ha⟩ := hC.exists_isLeast hK
  obtain ⟨b,hb⟩ := hC.exists_isGreatest hK
  have hct : closure U ⊆ Icc s t := closure_minimal hsub isClosed_Icc
  have ha₀ := hs.trans_le (show s.val ≤ a.val from (hct ha.1).1)
  have hb₁ := (show b.val ≤ t.val from (hct hb.1).2).trans_lt ht
  have hinto : U ⊆ Ioo a b := by
    intro u hu
    have hl : a ≤ u := ha.2 (subset_closure hu)
    have hr : u ≤ b := hb.2 (subset_closure hu)
    refine ⟨lt_of_le_of_ne hl ?_,lt_of_le_of_ne hr ?_⟩
    · intro e
      subst u
      obtain ⟨v,hv,hvlt⟩ := interval_open_left hU hu ha₀
      exact not_lt_of_ge (ha.2 (subset_closure hv)) hvlt
    · intro e
      subst u
      obtain ⟨v,hv,hvlt⟩ := interval_open_right hU hu hb₁
      exact not_lt_of_ge (hb.2 (subset_closure hv)) hvlt
  have hEq : U = Ioo a b := by
    refine Subset.antisymm hinto ?_
    intro x hx
    have hBelow : ∃ v ∈ U, v < x := by
      by_contra! h
      have hu : U ⊆ Ici x := h
      exact not_lt_of_ge ((closure_minimal hu isClosed_Ici) ha.1) hx.1
    have hAbove : ∃ v ∈ U, x < v := by
      by_contra! h
      have hu : U ⊆ Iic x := fun w hw => h w hw
      exact not_lt_of_ge ((closure_minimal hu isClosed_Iic) hb.1) hx.2
    obtain ⟨u,hu,hux⟩ := hBelow
    obtain ⟨v,hv,hxv⟩ := hAbove
    let E := Subtype.val '' U
    have hpre : IsPreconnected E :=
      hCon.isPreconnected.image _ continuous_subtype_val.continuousOn
    have he : x.val ∈ E := hpre.Icc_subset ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ⟨hux.le,hxv.le⟩
    obtain ⟨z,hz,heq⟩ := he
    exact Subtype.ext heq ▸ hz
  obtain ⟨w,hw⟩ := hCon.nonempty
  have hab := (hinto hw).1.trans (hinto hw).2
  refine ⟨a,b,(hct ha.1).1,hab,(hct hb.1).2,hEq,?_⟩
  rw [hEq]
  ext y
  simp only [mem_sdiff,mem_Icc,mem_Ioo,mem_union]
  constructor
  · rintro ⟨⟨hsy,hyt⟩,h⟩
    by_cases hy : y ≤ a
    · exact Or.inl ⟨hsy,hy⟩
    · exact Or.inr ⟨le_of_not_gt (fun hyb => h ⟨lt_of_not_ge hy,hyb⟩),hyt⟩
  · rintro (⟨hsy,hya⟩|⟨hby,hyt⟩)
    · exact ⟨⟨hsy,hya.trans (hab.le.trans (hct hb.1).2)⟩,fun h => not_lt_of_ge hya h.1⟩
    · exact ⟨⟨(hct ha.1).1.trans (hab.le.trans hby),hyt⟩,fun h => not_lt_of_ge hby h.2⟩

#print axioms compact_parameter_sdiff_open_eq_two_closed
end Q23.Repair
