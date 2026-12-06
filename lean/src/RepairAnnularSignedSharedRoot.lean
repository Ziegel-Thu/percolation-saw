import RepairAnnularSignedCylinder

open Set
namespace Q23.Repair.AnnularSlit

/-- The exact last crossing of a continuous height function over the bottom
cut, independent of a traversal's behavior near its start. -/
theorem exists_last_nonpositive_crossing
    (f : UnitInterval → ℝ) (hf : Continuous f) (h0 : f 0 ≤ 0) (h1 : 0 < f 1) :
    ∃ t : UnitInterval, f t = 0 ∧ ∀ u, t < u → 0 < f u := by
  let S := f ⁻¹' Iic (0 : ℝ)
  have hSC : IsCompact S := (isClosed_Iic.preimage hf).isCompact
  have hSN : S.Nonempty := ⟨0,h0⟩
  obtain ⟨t,ht,hmax⟩ := hSC.exists_isMaxOn hSN (continuous_id.continuousOn (s := S))
  have hle : f t ≤ 0 := ht
  have hEq : f t = 0 := by
    by_contra hn
    have htneg : f t < 0 := lt_of_le_of_ne hle hn
    have hB : (0 : ℝ) ∈ Icc (f t) (f 1) := ⟨htneg.le,h1.le⟩
    obtain ⟨u,hu,hue⟩ := intermediate_value_Icc
      (show t ≤ 1 from t.2.2) hf.continuousOn hB
    have htu : t < u := lt_of_le_of_ne hu.1 (fun h => hn (h ▸ hue))
    exact (not_le_of_gt htu) (hmax (show u ∈ S from hue.le))
  exact ⟨t,hEq,fun u htu => lt_of_not_ge (fun hu => (not_le_of_gt htu) (hmax hu))⟩

/-- Two different routings sharing their initial segment have the very
same last bottom crossing, provided both later tails avoid the bottom.
This is what lets one move a common tied root to its own distinct
physical contact without assuming the routing is monotone in height. -/
theorem exists_shared_last_bottom_crossing
    (f g : UnitInterval → ℝ) (hf : Continuous f) (a : UnitInterval)
    (h0 : f 0 ≤ 0) (ha : ∀ u, a ≤ u → 0 < f u ∧ 0 < g u)
    (hagree : ∀ u, u ≤ a → f u = g u) :
    ∃ t : UnitInterval, t < a ∧ f t = 0 ∧ g t = 0 ∧
      ∀ u, t < u → 0 < f u ∧ 0 < g u := by
  obtain ⟨t,ht,h⟩ := exists_last_nonpositive_crossing f hf h0 (ha 1 a.2.2).1
  have hta : t < a := lt_of_not_ge (fun hle => (not_lt_of_ge ht.le) (ha t hle).1)
  refine ⟨t,hta,ht,(hagree t hta.le).symm.trans ht,fun u hu => ⟨h u hu,?_⟩⟩
  by_cases hAu : a ≤ u
  · exact (ha u hAu).2
  · rw [← hagree u (le_of_not_ge hAu)]
    exact h u hu

end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.exists_shared_last_bottom_crossing

namespace Q23.Repair.AnnularSlit

private theorem positive_min_above {F : UnitInterval → ℝ} (hc : Continuous F)
    (a : UnitInterval) (hpos : ∀ t, a ≤ t → 0 < F t) :
    ∃ δ > 0, ∀ t, a ≤ t → δ ≤ F t := by
  obtain ⟨x,hx,hm⟩ := (isClosed_Ici (a := a)).isCompact.exists_isMinOn
    (show (Set.Ici a).Nonempty from ⟨a,Set.mem_Ici.mpr (show a ≤ a from le_rfl)⟩) hc.continuousOn
  exact ⟨F x,hpos x hx,fun t ht => hm ht⟩

/-- Implement a shared bottom bump for finitely many pairs. The distance-like
penalty w may vanish exactly at the original bottom roots; no monotone-height
or boundary-only-contact condition on the tails is required. -/
theorem exists_common_signed_bottom_bump {ι : Type*} [Fintype ι] [Nonempty ι]
    (P Q : ι → CylinderPath) (a : ι → UnitInterval) (w : C(Circle, ℝ))
    (hroot : ∀ i, w ((P i).angle 0) = 0)
    (hagree : ∀ i t, t ≤ a i → (P i).angle t = (Q i).angle t ∧ (P i).height t = (Q i).height t)
    (hP : ∀ i t, a i ≤ t → 0 < (P i).height t + w ((P i).angle t))
    (hQ : ∀ i t, a i ≤ t → 0 < (Q i).height t + w ((Q i).angle t)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧
      ∀ i, ∃ t : UnitInterval, t < a i ∧
        (P i).angle t = (Q i).angle t ∧
        (P i).height t = ε - w ((P i).angle t) ∧
        (Q i).height t = ε - w ((Q i).angle t) ∧
        ∀ v, t < v →
          ε - w ((P i).angle v) < (P i).height v ∧
          ε - w ((Q i).angle v) < (Q i).height v := by
  classical
  let fp (i : ι) := fun t => (P i).height t + w ((P i).angle t)
  let fq (i : ι) := fun t => (Q i).height t + w ((Q i).angle t)
  have hcp (i) : Continuous (fp i) := (P i).height.continuous.add
    (w.continuous.comp (P i).angle.continuous)
  have hcq (i) : Continuous (fq i) := (Q i).height.continuous.add
    (w.continuous.comp (Q i).angle.continuous)
  choose dP hdP hlP using fun i => positive_min_above (hcp i) (a i) (hP i)
  choose dQ hdQ hlQ using fun i => positive_min_above (hcq i) (a i) (hQ i)
  obtain ⟨i₀,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun i => min (dP i) (dQ i))
    Finset.univ_nonempty
  let ε := min (min (dP i₀) (dQ i₀) / 2) (1/8)
  have he : 0 < ε := lt_min (half_pos (lt_min (hdP i₀) (hdQ i₀))) (by norm_num)
  have hε (i) : ε < min (dP i) (dQ i) := by
    have h := hmin i (Finset.mem_univ i)
    have h0 : 0 < min (dP i₀) (dQ i₀) := lt_min (hdP i₀) (hdQ i₀)
    exact (lt_of_le_of_lt (min_le_left _ _) (half_lt_self h0)).trans_le h
  refine ⟨ε,he,lt_of_le_of_lt (min_le_right _ _) (by norm_num),fun i => ?_⟩
  have hzero : fp i 0 - ε ≤ 0 := by
    change (P i).height 0 + w ((P i).angle 0) - ε ≤ 0
    rw [(P i).start_height,hroot i,zero_add]
    linarith
  have htail (u : UnitInterval) (hu : a i ≤ u) : 0 < fp i u - ε ∧ 0 < fq i u - ε :=
    ⟨sub_pos.mpr ((hε i).trans_le ((min_le_left _ _).trans (hlP i u hu))),
      sub_pos.mpr ((hε i).trans_le ((min_le_right _ _).trans (hlQ i u hu)))⟩
  have heq (u : UnitInterval) (hu : u ≤ a i) : fp i u - ε = fq i u - ε := by
    simp only [fp,fq,(hagree i u hu).1,(hagree i u hu).2]
  obtain ⟨t,ht,hf,hg,hTail⟩ := exists_shared_last_bottom_crossing _ _
    ((hcp i).sub continuous_const) (a i) hzero htail heq
  refine ⟨t,ht,(hagree i t ht.le).1,?_,?_,?_⟩
  · change (P i).height t + w ((P i).angle t) - ε = 0 at hf
    linarith
  · change (Q i).height t + w ((Q i).angle t) - ε = 0 at hg
    linarith
  · intro v hv
    obtain ⟨hfp,hfq⟩ := hTail v hv
    change 0 < (P i).height v + w ((P i).angle v) - ε at hfp
    change 0 < (Q i).height v + w ((Q i).angle v) - ε at hfq
    exact ⟨by linarith,by linarith⟩

end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.exists_common_signed_bottom_bump
