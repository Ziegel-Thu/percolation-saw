import RepairDryWellPreparationLegSaturation
import RepairDryWellPreparationInternalCollapse
import RepairDryWellPreparationEndpoints
import RepairNormalizationLiftBuildPath

open Set
namespace Q23.Repair.Normalization
noncomputable section

private theorem range_unitInterval_of_simple_ends (f : UnitInterval → UnitInterval)
    (hf : Continuous f)
    (h₀ : ∀ t, f t = f 0 → t = 0) (h₁ : ∀ t, f t = f 1 → t = 1) :
    range f = uIcc (f 0) (f 1) := by
  have hm (a b : UnitInterval) (hab : a ≤ b) :
      ∀ z ∈ uIcc (f a) (f b), ∃ u ∈ Icc a b, f u = z := by
    intro z hz
    have hO := (isPreconnected_Icc.image f hf.continuousOn
      (s := Icc a b)).ordConnected
    rcases le_total (f a) (f b) with h|h
    · have hz' := uIcc_of_le h ▸ hz
      exact hO.out (mem_image_of_mem f (left_mem_Icc.mpr hab))
        (mem_image_of_mem f (right_mem_Icc.mpr hab)) hz'
    · have hz' := uIcc_of_ge h ▸ hz
      exact hO.out (mem_image_of_mem f (right_mem_Icc.mpr hab))
        (mem_image_of_mem f (left_mem_Icc.mpr hab)) hz'
  apply Subset.antisymm
  · rintro z ⟨t,rfl⟩
    have htop : ∀ u : UnitInterval, u ≤ 1 := fun u => u.property.2
    have hbot : ∀ u : UnitInterval, 0 ≤ u := fun u => u.property.1
    by_cases ht0 : t = 0
    · rw [ht0]; exact left_mem_uIcc
    by_cases ht1 : t = 1
    · rw [ht1]; exact right_mem_uIcc
    have hh0 := lt_of_le_of_ne (hbot t) (Ne.symm ht0)
    have hh1 := lt_of_le_of_ne (htop t) ht1
    rcases le_total (f 0) (f 1) with h|h
    · rw [uIcc_of_le h]
      constructor
      · by_contra! hn
        obtain ⟨u,hu,he⟩ := hm t 1 (htop _) (z := f 0)
          (uIcc_of_le (hn.le.trans h) ▸ ⟨hn.le,h⟩)
        exact hh0.not_ge ((h₀ u he) ▸ hu.1)
      · by_contra! hn
        obtain ⟨u,hu,he⟩ := hm 0 t (hbot _) (z := f 1)
          (uIcc_of_le (h.trans hn.le) ▸ ⟨h,hn.le⟩)
        exact hh1.not_ge ((h₁ u he) ▸ hu.2)
    · rw [uIcc_of_ge h]
      constructor
      · by_contra! hn
        obtain ⟨u,hu,he⟩ := hm 0 t (hbot _) (z := f 1)
          (uIcc_of_ge (hn.le.trans h) ▸ ⟨hn.le,h⟩)
        exact hh1.not_ge ((h₁ u he) ▸ hu.2)
      · by_contra! hn
        obtain ⟨u,hu,he⟩ := hm t 1 (htop _) (z := f 0)
          (uIcc_of_ge (h.trans hn.le) ▸ ⟨h,hn.le⟩)
        exact hh0.not_ge ((h₀ u he) ▸ hu.1)
  · intro z hz
    obtain ⟨u,_,he⟩ := hm 0 1 (by norm_num) z hz
    exact ⟨u,he⟩

/-- A path inside a simple ambient arc occupies the exact subarc between
its endpoints if it never returns to either endpoint. Its interior may
pause or collapse intervals; no injectivity is imposed on that path. -/
theorem range_eq_of_simple_ends_in_ambient_arc {a b p q : Plane}
    (f : Path a b) (hf : Function.Injective f) (g h : Path p q)
    (hg : range g ⊆ range f) (hh : range h ⊆ range f)
    (hg₀ : ∀ t, g t = p → t = 0) (hg₁ : ∀ t, g t = q → t = 1)
    (hh₀ : ∀ t, h t = p → t = 0) (hh₁ : ∀ t, h t = q → t = 1) :
    range g = range h := by
  let E : UnitInterval ≃ₜ range f :=
    (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let G : UnitInterval → UnitInterval := fun t => E.symm ⟨g t,hg ⟨t,rfl⟩⟩
  let H : UnitInterval → UnitInterval := fun t => E.symm ⟨h t,hh ⟨t,rfl⟩⟩
  have hgC : Continuous G := E.symm.continuous.comp (g.continuous.subtype_mk _)
  have hhC : Continuous H := E.symm.continuous.comp (h.continuous.subtype_mk _)
  have g₀ : G 0 = H 0 := by
    exact congrArg E.symm (Subtype.ext (g.source.trans h.source.symm))
  have g₁ : G 1 = H 1 := by
    exact congrArg E.symm (Subtype.ext (g.target.trans h.target.symm))
  have hiG (t : UnitInterval) : f (G t) = g t :=
    congrArg Subtype.val (E.apply_symm_apply ⟨g t,hg ⟨t,rfl⟩⟩)
  have hiH (t : UnitInterval) : f (H t) = h t :=
    congrArg Subtype.val (E.apply_symm_apply ⟨h t,hh ⟨t,rfl⟩⟩)
  have heG := range_unitInterval_of_simple_ends G hgC
    (fun u hu => hg₀ _ ((hiG u).symm.trans ((congrArg f hu).trans ((hiG 0).trans g.source))))
    (fun u hu => hg₁ _ ((hiG u).symm.trans ((congrArg f hu).trans ((hiG 1).trans g.target))))
  have heH := range_unitInterval_of_simple_ends H hhC
    (fun u hu => hh₀ _ ((hiH u).symm.trans ((congrArg f hu).trans ((hiH 0).trans h.source))))
    (fun u hu => hh₁ _ ((hiH u).symm.trans ((congrArg f hu).trans ((hiH 1).trans h.target))))
  rw [g₀,g₁,← heH] at heG
  have himG : f '' range G = range g := by
    ext z
    constructor
    · rintro ⟨_,⟨u,rfl⟩,hu⟩
      exact ⟨u,(hiG _).symm.trans hu⟩
    · rintro ⟨u,rfl⟩
      exact ⟨G u,⟨u,rfl⟩,hiG u⟩
  have himH : f '' range H = range h := by
    ext z
    constructor
    · rintro ⟨_,⟨u,rfl⟩,hu⟩
      exact ⟨u,(hiH _).symm.trans hu⟩
    · rintro ⟨u,rfl⟩
      exact ⟨H u,⟨u,rfl⟩,hiH u⟩
  rw [← himG,← himH,heG]

#print axioms range_eq_of_simple_ends_in_ambient_arc
end
end Q23.Repair.Normalization
