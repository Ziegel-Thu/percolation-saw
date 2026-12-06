import RepairDryWellPreparationCollarChart
import RepairJordanProtectedHomeomorph
import RepairCombingCutCircleObstruction

open Set unitInterval
open scoped Topology
namespace Q23.Repair

/-- Choose an ambient chart whose disk center is a given genuine interior mark. -/
theorem JordanDisk.exists_unitCollarChart_at (D : JordanDisk) (m : Plane) (hm : m ∈ D.openDisk) :
    ∃ F : Plane ≃ₜ Plane, F '' unitCircle = D.boundary ∧ F 0 = m := by
  obtain ⟨E,hb,hcl⟩ := D.exists_unitCollarChart
  have h0cl : (0:Plane) ∈ unitClosedDisk := by norm_num [unitClosedDisk]
  have h0 : E 0 ∈ D.openDisk := by
    have hc : E 0 ∈ D.closedDisk := hcl ▸ ⟨0,h0cl,rfl⟩
    by_contra h
    have he : E 0 ∈ D.boundary := by
      rw [D.boundary_eq_closed_sdiff_open]
      exact ⟨hc,h⟩
    rw [← hb] at he
    obtain ⟨p,hp,ep⟩ := he
    have ep' := E.injective ep
    subst p
    norm_num [unitCircle] at hp
  obtain ⟨T,e,_,fix⟩ := exists_region_supported_point_move D.openDisk_isOpen
    D.openDisk_isConnected.isPreconnected h0 hm
  refine ⟨E.trans T,?_,e⟩
  change (T ∘ E) '' unitCircle = D.boundary
  have hh : T '' (E '' unitCircle) = (T ∘ E) '' unitCircle := Set.image_image _ _ _
  rw [← hh,hb]
  have hp (p : Plane) (h : p ∈ D.boundary) : T p = p := by
    apply fix
    rw [D.boundary_eq_closed_sdiff_open] at h
    exact h.2
  ext y
  constructor
  · rintro ⟨p,h,rfl⟩
    rwa [hp p h]
  · intro h
    exact ⟨y,h,hp y h⟩

abbrev MarkPuncturedPlane (m : Plane) := {x : Plane // x ≠ m}

noncomputable def planeComplexHomeo : Plane ≃ₜ ℂ :=
  Complex.equivRealProdCLM.symm.toHomeomorph

noncomputable def complexUnitNormalize (u : {w : ℂ // w ≠ 0}) : Circle :=
  ⟨u.val / (‖u.val‖ : ℂ), by
    change u.val / (‖u.val‖ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr u.property)]⟩

theorem complexUnitNormalize_continuous : Continuous complexUnitNormalize := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.div
    (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
    (fun w => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property))

theorem complexUnitNormalize_on_circle (w : Circle) :
    complexUnitNormalize ⟨w.val,fun h => by simpa [h] using w.norm_coe⟩ = w := by
  apply Subtype.ext
  change w.val / (‖w.val‖ : ℂ) = w.val
  simp [w.norm_coe]

theorem planeComplexHomeo_mem_unitCircle (w : ℂ) :
    planeComplexHomeo.symm w ∈ unitCircle ↔ ‖w‖ = 1 := by
  change w.re ^ 2 + w.im ^ 2 = 1 ↔ _
  rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    nlinarith only [h,norm_nonneg w]
  · intro h
    rw [h]
    norm_num

/-- Retraction to the model circle after undoing an ambient marked chart. -/
noncomputable def markedCircleProjection {m : Plane} (F : Plane ≃ₜ Plane) (hm : F 0 = m) :
    C(MarkPuncturedPlane m,Circle) := by
  let f (q : MarkPuncturedPlane m) : {w : ℂ // w ≠ 0} :=
    ⟨planeComplexHomeo (F.symm q.val),fun h => q.property (by
      have h0 : planeComplexHomeo (0:Plane) = 0 := rfl
      have eq := planeComplexHomeo.injective (h.trans h0.symm)
      exact (F.apply_symm_apply q.val).symm.trans ((congrArg F eq).trans hm))⟩
  have hf : Continuous f := ((planeComplexHomeo.continuous.comp
    (F.symm.continuous.comp continuous_subtype_val))).subtype_mk _
  exact ⟨complexUnitNormalize ∘ f,complexUnitNormalize_continuous.comp hf⟩

theorem markedCircleProjection_on_chart {m : Plane} (F : Plane ≃ₜ Plane) (hm : F 0 = m)
    (w : Circle) (h : F (planeComplexHomeo.symm w.val) ≠ m) :
    markedCircleProjection F hm ⟨F (planeComplexHomeo.symm w.val),h⟩ = w := by
  unfold markedCircleProjection
  change complexUnitNormalize ⟨planeComplexHomeo (F.symm (F (planeComplexHomeo.symm w.val))),_⟩ = w
  convert complexUnitNormalize_on_circle w using 2
  apply Subtype.ext
  change planeComplexHomeo (F.symm (F (planeComplexHomeo.symm w.val))) = w.val
  rw [F.symm_apply_apply,planeComplexHomeo.apply_symm_apply]

end Q23.Repair
#print axioms Q23.Repair.markedCircleProjection_on_chart
