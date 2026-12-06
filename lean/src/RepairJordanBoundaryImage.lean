import RepairSaturatedJordanImage

open Set
namespace Q23.Repair

/-- An actual continuous injective image of one Jordan boundary is again a
Jordan boundary. Injectivity is required on the boundary only. -/
theorem JordanDisk.exists_image_boundary_disk (K : JordanDisk)
    {f : Plane → Plane} (hf : Continuous f) (hi : Set.InjOn f K.boundary) :
    ∃ J : JordanDisk, J.boundary = f '' K.boundary := by
  let e := Q23.External.planeHomeomorph
  let g := e.symm ∘ f ∘ e
  have hg : Continuous g := e.symm.continuous.comp (hf.comp e.continuous)
  obtain ⟨p,hp,him⟩ := K.boundary_isJordanCurve
  apply Q23.External.exists_repairJordanDisk
  refine ⟨g ∘ p,⟨hg.comp_continuousOn hp.continuousOn,?_,?_⟩,?_⟩
  · exact congrArg g hp.closes
  · intro x hx y hy heq
    have hb₁ : e (p x) ∈ K.boundary := by
      change p x ∈ e ⁻¹' K.boundary
      exact him ▸ mem_image_of_mem p ⟨hx.1,hx.2.le⟩
    have hb₂ : e (p y) ∈ K.boundary := by
      change p y ∈ e ⁻¹' K.boundary
      exact him ▸ mem_image_of_mem p ⟨hy.1,hy.2.le⟩
    have he := hi hb₁ hb₂ (e.symm.injective heq)
    exact hp.injOn hx hy (e.injective he)
  · rw [image_comp,him]
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      change e (e.symm (f (e p))) ∈ f '' K.boundary
      rw [e.apply_symm_apply]
      exact ⟨e p,hp,rfl⟩
    · change e z ∈ f '' K.boundary → z ∈ g '' (e ⁻¹' K.boundary)
      rintro ⟨p,hp,he⟩
      refine ⟨e.symm p,?_,?_⟩
      · change e (e.symm p) ∈ K.boundary
        rwa [e.apply_symm_apply]
      · change e.symm (f (e (e.symm p))) = z
        rw [e.apply_symm_apply,he,e.symm_apply_apply]

/-- Proper branch collapse applied to the slightly expanded ambient disk.
Only the closed disk is saturated; a fiber meeting a chosen boundary tip
may also contain points strictly inside that disk. -/
theorem JordanDisk.exists_closed_boundary_image_disk (K : JordanDisk)
    {f : Plane → Plane} (hf : IsProperMap f) (hsur : Function.Surjective f)
    (hi : Set.InjOn f K.boundary)
    (hcl : ∀ x y, f x = f y → (x ∈ K.closedDisk ↔ y ∈ K.closedDisk)) :
    ∃ J : JordanDisk, J.boundary = f '' K.boundary ∧ J.closedDisk = f '' K.closedDisk := by
  obtain ⟨J,hJ⟩ := K.exists_image_boundary_disk hf.continuous hi
  exact ⟨J,hJ,(K.image_closed_of_saturated_closed J hf hsur hJ.symm hcl).symm⟩

#print axioms JordanDisk.exists_image_boundary_disk
#print axioms JordanDisk.exists_closed_boundary_image_disk
end Q23.Repair
