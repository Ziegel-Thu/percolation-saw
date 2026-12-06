import Schoenflies.JordanSchoenflies
import Q23UnitSphere
import RepairDiskTopology

open Set Metric
namespace Q23.External

noncomputable def planeHomeomorph : Schoenflies.Plane ≃ₜ Q23.Repair.Plane :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans
    (Homeomorph.piFinTwo (fun _ : Fin 2 => ℝ))

@[simp] theorem planeHomeomorph_fst (x : Schoenflies.Plane) :
    (planeHomeomorph x).1 = x 0 := rfl

@[simp] theorem planeHomeomorph_snd (x : Schoenflies.Plane) :
    (planeHomeomorph x).2 = x 1 := rfl

private theorem unitCircle_iff {z : Schoenflies.Plane} :
    planeHomeomorph z ∈ Q23.Repair.unitCircle ↔ z ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := EuclideanSpace.real_norm_sq_eq z
  simp only [Fin.sum_univ_two] at h
  change (planeHomeomorph z).1 ^ 2 + (planeHomeomorph z).2 ^ 2 = 1 ↔ ‖z‖ = 1
  simp only [planeHomeomorph_fst,planeHomeomorph_snd,← h]
  constructor <;> intro hz
  · nlinarith only [hz,norm_nonneg z]
  · rw [hz]
    norm_num

private theorem ambient_maps_sphere {C : Set Schoenflies.Plane} (hC : Schoenflies.IsJordanCurve C) :
    ∃ F : Schoenflies.Plane ≃ₜ Schoenflies.Plane, F '' sphere 0 1 = C := by
  obtain ⟨e⟩ := unitSphere_isJordanCurve.homeomorph hC
  obtain ⟨F,hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph unitSphere_isJordanCurve hC e
  refine ⟨F,?_⟩
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [hF ⟨w,hw⟩]
    exact (e ⟨w,hw⟩).property
  · intro hz
    let w := e.symm ⟨z,hz⟩
    refine ⟨w.val,w.property,?_⟩
    rw [hF w]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)

/-- Exact imported-theorem restriction: the actual Q23 Jordan disk whose
boundary is an arbitrary Jordan curve, in Q23's product plane coordinates. -/
theorem exists_repairJordanDisk {C : Set Q23.Repair.Plane}
    (hC : Schoenflies.IsJordanCurve (planeHomeomorph ⁻¹' C)) :
    ∃ D : Q23.Repair.JordanDisk, D.boundary = C := by
  obtain ⟨F,hF⟩ := ambient_maps_sphere hC
  let T := planeHomeomorph.symm.trans (F.trans planeHomeomorph)
  let D : Q23.Repair.JordanDisk := ⟨fun z => T z.val,
    T.continuous.comp continuous_subtype_val,fun a b h => Subtype.ext (T.injective h)⟩
  refine ⟨D,?_⟩
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z.val ∈ Q23.Repair.unitCircle at hz
    have hz' := unitCircle_iff.mp (show planeHomeomorph (planeHomeomorph.symm z.val) ∈
        Q23.Repair.unitCircle by simpa only [Homeomorph.apply_symm_apply] using hz)
    have hin : F (planeHomeomorph.symm z.val) ∈ planeHomeomorph ⁻¹' C := hF ▸ ⟨_,hz',rfl⟩
    exact hin
  · intro hx
    have hh : planeHomeomorph.symm x ∈ planeHomeomorph ⁻¹' C := by simpa using hx
    rw [← hF] at hh
    obtain ⟨w,hw,hweq⟩ := hh
    have hwC := unitCircle_iff.mpr hw
    have hwD : planeHomeomorph w ∈ Q23.Repair.unitClosedDisk := le_of_eq hwC
    refine ⟨⟨planeHomeomorph w,hwD⟩,hwC,?_⟩
    change planeHomeomorph (F (planeHomeomorph.symm (planeHomeomorph w))) = x
    rw [Homeomorph.symm_apply_apply,hweq,Homeomorph.apply_symm_apply]

#print axioms exists_repairJordanDisk
end Q23.External
