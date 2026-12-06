import RepairTightenChord
import Q23SchoenfliesDisk

open Set Metric
namespace Q23.Repair

private theorem prep_chart_unitCircle_iff {z : Schoenflies.Plane} :
    Q23.External.planeHomeomorph z ∈ unitCircle ↔ z ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := EuclideanSpace.real_norm_sq_eq z
  simp only [Fin.sum_univ_two] at h
  change (Q23.External.planeHomeomorph z).1 ^ 2 +
    (Q23.External.planeHomeomorph z).2 ^ 2 = 1 ↔ ‖z‖ = 1
  simp only [Q23.External.planeHomeomorph_fst,Q23.External.planeHomeomorph_snd,← h]
  constructor <;> intro hz
  · nlinarith only [hz,norm_nonneg z]
  · rw [hz]
    norm_num

/-- One common ambient chart for the pendant arcs, preserving the whole
closed disk instead of only the boundary. -/
theorem JordanDisk.exists_unitCollarChart (D : JordanDisk) :
    ∃ F : Plane ≃ₜ Plane, F '' unitCircle = D.boundary ∧
      F '' unitClosedDisk = D.closedDisk := by
  let T := Q23.External.planeHomeomorph
  let C := T ⁻¹' D.boundary
  have hC : Schoenflies.IsJordanCurve C := D.boundary_isJordanCurve
  obtain ⟨e⟩ := Q23.External.unitSphere_isJordanCurve.homeomorph hC
  obtain ⟨g,hg⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    Q23.External.unitSphere_isJordanCurve hC e
  let F := T.symm.trans (g.trans T)
  have hsc (w : Plane) : w ∈ unitCircle ↔ T.symm w ∈ sphere 0 1 := by
    simpa only [T, Homeomorph.apply_symm_apply] using
      (prep_chart_unitCircle_iff (z := T.symm w))
  have hF : F '' unitCircle = D.boundary := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      have he := hg ⟨T.symm w,hsc w |>.mp hw⟩
      show T (g (T.symm w)) ∈ D.boundary
      rw [he]
      exact (e ⟨T.symm w,hsc w |>.mp hw⟩).property
    · intro hx
      have hx' : T.symm x ∈ C := by simpa [C] using hx
      let w := e.symm ⟨T.symm x,hx'⟩
      refine ⟨T w.val,?_ ,?_⟩
      · exact prep_chart_unitCircle_iff.mpr w.property
      · change T (g (T.symm (T w.val))) = x
        rw [Homeomorph.symm_apply_apply,hg w]
        have hh := congrArg Subtype.val (e.apply_symm_apply ⟨T.symm x,hx'⟩)
        rw [hh,Homeomorph.apply_symm_apply]
  let B : JordanDisk := ⟨fun z => F z.val, F.continuous.comp continuous_subtype_val,
    fun x y h => Subtype.ext (F.injective h)⟩
  have hbc : B.boundary = F '' unitCircle := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.val,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      have hpd : p ∈ unitClosedDisk := le_of_eq hp
      exact ⟨⟨p,hpd⟩,hp,rfl⟩
  have hbd : B.closedDisk = F '' unitClosedDisk := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  rw [hF] at hbc
  exact ⟨F,hF,hbd.symm.trans
    (Subset.antisymm (B.closedDisk_subset_of_boundary_subset D (hbc.le.trans (by rw [D.boundary_eq_closed_sdiff_open]; exact sdiff_subset)))
      (D.closedDisk_subset_of_boundary_subset B (hbc.ge.trans (by rw [B.boundary_eq_closed_sdiff_open]; exact sdiff_subset))))⟩

#print axioms JordanDisk.exists_unitCollarChart
end Q23.Repair
