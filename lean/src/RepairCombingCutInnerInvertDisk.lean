import RepairSchoenfliesInside
import Schoenflies.Inversion
import Schoenflies.ArcComplement

open Set
namespace Q23.Repair

local notation "E" => Schoenflies.Plane
noncomputable abbrev combingPlaneEquiv := Q23.External.planeHomeomorph

noncomputable def combingInvert (c p : Plane) : Plane :=
  combingPlaneEquiv (Schoenflies.invert (combingPlaneEquiv.symm c) (combingPlaneEquiv.symm p))

theorem combingInvert_involutive (c : Plane) : Function.Involutive (combingInvert c) := by
  intro p
  simp [combingInvert, Schoenflies.invert_invert]

@[simp] theorem combingInvert_center (c : Plane) : combingInvert c c = c := by
  simp [combingInvert]

theorem combingInvert_continuousOn (c : Plane) : ContinuousOn (combingInvert c) {c}ᶜ := by
  apply combingPlaneEquiv.continuous.comp_continuousOn
  exact (Schoenflies.continuousOn_invert (combingPlaneEquiv.symm c)).comp
    combingPlaneEquiv.symm.continuous.continuousOn (fun p hp =>
      fun h => hp (combingPlaneEquiv.symm.injective (mem_singleton_iff.mp h)))

/-- Inversion of a Jordan disk, centered strictly inside it, with exact
open/closed membership swaps off the puncture and exact boundary image. -/
structure CombingInvertedDisk (c : Plane) (D : JordanDisk) where
  disk : JordanDisk
  center : c ∈ disk.openDisk
  boundary : disk.boundary = combingInvert c '' D.boundary
  open_swap : ∀ p, p ≠ c → (combingInvert c p ∈ disk.openDisk ↔ p ∉ D.closedDisk)
  closed_swap : ∀ p, p ≠ c → (combingInvert c p ∈ disk.closedDisk ↔ p ∉ D.openDisk)

theorem combing_inverted_disk_exists (c : Plane) (D : JordanDisk) (hc : c ∈ D.openDisk) :
    Nonempty (CombingInvertedDisk c D) := by
  let a : E := combingPlaneEquiv.symm c
  let C := combingPlaneEquiv ⁻¹' D.boundary
  have ha : a ∈ Schoenflies.inside C := by
    rw [D.schoenflies_inside_eq]
    change combingPlaneEquiv (combingPlaneEquiv.symm c) ∈ D.openDisk
    simpa using hc
  have hJ := D.boundary_isJordanCurve
  have hCJ := hJ.invert_image ha.1
  have hpre : combingPlaneEquiv ⁻¹' (combingInvert c '' D.boundary) =
      Schoenflies.invert a '' C := by
    ext p
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨combingPlaneEquiv.symm q,(combingPlaneEquiv.apply_symm_apply q).symm ▸ hq,
        combingPlaneEquiv.injective he⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨combingPlaneEquiv q,hq,by simp [combingInvert,a]⟩
  obtain ⟨B,hB⟩ := Q23.External.exists_repairJordanDisk
    (show Schoenflies.IsJordanCurve (combingPlaneEquiv ⁻¹' (combingInvert c '' D.boundary)) from hpre ▸ hCJ)
  have hins := Schoenflies.invert_image_outside_union_singleton
    (fun _ => Schoenflies.arc_complement) hJ ha
  rw [← hpre, ← hB, B.schoenflies_inside_eq, D.schoenflies_outside_eq] at hins
  have hcenter : c ∈ B.openDisk := by
    have h : a ∈ Schoenflies.invert a '' (combingPlaneEquiv ⁻¹' D.closedDiskᶜ) ∪ {a} :=
      Or.inr rfl
    rw [hins] at h
    change combingPlaneEquiv (combingPlaneEquiv.symm c) ∈ B.openDisk at h
    rwa [combingPlaneEquiv.apply_symm_apply] at h
  have hopen (p : Plane) (hp : p ≠ c) :
      combingInvert c p ∈ B.openDisk ↔ p ∉ D.closedDisk := by
    let x := combingPlaneEquiv.symm p
    change Schoenflies.invert a x ∈ combingPlaneEquiv ⁻¹' B.openDisk ↔ _
    rw [← hins]
    constructor
    · rintro (⟨y,hy,hxy⟩ | h)
      · have hy' := Schoenflies.invert_injective a hxy
        subst y
        exact fun hh => hy ((combingPlaneEquiv.apply_symm_apply p).symm ▸ hh)
      · have he : Schoenflies.invert a x = Schoenflies.invert a a := h.trans (Schoenflies.invert_center a).symm
        exact (hp (combingPlaneEquiv.symm.injective (Schoenflies.invert_injective a he))).elim
    · intro h
      apply Or.inl
      refine ⟨x,?_,rfl⟩
      change combingPlaneEquiv (combingPlaneEquiv.symm p) ∉ D.closedDisk
      simpa using h
  refine ⟨B,hcenter,hB,hopen,fun p hp => ?_⟩
  have hBU : B.closedDisk = B.boundary ∪ B.openDisk := by
    ext q
    rw [B.boundary_eq_closed_sdiff_open,mem_union,mem_sdiff]
    have hh : q ∈ B.openDisk → q ∈ B.closedDisk := by rintro ⟨u,hu,rfl⟩; exact ⟨u,rfl⟩
    tauto
  rw [hBU, hB,mem_union,
    (combingInvert_involutive c).injective.mem_set_image, hopen p hp,
    D.boundary_eq_closed_sdiff_open, mem_sdiff]
  have hsub : p ∈ D.openDisk → p ∈ D.closedDisk := by
    rintro ⟨u,hu,rfl⟩
    exact ⟨u,rfl⟩
  tauto

end Q23.Repair
#print axioms Q23.Repair.combing_inverted_disk_exists
