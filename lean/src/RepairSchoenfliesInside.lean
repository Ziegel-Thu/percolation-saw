import Q23SchoenfliesDisk
import Schoenflies.JordanClosed
import Mathlib.Analysis.Convex.PathConnected

open Set Metric
namespace Q23.Repair

local notation "E" => Schoenflies.Plane
private noncomputable abbrev planeEquiv := Q23.External.planeHomeomorph
local notation "I" => (Set.Icc (0 : ℝ) 1)

private theorem plane_norm_sq (z : E) :
    (planeEquiv z).1 ^ 2 + (planeEquiv z).2 ^ 2 = ‖z‖ ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq z
  simp only [Fin.sum_univ_two] at h
  simpa only [Q23.External.planeHomeomorph_fst,Q23.External.planeHomeomorph_snd] using h.symm

private theorem plane_unitCircle_iff (z : E) :
    planeEquiv z ∈ unitCircle ↔ z ∈ sphere (0:E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change (planeEquiv z).1 ^ 2 + (planeEquiv z).2 ^ 2 = 1 ↔ ‖z‖ = 1
  rw [plane_norm_sq]
  constructor
  · intro h
    nlinarith only [h,norm_nonneg z]
  · intro h
    rw [h]
    norm_num

private theorem plane_unitOpenDisk_iff (z : E) :
    planeEquiv z ∈ unitOpenDisk ↔ z ∈ ball (0:E) 1 := by
  rw [mem_ball_zero_iff]
  change (planeEquiv z).1 ^ 2 + (planeEquiv z).2 ^ 2 < 1 ↔ ‖z‖ < 1
  rw [plane_norm_sq]
  constructor
  · intro h
    by_contra! hn
    nlinarith only [h,hn,sq_nonneg (‖z‖-1)]
  · intro h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < 1 + ‖z‖ by positivity)
    nlinarith only [hh]

private theorem unitOpenDisk_isConnected : IsConnected unitOpenDisk := by
  have h : planeEquiv ⁻¹' unitOpenDisk = ball (0:E) 1 := Set.ext plane_unitOpenDisk_iff
  exact (planeEquiv.isConnected_preimage).mp (by rw [h]; exact (convex_ball (0:E) 1).isConnected ⟨0,mem_ball_self zero_lt_one⟩)

/-- The open image really is a connected, nonempty planar region. -/
theorem JordanDisk.openDisk_isConnected (D : JordanDisk) : IsConnected D.openDisk := by
  let inc : unitOpenDisk → unitClosedDisk := fun x => ⟨x.val,by
    change x.val.1 ^ 2 + x.val.2 ^ 2 ≤ 1
    exact le_of_lt x.property⟩
  have hc : Continuous inc := continuous_subtype_val.subtype_mk _
  letI : ConnectedSpace unitOpenDisk := isConnected_iff_connectedSpace.mp unitOpenDisk_isConnected
  have heq : Set.range (D.map ∘ inc) = D.openDisk := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨inc x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.val,hx⟩,rfl⟩
  rw [← heq]
  exact isConnected_range (D.continuous.comp hc)

/-- Any Q23 disk parameterization restricts to a Jordan loop on its exact
boundary, converted to the external Euclidean plane. -/
theorem JordanDisk.boundary_isJordanCurve (D : JordanDisk) :
    Schoenflies.IsJordanCurve (planeEquiv ⁻¹' D.boundary) := by
  classical
  obtain ⟨f,hf,him⟩ := Q23.External.unitSphere_isJordanCurve
  have hs (x : ℝ) (hx : x ∈ I) : planeEquiv (f x) ∈ unitCircle :=
    (plane_unitCircle_iff _).mpr (him ▸ mem_image_of_mem f hx)
  let h : I → unitClosedDisk := fun x => ⟨planeEquiv (f x.val),by
    change (planeEquiv (f x.val)).1 ^ 2 + (planeEquiv (f x.val)).2 ^ 2 ≤ 1
    exact le_of_eq (hs x.val x.property)⟩
  have hc : Continuous h :=
    (planeEquiv.continuous.comp (continuousOn_iff_continuous_restrict.mp hf.continuousOn)).subtype_mk _
  let g : ℝ → E := fun x => if hx : x ∈ I then planeEquiv.symm (D.map (h ⟨x,hx⟩)) else 0
  have hg (x : ℝ) (hx : x ∈ I) : g x = planeEquiv.symm (D.map (h ⟨x,hx⟩)) :=
    dif_pos hx
  refine ⟨g,⟨?_,?_,?_⟩,?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    have hh : (Set.restrict I g) = planeEquiv.symm ∘ D.map ∘ h := by
      funext x
      exact hg x x.property
    rw [hh]
    exact planeEquiv.symm.continuous.comp (D.continuous.comp hc)
  · rw [hg _ Schoenflies.zero_mem_I, hg _ Schoenflies.one_mem_I]
    congr 2
    exact Subtype.ext (congrArg planeEquiv hf.closes)
  · intro x hx y hy hxy
    have hx' : x ∈ I := ⟨hx.1,hx.2.le⟩
    have hy' : y ∈ I := ⟨hy.1,hy.2.le⟩
    rw [hg _ hx', hg _ hy'] at hxy
    exact hf.injOn hx hy (planeEquiv.injective (congrArg Subtype.val (D.injective (planeEquiv.symm.injective hxy))))
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [hg _ hx]
      change planeEquiv (planeEquiv.symm (D.map (h ⟨x,hx⟩))) ∈ D.boundary
      rw [planeEquiv.apply_symm_apply]
      exact ⟨h ⟨x,hx⟩,hs _ hx,rfl⟩
    · rintro ⟨u,hu,he⟩
      change u.val ∈ unitCircle at hu
      have hu' : planeEquiv.symm u.val ∈ sphere (0:E) 1 := (plane_unitCircle_iff _).mp (by
        simpa only [planeEquiv.apply_symm_apply] using hu)
      rw [← him] at hu'
      obtain ⟨x,hx,hfx⟩ := hu'
      refine ⟨x,hx,?_⟩
      rw [hg _ hx]
      have hxU : h ⟨x,hx⟩ = u := Subtype.ext (by
        change planeEquiv (f x) = u.val
        rw [hfx,planeEquiv.apply_symm_apply])
      rw [hxU,he,planeEquiv.symm_apply_apply]

private theorem JordanDisk.boundary_compl_eq (D : JordanDisk) :
    D.boundaryᶜ = D.openDisk ∪ D.closedDiskᶜ := by
  ext x
  rw [D.boundary_eq_closed_sdiff_open]
  simp only [mem_compl_iff,mem_sdiff,mem_union]
  tauto

/-- Component equality in the actual Q23 product-plane coordinates. -/
theorem JordanDisk.connectedComponentIn_boundary_compl_of_openDisk (D : JordanDisk)
    {x : Plane} (hx : x ∈ D.openDisk) :
    connectedComponentIn D.boundaryᶜ x = D.openDisk := by
  have hsub : D.openDisk ⊆ D.boundaryᶜ := by rw [D.boundary_compl_eq]; exact subset_union_left
  refine Subset.antisymm ?_ (D.openDisk_isConnected.isPreconnected.subset_connectedComponentIn hx hsub)
  have hdis : Disjoint D.openDisk D.closedDiskᶜ := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,_,rfl⟩ h
    exact h ⟨z,rfl⟩
  apply isPreconnected_connectedComponentIn.subset_left_of_subset_union
    D.openDisk_isOpen D.closedDisk_isClosed.isOpen_compl hdis
  · rw [← D.boundary_compl_eq]
    exact connectedComponentIn_subset _ _
  · exact ⟨x,mem_connectedComponentIn (hsub hx),hx⟩

/-- The bounded external component is exactly the preimage of the actual Q23
open image, not a separately postulated choice of interior. -/
theorem JordanDisk.schoenflies_inside_eq (D : JordanDisk) :
    Schoenflies.inside (planeEquiv ⁻¹' D.boundary) = planeEquiv ⁻¹' D.openDisk := by
  let C := planeEquiv ⁻¹' D.boundary
  obtain ⟨x,hx⟩ := D.openDisk_isConnected.nonempty
  let y := planeEquiv.symm x
  have hy : y ∈ Cᶜ := by
    change planeEquiv (planeEquiv.symm x) ∈ D.boundaryᶜ
    rw [planeEquiv.apply_symm_apply,D.boundary_compl_eq]
    exact Or.inl hx
  have he : connectedComponentIn Cᶜ y = planeEquiv ⁻¹' D.openDisk := by
    have hh : planeEquiv '' Cᶜ = D.boundaryᶜ := by
      change planeEquiv '' (planeEquiv ⁻¹' D.boundaryᶜ) = D.boundaryᶜ
      exact planeEquiv.surjective.image_preimage _
    have hg := planeEquiv.image_connectedComponentIn hy
    rw [hh,show planeEquiv y = x from planeEquiv.apply_symm_apply x,
      D.connectedComponentIn_boundary_compl_of_openDisk hx] at hg
    rw [← hg,planeEquiv.injective.preimage_image]
  have hbound : Bornology.IsBounded (connectedComponentIn Cᶜ y) := by
    rw [he]
    exact ((planeEquiv.isCompact_preimage).mpr D.closedDisk_isCompact).isBounded.subset
      (Set.preimage_mono (by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩))
  have hy' : y ∈ Schoenflies.inside C := ⟨hy,hbound⟩
  exact ((Schoenflies.jordan_curve_theorem D.boundary_isJordanCurve).connectedComponentIn_eq_inside hy').symm.trans he

/-- Matching exterior bridge, with the actual closed disk as complement. -/
theorem JordanDisk.schoenflies_outside_eq (D : JordanDisk) :
    Schoenflies.outside (planeEquiv ⁻¹' D.boundary) = planeEquiv ⁻¹' D.closedDiskᶜ := by
  ext y
  have hcover := Schoenflies.inside_union_outside (planeEquiv ⁻¹' D.boundary)
  have hdis : Disjoint (planeEquiv ⁻¹' D.openDisk) (planeEquiv ⁻¹' D.closedDiskᶜ) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨u,_,hu⟩ hn
    exact hn ⟨u,hu⟩
  rw [D.schoenflies_inside_eq] at hcover
  have hcover' : (planeEquiv ⁻¹' D.openDisk) ∪ Schoenflies.outside (planeEquiv ⁻¹' D.boundary) =
      (planeEquiv ⁻¹' D.openDisk) ∪ (planeEquiv ⁻¹' D.closedDiskᶜ) := by
    calc
      _ = (planeEquiv ⁻¹' D.boundary)ᶜ := hcover
      _ = planeEquiv ⁻¹' D.boundaryᶜ := rfl
      _ = _ := by rw [D.boundary_compl_eq,preimage_union]
  constructor
  · intro hy
    rcases (Set.ext_iff.mp hcover' y).mp (Or.inr hy) with h | h
    · exact False.elim (Set.disjoint_left.mp Schoenflies.disjoint_inside_outside
        (D.schoenflies_inside_eq ▸ h) hy)
    · exact h
  · intro hy
    rcases (Set.ext_iff.mp hcover' y).mpr (Or.inr hy) with h | h
    · exact False.elim (Set.disjoint_left.mp hdis h hy)
    · exact h

#print axioms JordanDisk.openDisk_isConnected
#print axioms JordanDisk.boundary_isJordanCurve
#print axioms JordanDisk.connectedComponentIn_boundary_compl_of_openDisk
#print axioms JordanDisk.schoenflies_inside_eq
#print axioms JordanDisk.schoenflies_outside_eq
end Q23.Repair
