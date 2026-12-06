import RepairSchoenfliesInside
import RepairFiniteArcCollapse

open Set
namespace Q23.Repair

/-- Saturation under the exact fibers lets the image commute with complement. -/
theorem image_compl_of_saturated {f : Plane → Plane} (hs : Function.Surjective f) (Y : Set Plane)
    (sat : ∀ x y, f x = f y → (x ∈ Y ↔ y ∈ Y)) :
    f '' Yᶜ = (f '' Y)ᶜ := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hx ((sat y x he).mp hy)
  · intro hz
    obtain ⟨x,rfl⟩ := hs z
    exact ⟨x,fun hx => hz ⟨x,hx,rfl⟩,rfl⟩

theorem isOpen_image_of_saturated {f : Plane → Plane}
    (hs : Function.Surjective f) (hc : IsClosedMap f) {Y : Set Plane}
    (hY : IsOpen Y) (sat : ∀ x y, f x = f y → (x ∈ Y ↔ y ∈ Y)) :
    IsOpen (f '' Y) := by
  apply isClosed_compl_iff.mp
  rw [← image_compl_of_saturated hs Y sat]
  exact hc _ hY.isClosed_compl

private theorem exterior_preconnected_image (J : JordanDisk) : IsPreconnected J.closedDiskᶜ := by
  let e := Q23.External.planeHomeomorph
  have hh := (Schoenflies.jordan_curve_theorem J.boundary_isJordanCurve).isConnected_outside
  rw [J.schoenflies_outside_eq] at hh
  exact e.isPreconnected_preimage.mp hh.isPreconnected

private theorem compact_plane_univ_impossible {U : Set Plane}
    (h : IsCompact U) (hu : (univ : Set Plane) ⊆ U) : False := by
  have h₁ : IsCompact (Prod.fst '' U) := h.image continuous_fst
  have hm : (Prod.fst '' U).Nonempty := ⟨0,(0,0),hu (mem_univ _),rfl⟩
  obtain ⟨p,_,hp⟩ := h₁.exists_isMaxOn hm continuous_id.continuousOn
  have hq : p+1 ∈ Prod.fst '' U := ⟨(p+1,0),hu (mem_univ _),rfl⟩
  have he : p+1 ≤ p := hp hq
  linarith

private theorem disk_closed_union_open_boundary_image (J : JordanDisk) :
    J.closedDisk = J.openDisk ∪ J.boundary := by
  rw [J.boundary_eq_closed_sdiff_open,union_sdiff_self]
  exact (union_eq_right.mpr (by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩)).symm

/-- A proper surjective collapse saturated on the two sides of the input
circle preserves both regions once its actual boundary is identified with
the boundary of a genuine new Jordan disk. This rules out switching the
bounded and unbounded components. -/
theorem JordanDisk.image_regions_of_saturated_boundary
    (K J : JordanDisk) {f : Plane → Plane} (hf : IsProperMap f) (hsur : Function.Surjective f)
    (hB : f '' K.boundary = J.boundary)
    (hop : ∀ x y, f x = f y → (x ∈ K.openDisk ↔ y ∈ K.openDisk))
    (hcl : ∀ x y, f x = f y → (x ∈ K.closedDisk ↔ y ∈ K.closedDisk)) :
    f '' K.openDisk = J.openDisk ∧ f '' K.closedDisk = J.closedDisk := by
  let U := f '' K.openDisk
  let V := f '' K.closedDiskᶜ
  have hOpen : IsOpen U := isOpen_image_of_saturated hsur hf.isClosedMap K.openDisk_isOpen hop
  have hOut : IsOpen V := isOpen_image_of_saturated hsur hf.isClosedMap
    K.closedDisk_isClosed.isOpen_compl (fun x y h => not_congr (hcl x y h))
  have hUV : Disjoint U V := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    apply hy ((hcl x y hxy.symm).mp ?_)
    obtain ⟨q,_,rfl⟩ := hx
    exact ⟨q,rfl⟩
  have hun : J.boundaryᶜ = U ∪ V := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,rfl⟩ := hsur z
      by_cases hx : x ∈ K.closedDisk
      · by_cases hi : x ∈ K.openDisk
        · exact Or.inl ⟨x,hi,rfl⟩
        · have hb : x ∈ K.boundary := by
            rw [K.boundary_eq_closed_sdiff_open]; exact ⟨hx,hi⟩
          exact (hz (hB ▸ (show f x ∈ f '' K.boundary from ⟨x,hb,rfl⟩))).elim
      · exact Or.inr ⟨x,hx,rfl⟩
    · rw [← hB]
      rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) ⟨y,hy,heq⟩
      · rw [K.boundary_eq_closed_sdiff_open] at hy
        exact hy.2 ((hop x y heq.symm).mp hx)
      · rw [K.boundary_eq_closed_sdiff_open] at hy
        exact hx ((hcl y x heq).mp hy.1)
  have Jbound : J.boundaryᶜ = J.openDisk ∪ J.closedDiskᶜ := by
    ext x
    rw [J.boundary_eq_closed_sdiff_open]
    simp only [mem_compl_iff,mem_sdiff,mem_union]; tauto
  have hUconn : IsConnected U := K.openDisk_isConnected.image _ hf.continuous.continuousOn
  have hUi : U ⊆ J.openDisk := by
    have hJdis : Disjoint J.openDisk J.closedDiskᶜ := by
      apply disjoint_left.mpr
      rintro _ ⟨q,_,rfl⟩ h
      exact h ⟨q,rfl⟩
    have hu : U ⊆ J.openDisk ∪ J.closedDiskᶜ := by rw [← Jbound,hun]; exact subset_union_left
    rcases hUconn.isPreconnected.subset_or_subset J.openDisk_isOpen J.closedDisk_isClosed.isOpen_compl
      hJdis hu with h|h
    · exact h
    · obtain ⟨z,hz⟩ := hUconn.nonempty
      have hOuter :
          J.closedDiskᶜ ⊆ U := by
        have ht : J.closedDiskᶜ ⊆ U ∪ V := by rw [← hun,Jbound]; exact subset_union_right
        exact (exterior_preconnected_image J).subset_left_of_subset_union hOpen hOut hUV ht ⟨z,h hz,hz⟩
      exfalso
      apply compact_plane_univ_impossible ((K.closedDisk_isCompact.image hf.continuous).union J.closedDisk_isCompact)
      intro x _
      by_cases hx : x ∈ J.closedDisk
      · exact Or.inr hx
      · obtain ⟨y,⟨q,_,rfl⟩,rfl⟩ := hOuter hx
        exact Or.inl ⟨K.map q,⟨q,rfl⟩,rfl⟩
  have hJU : J.openDisk ⊆ U := by
    have ht : J.openDisk ⊆ U ∪ V := by rw [← hun,Jbound]; exact subset_union_left
    obtain ⟨z,hz⟩ := hUconn.nonempty
    exact J.openDisk_isConnected.isPreconnected.subset_left_of_subset_union hOpen hOut hUV ht ⟨z,hUi hz,hz⟩
  have hE : f '' K.openDisk = J.openDisk := Subset.antisymm hUi hJU
  refine ⟨hE,?_⟩
  rw [disk_closed_union_open_boundary_image K,image_union,hE,hB,
    disk_closed_union_open_boundary_image J]

/-- Closed-region version: mixed boundary/interior fibers are allowed.
Only the actual closed disk is assumed fiber-saturated, and its boundary
IMAGE is already a Jordan boundary. Useful for a disk with exactly one
selected boundary point per boundary-attached collapse branch. -/
theorem JordanDisk.image_closed_of_saturated_closed
    (K J : JordanDisk) {f : Plane → Plane} (hf : IsProperMap f) (hsur : Function.Surjective f)
    (hB : f '' K.boundary = J.boundary)
    (hcl : ∀ x y, f x = f y → (x ∈ K.closedDisk ↔ y ∈ K.closedDisk)) :
    f '' K.closedDisk = J.closedDisk := by
  let U := f '' K.closedDisk \ J.boundary
  let V := f '' K.closedDiskᶜ
  have hV : V = (f '' K.closedDisk)ᶜ := image_compl_of_saturated hsur K.closedDisk hcl
  have hU : U = (f '' K.openDiskᶜ)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hxb⟩ ⟨y,hy,he⟩
      have hyc := (hcl x y he.symm).mp hx
      have hb : y ∈ K.boundary := by
        rw [K.boundary_eq_closed_sdiff_open]
        exact ⟨hyc,hy⟩
      exact hxb (hB ▸ ⟨y,hb,he⟩)
    · intro hz
      obtain ⟨x,rfl⟩ := hsur z
      have hxo : x ∈ K.openDisk := by
        by_contra hn
        exact hz ⟨x,hn,rfl⟩
      have hxc : x ∈ K.closedDisk := by
        obtain ⟨q,_,rfl⟩ := hxo
        exact ⟨q,rfl⟩
      refine ⟨⟨x,hxc,rfl⟩,?_⟩
      intro h
      obtain ⟨y,hb,hy⟩ := (show f x ∈ f '' K.boundary from hB.symm ▸ h)
      rw [K.boundary_eq_closed_sdiff_open] at hb
      exact hz ⟨y,hb.2,hy⟩
  have hUo : IsOpen U := by
    rw [hU]
    exact (hf.isClosedMap _ K.openDisk_isOpen.isClosed_compl).isOpen_compl
  have hVo : IsOpen V := by
    rw [hV]
    exact (hf.isClosedMap _ K.closedDisk_isClosed).isOpen_compl
  have hUV : Disjoint U V := by
    rw [hV]
    exact disjoint_left.mpr (fun _ h h' => h' h.1)
  have hJb : J.boundary ⊆ f '' K.closedDisk := by
    rw [← hB, K.boundary_eq_closed_sdiff_open]
    exact image_mono sdiff_subset
  have hpart : J.boundaryᶜ = U ∪ V := by
    change J.boundaryᶜ = (f '' K.closedDisk \ J.boundary) ∪ V
    rw [hV]
    ext z
    simp only [mem_compl_iff,mem_sdiff,mem_union]
    have h := fun hz : z ∈ J.boundary => hJb hz
    tauto
  have Jpart : J.boundaryᶜ = J.openDisk ∪ J.closedDiskᶜ := by
    ext x
    rw [J.boundary_eq_closed_sdiff_open]
    simp only [mem_compl_iff,mem_sdiff,mem_union]; tauto
  have hbound : J.openDisk ⊆ J.closedDisk := by
    rintro _ ⟨q,_,rfl⟩
    exact ⟨q,rfl⟩
  have Vnot : ¬ V ⊆ J.openDisk := by
    intro h
    apply compact_plane_univ_impossible ((K.closedDisk_isCompact.image hf.continuous).union J.closedDisk_isCompact)
    intro z _
    by_cases hz : z ∈ f '' K.closedDisk
    · exact Or.inl hz
    · exact Or.inr (hbound (h (hV.symm ▸ hz)))
  have ho : V ⊆ J.closedDiskᶜ := by
    have hVconn : IsPreconnected V :=
      (exterior_preconnected_image K).image _ hf.continuous.continuousOn
    have hVsub : V ⊆ J.openDisk ∪ J.closedDiskᶜ := by rw [← Jpart,hpart]; exact subset_union_right
    have hD : Disjoint J.openDisk J.closedDiskᶜ := disjoint_left.mpr (fun _ h h' => h' (hbound h))
    exact (hVconn.subset_or_subset J.openDisk_isOpen J.closedDisk_isClosed.isOpen_compl hD hVsub).resolve_left Vnot
  have he : J.closedDiskᶜ ⊆ V := by
    have hc : J.closedDiskᶜ ⊆ V ∪ U := by
      rw [union_comm,← hpart,Jpart]
      exact subset_union_right
    have hNV : V.Nonempty := by
      by_contra! h
      exact Vnot (h ▸ empty_subset _)
    obtain ⟨z,hz⟩ := hNV
    exact (exterior_preconnected_image J).subset_left_of_subset_union hVo hUo hUV.symm hc ⟨z,ho hz,hz⟩
  have hcomp : (f '' K.closedDisk)ᶜ = J.closedDiskᶜ := hV.symm.trans (Subset.antisymm ho he)
  exact compl_injective hcomp

#print axioms JordanDisk.image_closed_of_saturated_closed
#print axioms image_compl_of_saturated
#print axioms isOpen_image_of_saturated
#print axioms JordanDisk.image_regions_of_saturated_boundary
end Q23.Repair
