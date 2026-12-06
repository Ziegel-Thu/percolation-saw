import RepairAdlerSegmentEar
import Mathlib.Topology.Subpath

open Set
namespace Q23.Repair

/-- Strengthen the local separation behind Adler's ear lemma: the far end
need only exit the ear disk, not the entire union disk. -/
theorem adler_ear_meets_first_open_of_exit_ear
    (A B U : JordanDisk) (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    (S : Set Plane) (hS : IsPreconnected S)
    (hin : (S ∩ U.openDisk).Nonempty) (hout : (S ∩ B.closedDiskᶜ).Nonempty)
    (havoid : Disjoint S (U.boundary ∩ B.closedDisk)) :
    (S ∩ A.openDisk).Nonempty := by
  by_contra! h
  have hBsub : B.closedDisk ⊆ U.closedDisk := hunion ▸ subset_union_right
  have hcover : S ⊆ B.closedDisk ∪ U.openDiskᶜ := by
    intro z hz
    by_cases hzu : z ∈ U.openDisk
    · left
      by_contra hzB
      have hzo : z ∈ U.openDisk ∩ B.closedDiskᶜ := ⟨hzu,hzB⟩
      have hopen : IsOpen (U.openDisk ∩ B.closedDiskᶜ) :=
        U.openDisk_isOpen.inter B.closedDisk_isClosed.isOpen_compl
      have hsub : U.openDisk ∩ B.closedDiskᶜ ⊆ A.closedDisk := by
        rintro v ⟨hv,hvB⟩
        have hh : v ∈ U.closedDisk := by obtain ⟨x,_,rfl⟩ := hv; exact ⟨x,rfl⟩
        rw [← hunion] at hh
        exact hh.resolve_right hvB
      have hza := interior_maximal hsub hopen hzo
      rw [A.interior_closedDisk_eq_openDisk] at hza
      have hh : z ∈ S ∩ A.openDisk := ⟨hz,hza⟩
      rwa [h] at hh
    · exact Or.inr hzu
  have hSB : (S ∩ B.closedDisk).Nonempty := by
    obtain ⟨z,hz,hzu⟩ := hin
    exact ⟨z,hz,(hcover hz).resolve_right (fun hn => hn hzu)⟩
  have hSo : (S ∩ U.openDiskᶜ).Nonempty := by
    obtain ⟨z,hz,hzB⟩ := hout
    exact ⟨z,hz,(hcover hz).resolve_left hzB⟩
  obtain ⟨z,hz,hzB,hzo⟩ := isPreconnected_closed_iff.mp hS B.closedDisk U.openDiskᶜ
    B.closedDisk_isClosed U.openDisk_isOpen.isClosed_compl hcover hSB hSo
  have hzbd : z ∈ U.boundary := by
    rw [U.boundary_eq_closed_sdiff_open]
    exact ⟨hBsub hzB,hzo⟩
  exact Set.disjoint_left.mp havoid hz ⟨hzbd,hzB⟩

private theorem adler_visit_from_parameter_interval {x y : Plane} (f : Path x y)
    (A B U : JordanDisk) (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    {a b q c : UnitInterval} (hab : a ≤ b) (hq : q ∈ Icc a b)
    (hc : c ∈ Icc a b) (hqU : f q ∈ U.openDisk) (hcB : f c ∉ B.closedDisk)
    (havoid : Disjoint (f '' Icc a b) (U.boundary ∩ B.closedDisk)) :
    ∃ t ∈ Icc a b, f t ∈ A.openDisk := by
  have hconn : IsPreconnected (f '' Icc a b) := by
    rw [← f.range_subpath_of_le a b hab]
    exact isPreconnected_range (f.subpath a b).continuous
  obtain ⟨_,⟨t,ht,rfl⟩,ha⟩ := adler_ear_meets_first_open_of_exit_ear A B U hunion
    (f '' Icc a b) hconn ⟨f q,mem_image_of_mem _ hq,hqU⟩
      ⟨f c,mem_image_of_mem _ hc,hcB⟩ havoid
  exact ⟨t,ht,ha⟩

private theorem arc_image_interval_disjoint_before {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) {a b l r : UnitInterval} (h : b < l) :
    Disjoint (f '' Icc a b) (f '' Icc l r) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  have heq := hf he
  subst v
  exact (not_le_of_gt h) (hv.1.trans hu.2)

/-- Exact local-exit formulation of the two-chord obstruction in Case B.
Unlike Case A the entire path may contain the exposed ear arc; only the
two specified parameter subintervals must avoid it. -/
theorem adler_caseB_two_chords_of_local_exit {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (A B U : JordanDisk) (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    {q l r : UnitInterval} (hqU : f q ∈ U.openDisk) (hqA : f q ∉ A.openDisk)
    (hExposed : U.boundary ∩ B.closedDisk = f '' Icc l r)
    (hx : x ∉ B.closedDisk) (hy : y ∉ B.closedDisk)
    (hlocal :
      (∃ c : UnitInterval, q ≤ c ∧ c < l ∧ f c ∉ B.closedDisk) ∨
      (∃ c : UnitInterval, r < c ∧ c ≤ q ∧ f c ∉ B.closedDisk)) :
    ∃ V W : Set Plane, V ∈ components (A.openDisk ∩ range f) ∧
      W ∈ components (A.openDisk ∩ range f) ∧ V ≠ W := by
  have hzero : (0 : UnitInterval) ≤ q := q.property.1
  have hone : q ≤ (1 : UnitInterval) := q.property.2
  apply adler_two_components_of_half_visits f hf A q hqA
  · rcases hlocal with ⟨c,hqc,hcl,hc⟩ | ⟨c,hrc,hcq,hc⟩
    · have hav : Disjoint (f '' Icc 0 q) (U.boundary ∩ B.closedDisk) := by
        rw [hExposed]
        exact arc_image_interval_disjoint_before f hf (lt_of_le_of_lt hqc hcl)
      obtain ⟨t,ht,hA⟩ := adler_visit_from_parameter_interval f A B U hunion hzero
        (right_mem_Icc.mpr hzero) (left_mem_Icc.mpr hzero) hqU (f.source.symm ▸ hx) hav
      exact ⟨t,ht.2,hA⟩
    · have hav : Disjoint (f '' Icc c q) (U.boundary ∩ B.closedDisk) := by
        rw [hExposed]
        exact (arc_image_interval_disjoint_before f hf hrc).symm
      obtain ⟨t,ht,hA⟩ := adler_visit_from_parameter_interval f A B U hunion hcq
        (right_mem_Icc.mpr hcq) (left_mem_Icc.mpr hcq) hqU hc hav
      exact ⟨t,ht.2,hA⟩
  · rcases hlocal with ⟨c,hqc,hcl,hc⟩ | ⟨c,hrc,hcq,hc⟩
    · have hav : Disjoint (f '' Icc q c) (U.boundary ∩ B.closedDisk) := by
        rw [hExposed]
        exact arc_image_interval_disjoint_before f hf hcl
      obtain ⟨t,ht,hA⟩ := adler_visit_from_parameter_interval f A B U hunion hqc
        (left_mem_Icc.mpr hqc) (right_mem_Icc.mpr hqc) hqU hc hav
      exact ⟨t,ht.1,hA⟩
    · have hav : Disjoint (f '' Icc q 1) (U.boundary ∩ B.closedDisk) := by
        rw [hExposed]
        exact (arc_image_interval_disjoint_before f hf (lt_of_lt_of_le hrc hcq)).symm
      obtain ⟨t,ht,hA⟩ := adler_visit_from_parameter_interval f A B U hunion hone
        (left_mem_Icc.mpr hone) (right_mem_Icc.mpr hone) hqU (f.target.symm ▸ hy) hav
      exact ⟨t,ht.1,hA⟩

/-- Same output in the unchanged disk-chord vocabulary when the source
segment is given by its actual simple arc. -/
theorem adler_caseB_not_subsingleton_of_local_exit {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (A B U : JordanDisk) (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    {W : Set Plane} (hW : range f = W)
    {q l r : UnitInterval} (hqU : f q ∈ U.openDisk) (hqA : f q ∉ A.openDisk)
    (hExposed : U.boundary ∩ B.closedDisk = f '' Icc l r)
    (hx : x ∉ B.closedDisk) (hy : y ∉ B.closedDisk)
    (hlocal :
      (∃ c : UnitInterval, q ≤ c ∧ c < l ∧ f c ∉ B.closedDisk) ∨
      (∃ c : UnitInterval, r < c ∧ c ≤ q ∧ f c ∉ B.closedDisk)) :
    ¬ (diskChords W A).Subsingleton := by
  obtain ⟨V,Z,hV,hZ,hne⟩ :=
    adler_caseB_two_chords_of_local_exit f hf A B U hunion hqU hqA hExposed hx hy hlocal
  rw [hW,inter_comm] at hV hZ
  intro h
  exact hne (h hV hZ)

/-- The boundary of an ear lies on the base disk's boundary or on the
exposed boundary of the glued union. -/
theorem adler_ear_boundary_subset_base_or_exposed (A B U : JordanDisk)
    (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    (hdis : Disjoint A.openDisk B.openDisk) :
    B.boundary ⊆ A.boundary ∪ (U.boundary ∩ B.closedDisk) := by
  intro x hx
  rw [B.boundary_eq_closed_sdiff_open] at hx
  by_cases hxa : x ∈ A.closedDisk
  · left
    rw [A.boundary_eq_closed_sdiff_open]
    refine ⟨hxa,?_⟩
    intro ho
    have hcl := hx.1
    rw [← B.closure_openDisk,mem_closure_iff_nhds] at hcl
    obtain ⟨z,hza,hzb⟩ := hcl A.openDisk (A.openDisk_isOpen.mem_nhds ho)
    exact Set.disjoint_left.mp hdis hza hzb
  · right
    refine ⟨?_,hx.1⟩
    rw [U.boundary_eq_closed_sdiff_open]
    refine ⟨hunion ▸ Or.inr hx.1,?_⟩
    intro hu
    have hopen : IsOpen (U.openDisk ∩ A.closedDiskᶜ) :=
      U.openDisk_isOpen.inter A.closedDisk_isClosed.isOpen_compl
    have hs : U.openDisk ∩ A.closedDiskᶜ ⊆ B.closedDisk := by
      rintro y ⟨hy,hya⟩
      have hyu : y ∈ U.closedDisk := by
        obtain ⟨z,_,rfl⟩ := hy
        exact ⟨z,rfl⟩
      rw [← hunion] at hyu
      exact hyu.resolve_left hya
    have hb := interior_maximal hs hopen (show x ∈ U.openDisk ∩ A.closedDiskᶜ from ⟨hu,hxa⟩)
    rw [B.interior_closedDisk_eq_openDisk] at hb
    exact hx.2 hb

private theorem exists_arc_parameter_off_finite {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (S : Set Plane) (hs : S.Finite)
    {a b : UnitInterval} (hab : a < b) :
    ∃ t ∈ Ioo a b, f t ∉ S := by
  let F : Set ℝ := Subtype.val '' (f ⁻¹' S)
  have hF : F.Finite := (hs.preimage hf.injOn).image _
  have hb : ¬ (Ioo a.val b.val ⊆ F) := fun h =>
    (Ioo_infinite (show a.val < b.val from hab)) (hF.subset h)
  obtain ⟨t,ht,htF⟩ := Set.not_subset.mp hb
  let w : UnitInterval := ⟨t,⟨a.property.1.trans ht.1.le,ht.2.le.trans b.property.2⟩⟩
  exact ⟨w,ht,fun h => htF ⟨w,h,rfl⟩⟩

/-- In a reduced configuration, finite base contacts plus an open incoming
parameter interval missing the ear interior give the local exit. This is
the boundary-to-closed-disk adapter for an adjacent semicord outside the
ear face. -/
theorem adler_local_exit_of_ear_interior_avoidance {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (A B U : JordanDisk)
    (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk) (hdis : Disjoint A.openDisk B.openDisk)
    (hFinite : (range f ∩ A.boundary).Finite)
    {a b l r : UnitInterval} (hab : a < b)
    (hExposed : U.boundary ∩ B.closedDisk = f '' Icc l r)
    (hseparation : b ≤ l ∨ r ≤ a)
    (havoid : Disjoint (f '' Ioo a b) B.openDisk) :
    ∃ t ∈ Ioo a b, f t ∉ B.closedDisk := by
  obtain ⟨t,ht,htA⟩ := exists_arc_parameter_off_finite f hf _ hFinite hab
  refine ⟨t,ht,?_⟩
  intro hB
  have htBo : f t ∉ B.openDisk :=
    fun h => Set.disjoint_left.mp havoid (mem_image_of_mem f ht) h
  have htBb : f t ∈ B.boundary := by rw [B.boundary_eq_closed_sdiff_open]; exact ⟨hB,htBo⟩
  rcases adler_ear_boundary_subset_base_or_exposed A B U hunion hdis htBb with hA | hY
  · exact htA ⟨⟨t,rfl⟩,hA⟩
  · rw [hExposed] at hY
    obtain ⟨u,hu,he⟩ := hY
    obtain rfl := hf he
    rcases hseparation with h | h
    · exact (not_le_of_gt (ht.2.trans_le h)) hu.1
    · exact (not_le_of_gt (lt_of_le_of_lt h ht.1)) hu.2

/-- Two forbidden parameter points of a simple arc confine any component
between them to that strict interval. -/
theorem adler_component_between_missing_parameters {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) {S : Set Plane} (hS : S ⊆ range f)
    {a t b : UnitInterval} (hat : a < t) (htb : t < b)
    (ha : f a ∉ S) (hb : f b ∉ S) (ht : f t ∈ S) :
    connectedComponentIn S (f t) ⊆ f '' Ioo a b := by
  intro z hz
  have hzS := connectedComponentIn_subset _ _ hz
  obtain ⟨u,rfl⟩ := hS hzS
  have he := connectedComponentIn_eq hz
  refine ⟨u,⟨?_,?_⟩,rfl⟩
  · by_contra! hu
    exact (adler_arc_component_ne_of_missing_middle f hf hS u a t hu hat.le hzS ht ha) he.symm
  · by_contra! hu
    exact (adler_arc_component_ne_of_missing_middle f hf hS t b u htb.le hu ht hzS hb) he

private theorem adler_caseB_one_side_exit_of_internal {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (A B U : JordanDisk)
    (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk) (hdis : Disjoint A.openDisk B.openDisk)
    (hFinite : (range f ∩ A.boundary).Finite)
    {a b l r : UnitInterval} (hab : a < b)
    (hExposed : U.boundary ∩ B.closedDisk = f '' Icc l r)
    (hseparation : b ≤ l ∨ r ≤ a) (ha : f a ∈ A.closedDisk) (hb : f b ∈ A.closedDisk)
    (hIntern : ∀ z ∈ range f \ A.closedDisk,
      connectedComponentIn (range f \ A.closedDisk) z ⊆ f '' Ioo 0 1 →
      Disjoint (connectedComponentIn (range f \ A.closedDisk) z) B.openDisk) :
    ∃ t ∈ Ioo a b, f t ∉ B.closedDisk := by
  have hAvoid : Disjoint (f '' Ioo a b) B.openDisk := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ htB
    have htA : f t ∉ A.closedDisk := by
      intro h
      rw [← A.closure_openDisk,mem_closure_iff_nhds] at h
      obtain ⟨z,hzB,hzA⟩ := h B.openDisk (B.openDisk_isOpen.mem_nhds htB)
      exact Set.disjoint_left.mp hdis hzA hzB
    have htS : f t ∈ range f \ A.closedDisk := ⟨⟨t,rfl⟩,htA⟩
    have hC := adler_component_between_missing_parameters f hf sdiff_subset ht.1 ht.2
      (fun h => h.2 ha) (fun h => h.2 hb) htS
    have hIncl : f '' Ioo a b ⊆ f '' Ioo 0 1 := by
      apply image_mono
      intro z hz
      exact ⟨lt_of_le_of_lt a.property.1 hz.1,hz.2.trans_le b.property.2⟩
    exact Set.disjoint_left.mp (hIntern _ htS (hC.trans hIncl)) (mem_connectedComponentIn htS) htB
  exact adler_local_exit_of_ear_interior_avoidance f hf A B U hunion hdis hFinite
    hab hExposed hseparation hAvoid

/-- Case B from the ear's defining face exclusion: the ear interior
misses the internally bounded exterior semicords, and both ends of its
exposed arc are actual base contacts. The original source segment cannot
hit the interior base while having only one lower-level chord. -/
theorem adler_caseB_not_subsingleton_of_internal_semichords {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (A B U : JordanDisk)
    (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk) (hdis : Disjoint A.openDisk B.openDisk)
    {W : Set Plane} (hW : range f = W) (hFinite : (range f ∩ A.boundary).Finite)
    {q l r : UnitInterval} (hlr : l ≤ r)
    (hqU : f q ∈ U.openDisk) (hqA : f q ∈ A.closedDisk) (hqB : f q ∈ B.closedDisk)
    (hl : f l ∈ A.closedDisk) (hr : f r ∈ A.closedDisk)
    (hExposed : U.boundary ∩ B.closedDisk = f '' Icc l r)
    (hx : x ∉ B.closedDisk) (hy : y ∉ B.closedDisk)
    (hIntern : ∀ z ∈ range f \ A.closedDisk,
      connectedComponentIn (range f \ A.closedDisk) z ⊆ f '' Ioo 0 1 →
      Disjoint (connectedComponentIn (range f \ A.closedDisk) z) B.openDisk) :
    ¬ (diskChords W A).Subsingleton := by
  have hqAopen : f q ∉ A.openDisk := by
    intro h
    rw [← B.closure_openDisk,mem_closure_iff_nhds] at hqB
    obtain ⟨z,hzA,hzB⟩ := hqB A.openDisk (A.openDisk_isOpen.mem_nhds h)
    exact Set.disjoint_left.mp hdis hzA hzB
  have hSep : q < l ∨ r < q := by
    by_contra! h
    have hqY : f q ∈ U.boundary ∩ B.closedDisk := hExposed ▸ mem_image_of_mem f h
    have hh := hqY.1
    rw [U.boundary_eq_closed_sdiff_open] at hh
    exact hh.2 hqU
  apply adler_caseB_not_subsingleton_of_local_exit f hf A B U hunion hW hqU hqAopen hExposed hx hy
  rcases hSep with h | h
  · obtain ⟨t,ht,htB⟩ := adler_caseB_one_side_exit_of_internal f hf A B U hunion hdis hFinite
      h hExposed (Or.inl le_rfl) hqA hl hIntern
    exact Or.inl ⟨t,ht.1.le,ht.2,htB⟩
  · obtain ⟨t,ht,htB⟩ := adler_caseB_one_side_exit_of_internal f hf A B U hunion hdis hFinite
      h hExposed (Or.inr le_rfl) hr hqA hIntern
    exact Or.inr ⟨t,ht.1,ht.2.le,htB⟩

#print axioms adler_ear_meets_first_open_of_exit_ear
#print axioms adler_caseB_two_chords_of_local_exit
#print axioms adler_caseB_not_subsingleton_of_local_exit
#print axioms adler_ear_boundary_subset_base_or_exposed
#print axioms adler_local_exit_of_ear_interior_avoidance
#print axioms adler_component_between_missing_parameters
#print axioms adler_caseB_not_subsingleton_of_internal_semichords
end Q23.Repair
