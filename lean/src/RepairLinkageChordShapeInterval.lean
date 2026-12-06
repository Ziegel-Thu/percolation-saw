import RepairLinkageSemiChords

open Set
namespace Q23.Repair

/-- There is a closed interval of base contacts whenever there are no
internal exterior components. This does not assume interval clipping. -/
theorem linkage_closed_contact_set_ordConnected_of_no_internal
    {x y : Plane} (A : JordanDisk) (f : Path x y) (hf : Function.Injective f)
    (hEmpty : IsEmpty (LinkageInternalSemichord A f)) :
    (f ⁻¹' A.closedDisk).OrdConnected := by
  constructor
  intro a ha b hb t ht
  by_contra hto
  have hat : a < t := lt_of_le_of_ne ht.1 (fun h => hto (h ▸ ha))
  have htb : t < b := lt_of_le_of_ne ht.2 (fun h => hto (h.symm ▸ hb))
  let S := range f \ A.closedDisk
  have htS : f t ∈ S := ⟨⟨t,rfl⟩,hto⟩
  let V := connectedComponentIn S (f t)
  have hV : V ∈ components S := ⟨f t,htS,rfl⟩
  have hsub : V ⊆ f '' Ioo a b :=
    adler_component_between_missing_parameters f hf sdiff_subset hat htb
      (fun h => h.2 ha) (fun h => h.2 hb) htS
  have hx : x ∉ V := by
    intro h
    obtain ⟨u,hu,he⟩ := hsub h
    have heq := hf (he.trans f.source.symm)
    rw [heq] at hu
    exact (not_lt_of_ge a.property.1) hu.1
  have hy : y ∉ V := by
    intro h
    obtain ⟨u,hu,he⟩ := hsub h
    have heq := hf (he.trans f.target.symm)
    rw [heq] at hu
    exact (not_lt_of_ge b.property.2) hu.2
  obtain ⟨g,_⟩ := exists_indexed_internal_semichord A f hf hV hx hy
  exact hEmpty.false g

/-- Closed interval clipping for a closed base disk meets minimum and maximum.
The equality on the actual path parameter interval is exact. -/
theorem linkage_closed_contact_set_eq_Icc_of_ordConnected
    {x y : Plane} (A : JordanDisk) (f : Path x y)
    (hConn : (f ⁻¹' A.closedDisk).OrdConnected)
    (hNonempty : (f ⁻¹' A.closedDisk).Nonempty) :
    ∃ a b : UnitInterval, a ≤ b ∧ f ⁻¹' A.closedDisk = Icc a b := by
  have hK : IsCompact (f ⁻¹' A.closedDisk) := (A.closedDisk_isClosed.preimage f.continuous).isCompact
  obtain ⟨a,ha,hale⟩ := hK.exists_isLeast hNonempty
  obtain ⟨b,hb,hble⟩ := hK.exists_isGreatest hNonempty
  exact ⟨a,b,hale hb,Subset.antisymm (fun _ hz => ⟨hale hz,hble hz⟩)
    (hConn.out ha hb)⟩

/-- An open chord of an actual simple segment is an open parameter interval
when the entire segment's two endpoints are off the disk interior. -/
theorem linkage_open_disk_component_eq_Ioo
    {x y : Plane} (D : JordanDisk) (f : Path x y) (hf : Function.Injective f)
    (hx : x ∉ D.openDisk) (hy : y ∉ D.openDisk)
    {V : Set Plane} (hV : V ∈ components (range f ∩ D.openDisk)) :
    ∃ a b : UnitInterval, a < b ∧ V = f '' Ioo a b ∧
      f a ∉ D.openDisk ∧ f b ∉ D.openDisk := by
  obtain ⟨_,⟨⟨t,rfl⟩,htD⟩,rfl⟩ := hV
  let S := range f ∩ D.openDisk
  let K : Set UnitInterval := f ⁻¹' D.openDiskᶜ
  have hK : IsClosed K := D.openDisk_isOpen.isClosed_compl.preimage f.continuous
  have htS : f t ∈ S := ⟨⟨t,rfl⟩,htD⟩
  have hleft : (K ∩ Iic t).Nonempty := by
    refine ⟨0,?_,t.property.1⟩
    change f 0 ∉ D.openDisk
    rwa [f.source]
  have hright : (K ∩ Ici t).Nonempty := by
    refine ⟨1,?_,t.property.2⟩
    change f 1 ∉ D.openDisk
    rwa [f.target]
  have hCL : IsCompact (K ∩ Iic t) := (hK.inter isClosed_Iic).isCompact
  have hCR : IsCompact (K ∩ Ici t) := (hK.inter isClosed_Ici).isCompact
  obtain ⟨a,ha,hamax⟩ := hCL.exists_isGreatest hleft
  obtain ⟨b,hb,hbmin⟩ := hCR.exists_isLeast hright
  have hat : a < t := lt_of_le_of_ne ha.2 (fun h => (h ▸ ha.1) htD)
  have htb : t < b := lt_of_le_of_ne hb.2 (fun h => (h.symm ▸ hb.1) htD)
  have hou : ∀ s ∈ Ioo a b, f s ∈ D.openDisk := by
    intro u hu
    by_contra h
    rcases le_total u t with hul | hur
    · exact (not_le_of_gt hu.1) (hamax ⟨h,hul⟩)
    · exact (not_le_of_gt hu.2) (hbmin ⟨h,hur⟩)
  refine ⟨a,b,hat.trans htb,?_ ,ha.1,hb.1⟩
  refine Subset.antisymm
    (adler_component_between_missing_parameters f hf inter_subset_left hat htb
      (fun h => ha.1 h.2) (fun h => hb.1 h.2) htS) ?_
  have hconn : IsPreconnected (f '' Ioo a b) :=
    isPreconnected_Ioo.image f f.continuous.continuousOn
  apply hconn.subset_connectedComponentIn (mem_image_of_mem f ⟨hat,htb⟩)
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨⟨u,rfl⟩,hou u hu⟩

/-- If each open upper-level chord meets the same connected lower-level
closed trace, there is at most one upper-level chord. -/
theorem linkage_upper_chords_unique_of_lower_closed_interval
    {x y : Plane} (A D : JordanDisk) (f : Path x y)
    (hNested : A.closedDisk ⊆ D.openDisk)
    (hConn : (f ⁻¹' A.closedDisk).OrdConnected)
    (hmeet : ∀ V ∈ components (range f ∩ D.openDisk), (V ∩ A.closedDisk).Nonempty) :
    (components (range f ∩ D.openDisk)).Subsingleton := by
  intro V hV W hW
  obtain ⟨z,hzV,hzA⟩ := hmeet V hV
  obtain ⟨w,hwW,hwA⟩ := hmeet W hW
  obtain ⟨v,hv,rfl⟩ := hV
  obtain ⟨u,hu,rfl⟩ := hW
  have hzrange := (connectedComponentIn_subset _ _ hzV).1
  have hwrange := (connectedComponentIn_subset _ _ hwW).1
  let T := f '' (f ⁻¹' A.closedDisk)
  have hc : IsPreconnected T := hConn.isPreconnected.image f f.continuous.continuousOn
  have hsub : T ⊆ range f ∩ D.openDisk := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨⟨t,rfl⟩,hNested ht⟩
  have hT (x : Plane) (h1 : x ∈ range f) (h2 : x ∈ A.closedDisk) : x ∈ T := by
    obtain ⟨t,rfl⟩ := h1
    exact ⟨t,h2,rfl⟩
  have hwV := hc.subset_connectedComponentIn (hT _ hzrange hzA) hsub (hT _ hwrange hwA)
  rw [← connectedComponentIn_eq hzV] at hwV
  exact (connectedComponentIn_eq hwV).trans (connectedComponentIn_eq hwW).symm

/-- The exact two geometric semicords of any upper-level chord when the
closed lower trace is an interval that the chord meets. -/
theorem linkage_chord_has_exactly_two_semichords_of_lower_closed_interval
    {x y : Plane} (A D : JordanDisk) (f : Path x y) (hf : Function.Injective f)
    (hNested : A.closedDisk ⊆ D.openDisk)
    (hConn : (f ⁻¹' A.closedDisk).OrdConnected)
    (hx : x ∉ D.openDisk) (hy : y ∉ D.openDisk)
    {V : Set Plane} (hV : V ∈ components (range f ∩ D.openDisk))
    (hMeet : (V ∩ A.closedDisk).Nonempty) :
    ∃ Y Z : Set Plane, Y ≠ Z ∧ components (V \ A.closedDisk) = {Y,Z} := by
  obtain ⟨a,b,hab,hVI,ha,hb⟩ := linkage_open_disk_component_eq_Ioo D f hf hx hy hV
  let K := f ⁻¹' A.closedDisk
  obtain ⟨z,hzV,hzA⟩ := hMeet
  have hzR : z ∈ range f := by
    rw [hVI] at hzV
    obtain ⟨t,ht,he⟩ := hzV
    exact ⟨t,he⟩
  obtain ⟨u,hu⟩ := hzR
  have huK : u ∈ K := by change f u ∈ A.closedDisk; rwa [hu]
  obtain ⟨c,d,hcd,hK⟩ := linkage_closed_contact_set_eq_Icc_of_ordConnected A f hConn ⟨u,huK⟩
  change K = Icc c d at hK
  have hTsub : f '' K ⊆ V := by
    obtain ⟨v,hv,rfl⟩ := hV
    have hTc : IsPreconnected (f '' K) := hConn.isPreconnected.image f f.continuous.continuousOn
    have hTx : f '' K ⊆ range f ∩ D.openDisk := by
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨⟨t,rfl⟩,hNested ht⟩
    have h := hTc.subset_connectedComponentIn (show z ∈ f '' K from ⟨u,huK,hu⟩) hTx
    rwa [← connectedComponentIn_eq hzV] at h
  have hparam (t : UnitInterval) (ht : t ∈ Icc c d) : t ∈ Ioo a b := by
    have h := hTsub (mem_image_of_mem f (hK.symm ▸ ht))
    rw [hVI] at h
    obtain ⟨w,hw,he⟩ := h
    exact hf he ▸ hw
  have hac := (hparam c (left_mem_Icc.mpr hcd)).1
  have hdb := (hparam d (right_mem_Icc.mpr hcd)).2
  let L := f '' Ioo a c
  let R := f '' Ioo d b
  let S := V \ A.closedDisk
  have hS : S = L ∪ R := by
    ext z
    constructor
    · rintro ⟨hz,hzA⟩
      rw [hVI] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      by_cases hh : t < c
      · exact Or.inl ⟨t,⟨ht.1,hh⟩,rfl⟩
      · right
        have ht' : d < t := by
          by_contra! hn
          exact hzA (show t ∈ K from hK.symm ▸ ⟨le_of_not_gt hh,hn⟩)
        exact ⟨t,⟨ht',ht.2⟩,rfl⟩
    · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
      · refine ⟨?_,?_⟩
        · rw [hVI]
          exact ⟨t,⟨ht.1,(ht.2.trans_le hcd).trans hdb⟩,rfl⟩
        · intro hcA
          have hh : t ∈ Icc c d := hK ▸ hcA
          exact (not_le_of_gt ht.2) hh.1
      · refine ⟨?_,?_⟩
        · rw [hVI]
          exact ⟨t,⟨(hac.trans_le hcd).trans ht.1,ht.2⟩,rfl⟩
        · intro hcA
          have hh : t ∈ Icc c d := hK ▸ hcA
          exact (not_le_of_gt ht.1) hh.2
  have hsub : S ⊆ range f := by
    intro z hz
    have hzx := hz.1
    rw [hVI] at hzx
    obtain ⟨t,ht,he⟩ := hzx
    exact ⟨t,he⟩
  have hm₀ : f a ∉ S := by
    intro h
    have h' : f a ∈ V := h.1
    rw [hVI] at h'
    obtain ⟨t,ht,he⟩ := h'
    exact (lt_irrefl a) ((hf he) ▸ ht.1)
  have hm₁ : f c ∉ S := fun h => h.2 (show c ∈ K from hK.symm ▸ left_mem_Icc.mpr hcd)
  have hm₂ : f d ∉ S := fun h => h.2 (show d ∈ K from hK.symm ▸ right_mem_Icc.mpr hcd)
  have hm₃ : f b ∉ S := by
    intro h
    have h' : f b ∈ V := h.1
    rw [hVI] at h'
    obtain ⟨t,ht,he⟩ := h'
    exact (lt_irrefl b) ((hf he) ▸ ht.2)
  have hcomp (a' b' : UnitInterval) (h₁ : f a' ∉ S) (h₂ : f b' ∉ S)
      (hSub : f '' Ioo a' b' ⊆ S) (s : Plane) (hs : s ∈ f '' Ioo a' b') :
      connectedComponentIn S s = f '' Ioo a' b' := by
    obtain ⟨t,ht,rfl⟩ := hs
    have hc : IsPreconnected (f '' Ioo a' b') :=
      isPreconnected_Ioo.image f f.continuous.continuousOn
    refine Subset.antisymm (adler_component_between_missing_parameters f hf hsub ht.1 ht.2 h₁ h₂
      (hSub (mem_image_of_mem f ht))) (hc.subset_connectedComponentIn (mem_image_of_mem f ht) hSub)
  have hL : L ⊆ S := by rw [hS]; exact subset_union_left
  have hR : R ⊆ S := by rw [hS]; exact subset_union_right
  obtain ⟨s,hs⟩ := exists_between hac
  obtain ⟨t,ht⟩ := exists_between hdb
  have hLn : f s ∈ L := ⟨s,hs,rfl⟩
  have hRn : f t ∈ R := ⟨t,ht,rfl⟩
  have hCL := hcomp a c hm₀ hm₁ hL
  have hCR := hcomp d b hm₂ hm₃ hR
  refine ⟨L,R,?_ ,?_⟩
  · intro h
    obtain ⟨v,hv,he⟩ : f s ∈ R := h ▸ hLn
    have hh : v = s := hf he
    subst v
    exact (not_le_of_gt (hs.2.trans_le hcd)) hv.1.le
  · ext T
    constructor
    · rintro ⟨w,hw,rfl⟩
      change w ∈ S at hw
      rw [hS] at hw
      exact hw.imp (hCL _) (hCR _)
    · rintro (rfl | rfl)
      · exact ⟨f s,hL hLn,(hCL _ hLn).symm⟩
      · exact ⟨f t,hR hRn,(hCR _ hRn).symm⟩

#print axioms linkage_closed_contact_set_ordConnected_of_no_internal
#print axioms linkage_closed_contact_set_eq_Icc_of_ordConnected
#print axioms linkage_open_disk_component_eq_Ioo
#print axioms linkage_upper_chords_unique_of_lower_closed_interval
#print axioms linkage_chord_has_exactly_two_semichords_of_lower_closed_interval
end Q23.Repair
