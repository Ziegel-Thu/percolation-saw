import RepairSchoenfliesCrosscut
import RepairDrawnCycleJordan

open Set
namespace Q23.Repair

private noncomputable abbrev F := Q23.External.planeHomeomorph

private theorem JordanDisk.closedDisk_eq_open_union_boundary' (D : JordanDisk) :
    D.closedDisk = D.openDisk ∪ D.boundary := by
  rw [D.boundary_eq_closed_sdiff_open,union_sdiff_self]
  exact (union_eq_right.mpr (by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩)).symm

/-- Both components of the actual closed disk cut along a proper arc.
Each side disk has the proper arc as part of its boundary. -/
structure ClosedDiskCrosscutSides (D : JordanDisk) (P : Set Plane) where
  first : JordanDisk
  second : JordanDisk
  firstArc : Set Plane
  secondArc : Set Plane
  boundary_union : firstArc ∪ secondArc = D.boundary
  first_boundary : first.boundary = firstArc ∪ P
  second_boundary : second.boundary = secondArc ∪ P
  open_union : D.openDisk \ P = first.openDisk ∪ second.openDisk
  open_disjoint : Disjoint first.openDisk second.openDisk
  closed_union : first.closedDisk ∪ second.closedDisk = D.closedDisk
  closed_inter : first.closedDisk ∩ second.closedDisk = P
  first_component : ∀ x ∈ first.closedDisk \ P,
    connectedComponentIn (D.closedDisk \ P) x = first.closedDisk \ P
  second_component : ∀ x ∈ second.closedDisk \ P,
    connectedComponentIn (D.closedDisk \ P) x = second.closedDisk \ P

theorem ClosedDiskCrosscutSides.first_open_subset (D : JordanDisk) (P : Set Plane)
    (S : ClosedDiskCrosscutSides D P) : S.first.openDisk ⊆ S.first.closedDisk \ P := by
  intro x hx
  have hsub : S.first.openDisk ⊆ D.openDisk \ P := by rw [S.open_union]; exact subset_union_left
  exact ⟨by rw [S.first.closedDisk_eq_open_union_boundary']; exact Or.inl hx,(hsub hx).2⟩

theorem ClosedDiskCrosscutSides.second_open_subset (D : JordanDisk) (P : Set Plane)
    (S : ClosedDiskCrosscutSides D P) : S.second.openDisk ⊆ S.second.closedDisk \ P := by
  intro x hx
  have hsub : S.second.openDisk ⊆ D.openDisk \ P := by rw [S.open_union]; exact subset_union_right
  exact ⟨by rw [S.second.closedDisk_eq_open_union_boundary']; exact Or.inl hx,(hsub hx).2⟩

private theorem Crosscut_component_aux (D A B : JordanDisk) (P : Set Plane)
    (hcov : A.closedDisk ∪ B.closedDisk = D.closedDisk)
    (hinter : A.closedDisk ∩ B.closedDisk = P)
    (hA : A.openDisk ⊆ A.closedDisk \ P)
    (x : Plane) (hx : x ∈ A.closedDisk \ P) :
    connectedComponentIn (D.closedDisk \ P) x = A.closedDisk \ P := by
  have hsub : A.closedDisk \ P ⊆ D.closedDisk \ P := by
    rw [← hcov]
    exact sdiff_subset_sdiff_left subset_union_left
  have hcon : IsPreconnected (A.closedDisk \ P) :=
    A.openDisk_isConnected.isPreconnected.subset_closure hA
      (by rw [A.closure_openDisk]; exact sdiff_subset)
  apply Subset.antisymm ?_ (hcon.subset_connectedComponentIn hx hsub)
  intro z hz
  have hz' := connectedComponentIn_subset _ _ hz
  refine ⟨?_,hz'.2⟩
  by_contra hzA
  have hzB : z ∈ B.closedDisk := by
    have hh := hz'.1
    rw [← hcov] at hh
    exact hh.resolve_left hzA
  let W := connectedComponentIn (D.closedDisk \ P) x
  have hW : W ⊆ A.closedDisk ∪ B.closedDisk := by
    rw [hcov]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hWpre : IsPreconnected W := isPreconnected_connectedComponentIn
  obtain ⟨y,hy,hAB⟩ := (isPreconnected_closed_iff.mp hWpre) A.closedDisk B.closedDisk
    A.closedDisk_isClosed B.closedDisk_isClosed hW
    ⟨x,mem_connectedComponentIn (hsub hx),hx.1⟩ ⟨z,hz,hzB⟩
  rw [hinter] at hAB
  exact (connectedComponentIn_subset _ _ hy).2 hAB

/-- Exact closed-disk crosscut calculus in Q23 coordinates. The arc may be a
general continuous injective arc; there is no polygonality assumption. -/
theorem JordanDisk.exists_closedCrosscutSides (D : JordanDisk) (P : Set Plane) (p q : Plane)
    (hp : p ∈ D.boundary) (hq : q ∈ D.boundary) (hne : p ≠ q)
    (hP : Schoenflies.IsArcBetween (F ⁻¹' P) (F.symm p) (F.symm q))
    (hinner : P \ {p,q} ⊆ D.openDisk) :
    Nonempty (ClosedDiskCrosscutSides D P) := by
  let C := F ⁻¹' D.boundary
  let Q := F ⁻¹' P
  have hp' : F.symm p ∈ C := by change F (F.symm p) ∈ D.boundary; simpa only [F.apply_symm_apply]
  have hq' : F.symm q ∈ C := by change F (F.symm q) ∈ D.boundary; simpa only [F.apply_symm_apply]
  have hne' : F.symm p ≠ F.symm q := fun h => hne (F.symm.injective h)
  obtain ⟨A,B,hA,hB,hcov,hint⟩ := D.boundary_isJordanCurve.two_arcs hp' hq' hne'
  have hin' : Q \ {F.symm p,F.symm q} ⊆ Schoenflies.inside C := by
    intro x hx
    change x ∈ Schoenflies.inside (F ⁻¹' D.boundary)
    rw [D.schoenflies_inside_eq]
    apply hinner
    refine ⟨hx.1,?_⟩
    rintro (h | h)
    · exact hx.2 (Or.inl (F.injective (h.trans (F.apply_symm_apply p).symm)))
    · exact hx.2 (Or.inr (F.injective (h.trans (F.apply_symm_apply q).symm)))
  have hcut : Schoenflies.IsCutPair C (F.symm p) (F.symm q) A B := ⟨hA,hB,hcov,hint⟩
  have hj (X : Set Schoenflies.Plane) (hX : Schoenflies.IsArcBetween X (F.symm p) (F.symm q))
      (hXsub : X ⊆ C) : Schoenflies.IsJordanCurve (X ∪ Q) := by
    apply Schoenflies.isJordanCurve_union hX hP
    intro x hx hxQ
    by_contra! hh
    exact (hin' ⟨hxQ,by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using hh⟩).1
      (hXsub hx)
  let A' : Set Plane := F '' A
  let B' : Set Plane := F '' B
  have hA' : F ⁻¹' A' = A := F.injective.preimage_image _
  have hB' : F ⁻¹' B' = B := F.injective.preimage_image _
  have haJ : Schoenflies.IsJordanCurve (F ⁻¹' (A' ∪ P)) := by
    rw [preimage_union,hA']
    exact hj A hA hcut.fst_subset
  have hbJ : Schoenflies.IsJordanCurve (F ⁻¹' (B' ∪ P)) := by
    rw [preimage_union,hB']
    exact hj B hB hcut.snd_subset
  obtain ⟨J,ha⟩ := Q23.External.exists_repairJordanDisk haJ
  obtain ⟨K,hb⟩ := Q23.External.exists_repairJordanDisk hbJ
  have hJK := schoenflies_crosscut_exact D.boundary_isJordanCurve hP hp' hq' hin' hcut
  have hinsideJ : Schoenflies.inside (A ∪ Q) = F ⁻¹' J.openDisk := by
    rw [← hA',← preimage_union,← ha,J.schoenflies_inside_eq]
  have hinsideK : Schoenflies.inside (B ∪ Q) = F ⁻¹' K.openDisk := by
    rw [← hB',← preimage_union,← hb,K.schoenflies_inside_eq]
  have hOpen : D.openDisk \ P = J.openDisk ∪ K.openDisk := by
    apply F.surjective.preimage_injective
    rw [preimage_sdiff,preimage_union,← D.schoenflies_inside_eq,← hinsideJ,← hinsideK]
    exact hJK.1
  have hOpenDis : Disjoint J.openDisk K.openDisk := by
    have hd := hJK.2.1
    rw [hinsideJ,hinsideK] at hd
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : F.symm x ∈ F ⁻¹' J.openDisk := by
      change F (F.symm x) ∈ J.openDisk
      simpa only [F.apply_symm_apply] using hx
    have hy' : F.symm x ∈ F ⁻¹' K.openDisk := by
      change F (F.symm x) ∈ K.openDisk
      simpa only [F.apply_symm_apply] using hy
    exact Set.disjoint_left.mp hd hx' hy'
  have hArc : A' ∪ B' = D.boundary := by
    apply F.surjective.preimage_injective
    rw [preimage_union,hA',hB']
    exact hcov
  have hArcI : A' ∩ B' = {p,q} := by
    rw [← Set.image_inter F.injective,hint,Set.image_insert_eq,Set.image_singleton,
      F.apply_symm_apply,F.apply_symm_apply]
  have hPsub : P ⊆ D.closedDisk := by
    intro x hx
    rw [D.closedDisk_eq_open_union_boundary']
    by_cases h : x ∈ ({p,q} : Set Plane)
    · rcases h with rfl | rfl
      · exact Or.inr hp
      · exact Or.inr hq
    · exact Or.inl (hinner ⟨hx,h⟩)
  have hClosed : J.closedDisk ∪ K.closedDisk = D.closedDisk := by
    rw [J.closedDisk_eq_open_union_boundary',K.closedDisk_eq_open_union_boundary',ha,hb]
    ext x
    have h1 := Set.ext_iff.mp hOpen x
    have h2 := Set.ext_iff.mp hArc x
    have h3 := Set.ext_iff.mp D.closedDisk_eq_open_union_boundary' x
    simp only [mem_sdiff,mem_union] at h1 h2 h3 ⊢
    have hh : x ∈ P → x ∈ D.closedDisk := fun h => hPsub h
    constructor
    · rintro ((hj | ha' | hp') | (hk | hb' | hp'))
      · exact h3.mpr (Or.inl (h1.mpr (Or.inl hj)).1)
      · exact h3.mpr (Or.inr (h2.mp (Or.inl ha')))
      · exact hh hp'
      · exact h3.mpr (Or.inl (h1.mpr (Or.inr hk)).1)
      · exact h3.mpr (Or.inr (h2.mp (Or.inr hb')))
      · exact hh hp'
    · intro hx
      rcases h3.mp hx with hu | hv
      · by_cases hp' : x ∈ P
        · exact Or.inl (Or.inr (Or.inr hp'))
        · rcases h1.mp ⟨hu,hp'⟩ with hj | hk
          · exact Or.inl (Or.inl hj)
          · exact Or.inr (Or.inl hk)
      · rcases h2.mpr hv with ha' | hb'
        · exact Or.inl (Or.inr (Or.inl ha'))
        · exact Or.inr (Or.inr (Or.inl hb'))
  have hClosedI : J.closedDisk ∩ K.closedDisk = P := by
    rw [J.closedDisk_eq_open_union_boundary',K.closedDisk_eq_open_union_boundary',ha,hb]
    ext x
    have h1 := Set.ext_iff.mp hOpen x
    have h2 := Set.ext_iff.mp hArc x
    have h3 := Set.ext_iff.mp hArcI x
    have hd := D.boundary_eq_closed_sdiff_open
    have h4 := Set.ext_iff.mp hd x
    simp only [mem_sdiff,mem_union,mem_insert_iff,mem_singleton_iff] at h1 h2 h3 h4 ⊢
    have hD : ¬ (x ∈ J.openDisk ∧ x ∈ K.openDisk) := fun h =>
      Set.disjoint_left.mp hOpenDis h.1 h.2
    have hpP : p ∈ P := by
      have h := hP.left_mem
      change F (F.symm p) ∈ P at h
      simpa only [F.apply_symm_apply] using h
    have hqP : q ∈ P := by
      have h := hP.right_mem
      change F (F.symm q) ∈ P at h
      simpa only [F.apply_symm_apply] using h
    have hpqP : (x = p ∨ x = q) → x ∈ P := by rintro (rfl | rfl) <;> assumption
    constructor
    · rintro ⟨hj | ha' | hp',hk | hb' | hp''⟩
      · exact False.elim (hD ⟨hj,hk⟩)
      · exact False.elim ((h4.mp (h2.mp (Or.inr hb'))).2 (h1.mpr (Or.inl hj)).1)
      · exact hp''
      · exact False.elim ((h4.mp (h2.mp (Or.inl ha'))).2 (h1.mpr (Or.inr hk)).1)
      · exact hpqP (h3.mp ⟨ha',hb'⟩)
      · exact hp''
      · exact hp'
      · exact hp'
      · exact hp'
    · intro hx
      exact ⟨Or.inr (Or.inr hx),Or.inr (Or.inr hx)⟩
  have hJA : J.openDisk ⊆ J.closedDisk \ P := by
    intro x hx
    have hsub : J.openDisk ⊆ D.openDisk \ P := by rw [hOpen]; exact subset_union_left
    exact ⟨by rw [J.closedDisk_eq_open_union_boundary']; exact Or.inl hx,(hsub hx).2⟩
  have hKA : K.openDisk ⊆ K.closedDisk \ P := by
    intro x hx
    have hsub : K.openDisk ⊆ D.openDisk \ P := by rw [hOpen]; exact subset_union_right
    exact ⟨by rw [K.closedDisk_eq_open_union_boundary']; exact Or.inl hx,(hsub hx).2⟩
  exact ⟨⟨J,K,A',B',hArc,ha,hb,hOpen,hOpenDis,hClosed,hClosedI,
    Crosscut_component_aux D J K P hClosed hClosedI hJA,
    Crosscut_component_aux D K J P (union_comm K.closedDisk J.closedDisk ▸ hClosed)
      (inter_comm K.closedDisk J.closedDisk ▸ hClosedI) hKA⟩⟩

/-- Specialization for the actual piecewise drawn paths used as Q23 legs. -/
theorem LocalDrawing.exists_drawn_closedCrosscutSides {G : FiniteMultigraph} (d : LocalDrawing G)
    (D : JordanDisk) (p : GraphPath G) (hpos : 0 < p.length) (hl : p.edgeSet ⊆ d.localEdges)
    (hp : d.vertexPoint p.start ∈ D.boundary) (hq : d.vertexPoint p.finish ∈ D.boundary)
    (hinner : d.pathInterior p ⊆ D.openDisk) :
    Nonempty (ClosedDiskCrosscutSides D (d.pathImage p)) := by
  have hne : d.vertexPoint p.start ≠ d.vertexPoint p.finish := by
    intro h
    have h₁ := d.vertex_injective h
    have h₂ := p.vertex_injective h₁
    have h₃ := congrArg Fin.val h₂
    change 0 = p.length at h₃
    omega
  exact D.exists_closedCrosscutSides _ _ _ hp hq hne (d.drawn_path_schoenflies_arc p hpos hl) hinner

private theorem crosscut_awaySide_other
    {D A B : JordanDisk} {P Inner : Set Plane}
    (hcov : A.closedDisk ∪ B.closedDisk = D.closedDisk)
    (hint : A.closedDisk ∩ B.closedDisk = P)
    (hA : ∀ x ∈ A.closedDisk \ P, connectedComponentIn (D.closedDisk \ P) x = A.closedDisk \ P)
    (hB : ∀ x ∈ B.closedDisk \ P, connectedComponentIn (D.closedDisk \ P) x = B.closedDisk \ P)
    (hBo : B.openDisk ⊆ B.closedDisk \ P) (hInner : Inner ⊆ A.closedDisk \ P)
    (hNonempty : Inner.Nonempty) :
    awaySide D.closedDisk P Inner = B.closedDisk := by
  have hAB : Disjoint (A.closedDisk \ P) (B.closedDisk \ P) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (hint ▸ ⟨hx.1,hy.1⟩)
  have hclosure : closure (B.closedDisk \ P) = B.closedDisk := by
    apply Subset.antisymm
    · exact closure_minimal sdiff_subset B.closedDisk_isClosed
    · conv_lhs => rw [← B.closure_openDisk]
      exact closure_mono hBo
  have hbi : Disjoint (B.closedDisk \ P) Inner := hAB.symm.mono_right hInner
  unfold awaySide
  apply Subset.antisymm
  · intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨hw,hh⟩ := mem_iUnion.mp hw
    obtain ⟨hd,hxx⟩ := mem_iUnion.mp hh
    have hw' := hw.1
    rw [← hcov] at hw'
    rcases hw' with hwA | hwB
    · rw [hA w ⟨hwA,hw.2⟩] at hd
      obtain ⟨v,hv⟩ := hNonempty
      exact False.elim (Set.disjoint_left.mp hd (hInner hv) hv)
    · rwa [hB w ⟨hwB,hw.2⟩,hclosure] at hxx
  · intro x hx
    obtain ⟨w,hw⟩ := B.openDisk_isConnected.nonempty
    have hwb := hBo hw
    have hwD : w ∈ D.closedDisk \ P := ⟨hcov ▸ Or.inr hwb.1,hwb.2⟩
    have hh := hB w hwb
    refine mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hwD,mem_iUnion.mpr ⟨?_,?_⟩⟩⟩
    · simpa only [hh] using hbi
    · simpa only [hh,hclosure] using hx

/-- For a connected nonempty set avoiding the proper arc, the away-side
definition in `RepairPlane` gives precisely the other closed Jordan disk. -/
theorem ClosedDiskCrosscutSides.awaySide_eq_either
    {D : JordanDisk} {P Inner : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (hi : IsConnected Inner) (hs : Inner ⊆ D.closedDisk \ P) :
    (Inner ⊆ S.first.closedDisk \ P ∧ awaySide D.closedDisk P Inner = S.second.closedDisk) ∨
      (Inner ⊆ S.second.closedDisk \ P ∧ awaySide D.closedDisk P Inner = S.first.closedDisk) := by
  obtain ⟨x,hx⟩ := hi.nonempty
  have hxd := (hs hx).1
  rw [← S.closed_union] at hxd
  rcases hxd with hL | hR
  · have hinside := hi.isPreconnected.subset_connectedComponentIn hx hs
    rw [S.first_component x ⟨hL,(hs hx).2⟩] at hinside
    exact Or.inl ⟨hinside,crosscut_awaySide_other S.closed_union S.closed_inter
      S.first_component S.second_component (S.second_open_subset D P) hinside hi.nonempty⟩
  · have hinside := hi.isPreconnected.subset_connectedComponentIn hx hs
    rw [S.second_component x ⟨hR,(hs hx).2⟩] at hinside
    exact Or.inr ⟨hinside,crosscut_awaySide_other
      (union_comm S.second.closedDisk S.first.closedDisk ▸ S.closed_union)
      (inter_comm S.second.closedDisk S.first.closedDisk ▸ S.closed_inter)
      S.second_component S.first_component (S.first_open_subset D P) hinside hi.nonempty⟩

/-- The `awaySide` of a true crosscut has nonempty interior. -/
theorem ClosedDiskCrosscutSides.awaySide_interior_nonempty
    {D : JordanDisk} {P Inner : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (hi : IsConnected Inner) (hs : Inner ⊆ D.closedDisk \ P) :
    (interior (awaySide D.closedDisk P Inner)).Nonempty := by
  have any_disk (B : JordanDisk) : (interior B.closedDisk).Nonempty :=
    B.openDisk_isConnected.nonempty.mono (interior_maximal
      (by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩) B.openDisk_isOpen)
  rcases S.awaySide_eq_either hi hs with ⟨_,he⟩ | ⟨_,he⟩
  · rw [he]
    exact any_disk S.second
  · rw [he]
    exact any_disk S.first

#print axioms JordanDisk.exists_closedCrosscutSides
#print axioms LocalDrawing.exists_drawn_closedCrosscutSides
#print axioms ClosedDiskCrosscutSides.awaySide_eq_either
#print axioms ClosedDiskCrosscutSides.awaySide_interior_nonempty
end Q23.Repair
