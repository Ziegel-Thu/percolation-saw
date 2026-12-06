import RepairSchoenfliesCrosscut
import Schoenflies.Inversion
import Schoenflies.JordanClosed

open Set
namespace Q23.Repair
open Schoenflies (inside outside IsArcBetween IsJordanCurve IsCutPair invert)
local notation "E" => Schoenflies.Plane
private noncomputable abbrev F := Q23.External.planeHomeomorph

private theorem JordanDisk.preimage_closed_eq_boundary_union_inside (D : JordanDisk) :
    F ⁻¹' D.closedDisk = (F ⁻¹' D.boundary) ∪ inside (F ⁻¹' D.boundary) := by
  have h : D.boundary ∪ D.openDisk = D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open,sdiff_union_self]
    exact union_eq_left.mpr (by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩)
  rw [D.schoenflies_inside_eq,← preimage_union,h]

private theorem invert_arc {a p q : E} {P : Set E}
    (hP : IsArcBetween P p q) (ha : a ∉ P) :
    IsArcBetween (invert a '' P) (invert a p) (invert a q) := by
  obtain ⟨f,hfc,hfi,hr,hp,hq⟩ := hP
  have hm : MapsTo f unitInterval ({a}ᶜ : Set E) := by
    intro t ht hh
    have hfa : f t = a := mem_singleton_iff.mp hh
    apply ha
    rw [← hr,← hfa]
    exact mem_image_of_mem f ht
  refine ⟨invert a ∘ f, (Schoenflies.continuousOn_invert a).comp hfc hm,
    fun x hx y hy h => hfi hx hy (Schoenflies.invert_injective a h),?_,
    congrArg (invert a) hp,congrArg (invert a) hq⟩
  rw [Set.image_comp,hr]

/-- If the inversion center is outside a Jordan curve, its true bounded
interior is transported as a bounded interior. We build the image
parameterized disk; continuity only uses avoidance of the center. -/
private theorem invert_inside_of_center_outside {C : Set E} (hC : IsJordanCurve C)
    {a : E} (ha : a ∈ outside C) :
    invert a '' inside C = inside (invert a '' C) := by
  have hpre : IsJordanCurve (F ⁻¹' (F '' C)) := by rwa [F.injective.preimage_image]
  obtain ⟨D,hD⟩ := Q23.External.exists_repairJordanDisk hpre
  have hD' : F ⁻¹' D.boundary = C := by rw [hD,F.injective.preimage_image]
  have hDI : F ⁻¹' D.openDisk = inside C := by rw [← D.schoenflies_inside_eq,hD']
  have hDC : F ⁻¹' D.closedDisk = C ∪ inside C := by
    rw [D.preimage_closed_eq_boundary_union_inside,hD']
  have hs : Disjoint (outside C) (C ∪ inside C) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hz'.elim hz.1 (fun hzI => Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hzI hz)
  let g : unitClosedDisk → E := fun u => F.symm (D.map u)
  have hg : Continuous g := F.symm.continuous.comp D.continuous
  have hm : MapsTo g univ ({a}ᶜ : Set E) := by
    intro u _ hu
    have hga : g u = a := mem_singleton_iff.mp hu
    have hw : g u ∈ F ⁻¹' D.closedDisk := by
      change F (F.symm (D.map u)) ∈ D.closedDisk
      rw [F.apply_symm_apply]
      exact ⟨u,rfl⟩
    rw [hga,hDC] at hw
    exact Set.disjoint_left.mp hs ha hw
  let f : unitClosedDisk → Plane := F ∘ invert a ∘ g
  let B : JordanDisk := ⟨f,F.continuous.comp (continuousOn_univ.mp
    ((Schoenflies.continuousOn_invert a).comp hg.continuousOn hm)),
    F.injective.comp ((Schoenflies.invert_injective a).comp (F.symm.injective.comp D.injective))⟩
  have htransport (S : Set unitClosedDisk) :
      F ⁻¹' (f '' S) = invert a '' (F ⁻¹' (D.map '' S)) := by
    ext z
    constructor
    · rintro ⟨u,hu,he⟩
      refine ⟨g u,⟨u,hu,?_⟩,F.injective he⟩
      change D.map u = F (F.symm (D.map u))
      rw [F.apply_symm_apply]
    · rintro ⟨w,⟨u,hu,huw⟩,rfl⟩
      have hwu : g u = w := by
        change F.symm (D.map u) = w
        rw [huw,F.symm_apply_apply]
      refine ⟨u,hu,?_⟩
      change F (invert a (g u)) = F (invert a w)
      rw [hwu]
  have hBb : F ⁻¹' B.boundary = invert a '' C := by
    rw [← hD']
    exact htransport _
  have hBo : F ⁻¹' B.openDisk = invert a '' inside C := by
    rw [← hDI]
    exact htransport _
  rw [← hBo,← B.schoenflies_inside_eq,hBb]

/-- An exterior semicord cuts off a genuine bounded ear. The entire ear
and the base together have exactly the outer boundary made from the
semicord and the other boundary arc of the base. -/
structure ExteriorEar (C P : Set E) (p q : E) where
  baseArc : Set E
  outerArc : Set E
  base_arc : IsArcBetween baseArc p q
  outer_arc : IsArcBetween outerArc p q
  arc_union : baseArc ∪ outerArc = C
  arc_inter : baseArc ∩ outerArc = {p,q}
  ear_jordan : IsJordanCurve (baseArc ∪ P)
  union_jordan : IsJordanCurve (outerArc ∪ P)
  closed_union : (C ∪ inside C) ∪ ((baseArc ∪ P) ∪ inside (baseArc ∪ P)) =
    (outerArc ∪ P) ∪ inside (outerArc ∪ P)
  closed_inter : (C ∪ inside C) ∩ ((baseArc ∪ P) ∪ inside (baseArc ∪ P)) = baseArc
  open_disjoint : Disjoint (inside C) (inside (baseArc ∪ P))
  exposed : (outerArc ∪ P) ∩ ((baseArc ∪ P) ∪ inside (baseArc ∪ P)) = P

private theorem inv_closed_of_inside {J : Set E} (hJ : IsJordanCurve J)
    {a : E} (ha : a ∈ inside J) :
    invert a '' (inside J \ {a})ᶜ = (invert a '' J) ∪ inside (invert a '' J) := by
  rw [image_compl_eq (Schoenflies.invert_involutive a).bijective,
    Schoenflies.invert_image_inside_diff (fun _ => Schoenflies.arc_complement) hJ ha]
  ext z
  constructor
  · intro hz
    by_cases h : z ∈ invert a '' J
    · exact Or.inl h
    · exact Or.inr ((Schoenflies.inside_union_outside (invert a '' J) ▸ h :
          z ∈ inside (invert a '' J) ∪ outside (invert a '' J)).resolve_right hz)
  · rintro (h | h)
    · exact fun ho => ho.1 h
    · exact fun ho => Set.disjoint_left.mp Schoenflies.disjoint_inside_outside h ho

private theorem exterior_ear_from_ordered_cut {C P : Set E} {a p q : E}
    (hC : IsJordanCurve C)
    (aNotP : a ∉ invert a '' P)
    (ha : a ∈ inside (invert a '' C))
    {A₁ A₂ : Set E}
    (hCut : IsCutPair (invert a '' C) (invert a p) (invert a q) A₁ A₂)
    (hP : IsArcBetween (invert a '' P) (invert a p) (invert a q))
    (hproper : (invert a '' P) \ {invert a p,invert a q} ⊆ inside (invert a '' C))
    (ha₁ : a ∈ inside (A₁ ∪ invert a '' P))
    (hcover : inside (invert a '' C) \ (invert a '' P) =
      inside (A₁ ∪ invert a '' P) ∪ inside (A₂ ∪ invert a '' P))
    (hdis : Disjoint (inside (A₁ ∪ invert a '' P)) (inside (A₂ ∪ invert a '' P))) :
    Nonempty (ExteriorEar C P p q) := by
  let Q := invert a '' P
  let C' := invert a '' C
  let J₁ := A₁ ∪ Q
  let J₂ := A₂ ∪ Q
  let V₁ := inside J₁
  let V₂ := inside J₂
  have hC' := hC.invert_image (by
    intro h
    exact ha.1 ⟨a,h,Schoenflies.invert_center a⟩)
  have hs₁ : A₁ ⊆ C' := hCut.fst_subset
  have hs₂ : A₂ ⊆ C' := hCut.snd_subset
  have hV₁ : V₁ ⊆ inside C' \ Q := by rw [hcover]; exact subset_union_left
  have hV₂ : V₂ ⊆ inside C' \ Q := by rw [hcover]; exact subset_union_right
  have hpQ (z : E) (hz : z ∈ Q) : z ∈ inside C' ∨ z = invert a p ∨ z = invert a q := by
    by_cases h : z ∈ ({invert a p,invert a q} : Set E)
    · exact Or.inr h
    · exact Or.inl (hproper ⟨hz,h⟩)
  have hcJ (X : Set E) (hX : IsArcBetween X (invert a p) (invert a q)) (hXC : X ⊆ C') :
      IsJordanCurve (X ∪ Q) := by
    refine Schoenflies.isJordanCurve_union hX hP ?_
    intro z hz hq
    exact (hpQ z hq).resolve_left (fun h => h.1 (hXC hz))
  have hJ₁ : IsJordanCurve J₁ := hcJ A₁ hCut.fst hs₁
  have hJ₂ : IsJordanCurve J₂ := hcJ A₂ hCut.snd hs₂
  have haJ₁ : a ∉ J₁ := ha₁.1
  have haJ₂ : a ∉ J₂ := by
    rintro (h | h)
    · exact ha.1 (hs₂ h)
    · exact aNotP h
  have haOut : a ∈ outside J₂ := by
    have hAO : a ∈ inside J₂ ∪ outside J₂ := Schoenflies.inside_union_outside J₂ ▸ haJ₂
    exact hAO.resolve_left (fun h => Set.disjoint_left.mp hdis ha₁ h)
  have hInvV₂ : invert a '' V₂ = inside (invert a '' J₂) :=
    invert_inside_of_center_outside hJ₂ haOut
  have hAclosed : invert a '' (inside C' \ {a})ᶜ = C ∪ inside C := by
    rw [inv_closed_of_inside hC' ha,Schoenflies.invert_image_invert_image]
  have hUclosed : invert a '' (V₁ \ {a})ᶜ =
      (invert a '' J₁) ∪ inside (invert a '' J₁) := inv_closed_of_inside hJ₁ ha₁
  have hBclosed : invert a '' (J₂ ∪ V₂) =
      (invert a '' J₂) ∪ inside (invert a '' J₂) := by rw [image_union,hInvV₂]
  have hInvJ₁ : invert a '' J₁ = (invert a '' A₁) ∪ P := by
    unfold J₁ Q
    rw [image_union,Schoenflies.invert_image_invert_image]
  have hInvJ₂ : invert a '' J₂ = (invert a '' A₂) ∪ P := by
    unfold J₂ Q
    rw [image_union,Schoenflies.invert_image_invert_image]
  have hUnion : (inside C' \ {a})ᶜ ∪ (J₂ ∪ V₂) = (V₁ \ {a})ᶜ := by
    ext z
    constructor
    · rintro (hz | (hz | hz) | hz)
      · exact fun h => hz ⟨(hV₁ h.1).1,h.2⟩
      · exact fun h => (hV₁ h.1).1.1 (hs₂ hz)
      · exact fun h => (hV₁ h.1).2 hz
      · exact fun h => Set.disjoint_left.mp hdis h.1 hz
    · intro hz
      by_cases h : z ∈ inside C' \ {a}
      · right
        by_cases hq : z ∈ Q
        · exact Or.inl (Or.inr hq)
        · have hi : z ∈ V₁ ∪ V₂ := hcover ▸ ⟨h.1,hq⟩
          exact Or.inr (hi.resolve_left (fun hv => hz ⟨hv,h.2⟩))
      · exact Or.inl h
  have hInter : (inside C' \ {a})ᶜ ∩ (J₂ ∪ V₂) = A₂ := by
    ext z
    constructor
    · rintro ⟨hz,(ha₂ | hq) | hv⟩
      · exact ha₂
      · rcases hpQ z hq with hI | rfl | rfl
        · apply False.elim
          apply hz
          refine ⟨hI,?_⟩
          intro h
          have he : z = a := mem_singleton_iff.mp h
          subst z
          exact aNotP hq
        · exact hCut.snd.left_mem
        · exact hCut.snd.right_mem
      · exact False.elim (hz ⟨(hV₂ hv).1,fun h => Set.disjoint_left.mp hdis
          (mem_singleton_iff.mp h ▸ ha₁) hv⟩)
    · intro hz
      exact ⟨fun h => h.1.1 (hs₂ hz),Or.inl (Or.inl hz)⟩
  have hExp : J₁ ∩ (J₂ ∪ V₂) = Q := by
    ext z
    constructor
    · rintro ⟨(hz₁ | hz₁), (hz₂ | hz₂) | hv⟩
      · have h : z ∈ ({invert a p,invert a q} : Set E) := hCut.inter_eq ▸ ⟨hz₁,hz₂⟩
        rcases h with rfl | rfl
        · exact hP.left_mem
        · exact hP.right_mem
      · exact hz₂
      · exact False.elim ((hV₂ hv).1.1 (hs₁ hz₁))
      · exact hz₁
      · exact hz₁
      · exact hz₁
    · intro hz
      exact ⟨Or.inr hz,Or.inl (Or.inr hz)⟩
  refine ⟨⟨invert a '' A₂,invert a '' A₁,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [Schoenflies.invert_invert] using invert_arc hCut.snd (fun ha₂ => ha.1 (hs₂ ha₂))
  · simpa only [Schoenflies.invert_invert] using invert_arc hCut.fst (fun ha₁' => ha.1 (hs₁ ha₁'))
  · rw [← image_union,union_comm A₂ A₁,hCut.union_eq,Schoenflies.invert_image_invert_image]
  · rw [← image_inter (Schoenflies.invert_injective a),inter_comm A₂ A₁,hCut.inter_eq,
      image_insert_eq,image_singleton,Schoenflies.invert_invert,Schoenflies.invert_invert]
  · rw [← hInvJ₂]
    exact hJ₂.invert_image haJ₂
  · rw [← hInvJ₁]
    exact hJ₁.invert_image haJ₁
  · rw [← hInvJ₂,← hInvJ₁,← hBclosed,← hUclosed,← hAclosed,← image_union,hUnion]
  · rw [← hInvJ₂,← hBclosed,← hAclosed,← image_inter (Schoenflies.invert_injective a),hInter]
  · rw [← hInvJ₂,← hInvV₂]
    apply Set.disjoint_left.mpr
    rintro z hz ⟨w,hw,rfl⟩
    have hwo : w ∈ inside C' \ {a} := ⟨(hV₂ hw).1,fun h =>
      Set.disjoint_left.mp hdis (mem_singleton_iff.mp h ▸ ha₁) hw⟩
    have hzw : invert a w ∈ invert a '' (inside C' \ {a}) := ⟨w,hwo,rfl⟩
    rw [Schoenflies.invert_image_inside_diff (fun _ => Schoenflies.arc_complement) hC' ha,
      Schoenflies.invert_image_invert_image] at hzw
    exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hz hzw
  · rw [← hInvJ₁,← hInvJ₂,← hBclosed,← image_inter (Schoenflies.invert_injective a),hExp,
      Schoenflies.invert_image_invert_image]

/-- Existence of an exterior ear for any genuine outside semicord; this
requires no polygonal drawing or auxiliary assumptions. -/
theorem exists_exterior_ear {C P : Set E} {p q : E}
    (hC : IsJordanCurve C) (hP : IsArcBetween P p q)
    (hp : p ∈ C) (hq : q ∈ C) (hne : p ≠ q)
    (hs : P \ {p,q} ⊆ outside C) : Nonempty (ExteriorEar C P p q) := by
  obtain ⟨a,ha⟩ := (Schoenflies.jordan_curve_theorem hC).isConnected_inside.nonempty
  have haP : a ∉ P := by
    intro h
    by_cases h' : a ∈ ({p,q} : Set E)
    · rcases h' with rfl | rfl
      · exact ha.1 hp
      · exact ha.1 hq
    · exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside ha (hs ⟨h,h'⟩)
  have hP' := invert_arc hP haP
  have hC' := hC.invert_image ha.1
  have ho := Schoenflies.invert_image_outside_union_singleton (fun _ => Schoenflies.arc_complement) hC ha
  have ha' : a ∈ inside (invert a '' C) := ho ▸ Or.inr rfl
  have haP' : a ∉ invert a '' P := Schoenflies.notMem_invert_image haP
  have hp' : invert a p ∈ invert a '' C := mem_image_of_mem _ hp
  have hq' : invert a q ∈ invert a '' C := mem_image_of_mem _ hq
  obtain ⟨A₁,A₂,hA₁,hA₂,hcov,hint⟩ :=
    hC'.two_arcs hp' hq' (fun h => hne (Schoenflies.invert_injective a h))
  have hCut : IsCutPair (invert a '' C) (invert a p) (invert a q) A₁ A₂ := ⟨hA₁,hA₂,hcov,hint⟩
  have hproper : (invert a '' P) \ {invert a p,invert a q} ⊆ inside (invert a '' C) := by
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    have hout : x ∈ outside C := hs ⟨hx,?_⟩
    · have h : invert a x ∈ invert a '' outside C := mem_image_of_mem _ hout
      exact ho ▸ Or.inl h
    · rintro (rfl | rfl)
      · exact hn (Or.inl rfl)
      · exact hn (Or.inr rfl)
  obtain ⟨hCover,hDis,_⟩ := schoenflies_crosscut_exact hC' hP' hp' hq' hproper hCut
  have hA : a ∈ inside (A₁ ∪ invert a '' P) ∪ inside (A₂ ∪ invert a '' P) :=
    hCover ▸ ⟨ha',haP'⟩
  rcases hA with hA | hA
  · exact exterior_ear_from_ordered_cut hC haP' ha' hCut hP' hproper hA hCover hDis
  · exact exterior_ear_from_ordered_cut hC haP' ha' hCut.symm hP' hproper hA
      (hCover.trans (union_comm _ _)) hDis.symm

/-- Physical Q23 form of an ear and its glued union, with exact underlying
closed sets and genuine parameterized disks. -/
structure JordanExteriorEar (D : JordanDisk) (P : Set Plane) (p q : Plane) where
  ear : JordanDisk
  glued : JordanDisk
  baseArc : Set Plane
  remainingArc : Set Plane
  base_arc : IsArcBetween (F ⁻¹' baseArc) (F.symm p) (F.symm q)
  remaining_arc : IsArcBetween (F ⁻¹' remainingArc) (F.symm p) (F.symm q)
  arc_union : baseArc ∪ remainingArc = D.boundary
  arc_inter : baseArc ∩ remainingArc = {p,q}
  ear_boundary : ear.boundary = baseArc ∪ P
  glued_boundary : glued.boundary = remainingArc ∪ P
  closed_union : D.closedDisk ∪ ear.closedDisk = glued.closedDisk
  closed_inter : D.closedDisk ∩ ear.closedDisk = baseArc
  open_disjoint : Disjoint D.openDisk ear.openDisk
  exposed : glued.boundary ∩ ear.closedDisk = P

/-- Realize the two disks of an exterior semicord directly in Q23's plane. -/
theorem JordanDisk.exists_physical_exterior_ear (D : JordanDisk) {P : Set Plane} {p q : Plane}
    (hP : IsArcBetween (F ⁻¹' P) (F.symm p) (F.symm q))
    (hp : p ∈ D.boundary) (hq : q ∈ D.boundary) (hne : p ≠ q)
    (houtside : P \ {p,q} ⊆ D.closedDiskᶜ) :
    Nonempty (JordanExteriorEar D P p q) := by
  let C := F ⁻¹' D.boundary
  let Q := F ⁻¹' P
  have hp' : F.symm p ∈ C := by
    change F (F.symm p) ∈ D.boundary
    rwa [F.apply_symm_apply]
  have hq' : F.symm q ∈ C := by
    change F (F.symm q) ∈ D.boundary
    rwa [F.apply_symm_apply]
  have hn' : F.symm p ≠ F.symm q := fun h => hne (F.symm.injective h)
  have ho' : Q \ {F.symm p,F.symm q} ⊆ outside C := by
    intro z hz
    change z ∈ outside (F ⁻¹' D.boundary)
    rw [D.schoenflies_outside_eq]
    apply houtside
    refine ⟨hz.1,?_⟩
    rintro (h | h)
    · exact hz.2 (Or.inl (F.injective (h.trans (F.apply_symm_apply _).symm)))
    · exact hz.2 (Or.inr (F.injective (h.trans (F.apply_symm_apply _).symm)))
  obtain ⟨R⟩ := exists_exterior_ear D.boundary_isJordanCurve hP hp' hq' hn' ho'
  let A := F '' R.baseArc
  let B := F '' R.outerArc
  have hA : F ⁻¹' A = R.baseArc := F.injective.preimage_image _
  have hB : F ⁻¹' B = R.outerArc := F.injective.preimage_image _
  have hEa : IsJordanCurve (F ⁻¹' (A ∪ P)) := by
    rw [preimage_union,hA]
    exact R.ear_jordan
  have hUa : IsJordanCurve (F ⁻¹' (B ∪ P)) := by
    rw [preimage_union,hB]
    exact R.union_jordan
  obtain ⟨E',hE⟩ := Q23.External.exists_repairJordanDisk hEa
  obtain ⟨U',hU⟩ := Q23.External.exists_repairJordanDisk hUa
  have hE' : F ⁻¹' E'.boundary = R.baseArc ∪ Q := by rw [hE,preimage_union,hA]
  have hU' : F ⁻¹' U'.boundary = R.outerArc ∪ Q := by rw [hU,preimage_union,hB]
  have hEc : F ⁻¹' E'.closedDisk = (R.baseArc ∪ Q) ∪ inside (R.baseArc ∪ Q) := by
    rw [E'.preimage_closed_eq_boundary_union_inside,hE']
  have hUc : F ⁻¹' U'.closedDisk = (R.outerArc ∪ Q) ∪ inside (R.outerArc ∪ Q) := by
    rw [U'.preimage_closed_eq_boundary_union_inside,hU']
  refine ⟨⟨E',U',A,B,?_,?_,?_,?_,hE,hU,?_,?_,?_,?_⟩⟩
  · rw [hA]
    exact R.base_arc
  · rw [hB]
    exact R.outer_arc
  · apply F.surjective.preimage_injective
    rw [preimage_union,hA,hB]
    exact R.arc_union
  · change F '' R.baseArc ∩ F '' R.outerArc = _
    rw [← image_inter F.injective,R.arc_inter,image_insert_eq,image_singleton,
      F.apply_symm_apply,F.apply_symm_apply]
  · apply F.surjective.preimage_injective
    rw [preimage_union,D.preimage_closed_eq_boundary_union_inside,hEc,hUc]
    exact R.closed_union
  · apply F.surjective.preimage_injective
    rw [preimage_inter,D.preimage_closed_eq_boundary_union_inside,hEc,hA]
    exact R.closed_inter
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    have hd := R.open_disjoint
    change Disjoint (inside (F ⁻¹' D.boundary)) (inside (R.baseArc ∪ Q)) at hd
    rw [D.schoenflies_inside_eq,← hE',E'.schoenflies_inside_eq] at hd
    have h₁ : F.symm z ∈ F ⁻¹' D.openDisk := by
      change F (F.symm z) ∈ D.openDisk
      rwa [F.apply_symm_apply]
    have h₂ : F.symm z ∈ F ⁻¹' E'.openDisk := by
      change F (F.symm z) ∈ E'.openDisk
      rwa [F.apply_symm_apply]
    exact Set.disjoint_left.mp hd h₁ h₂
  · apply F.surjective.preimage_injective
    rw [preimage_inter,hU',hEc]
    exact R.exposed

#print axioms invert_inside_of_center_outside
#print axioms exists_exterior_ear
#print axioms JordanDisk.exists_physical_exterior_ear
end Q23.Repair
