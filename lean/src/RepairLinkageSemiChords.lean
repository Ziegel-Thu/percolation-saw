import RepairAdlerCaseBExit
import RepairAdlerMinimalEar

open Set
namespace Q23.Repair

/-- Actual internally bounded semicords of one parameterized disk segment.
The two anchors are original base boundary points, and the whole strict
open parameter interval is exterior to the base closed disk. -/
def LinkageInternalSemichord {x y : Plane} (A : JordanDisk) (f : Path x y) :=
  { ab : UnitInterval × UnitInterval //
    ab.1 < ab.2 ∧ f ab.1 ∈ A.boundary ∧ f ab.2 ∈ A.boundary ∧
      ∀ t ∈ Ioo ab.1 ab.2, f t ∉ A.closedDisk }

namespace LinkageInternalSemichord

variable {x y : Plane} {A : JordanDisk} {f : Path x y}

def source (g : LinkageInternalSemichord A f) : UnitInterval := g.val.1
def target (g : LinkageInternalSemichord A f) : UnitInterval := g.val.2

theorem source_lt_target (g : LinkageInternalSemichord A f) : g.source < g.target := g.property.1
theorem source_mem (g : LinkageInternalSemichord A f) : f g.source ∈ A.boundary := g.property.2.1
theorem target_mem (g : LinkageInternalSemichord A f) : f g.target ∈ A.boundary := g.property.2.2.1

def traceClosed (g : LinkageInternalSemichord A f) : Set Plane := f '' Icc g.source g.target
def traceOpen (g : LinkageInternalSemichord A f) : Set Plane := f '' Ioo g.source g.target

noncomputable def arc (g : LinkageInternalSemichord A f) : Path (f g.source) (f g.target) :=
  f.subpath g.source g.target

theorem arc_range (g : LinkageInternalSemichord A f) : range g.arc = g.traceClosed :=
  f.range_subpath_of_le g.source g.target g.source_lt_target.le

theorem arc_injective (g : LinkageInternalSemichord A f) (hf : Function.Injective f) :
    Function.Injective g.arc := by
  intro a b h
  change f (Icc.convexComb g.source g.target a) = f (Icc.convexComb g.source g.target b) at h
  have he := congrArg Subtype.val (hf h)
  change (1 - a.val) * g.source.val + a.val * g.target.val =
    (1 - b.val) * g.source.val + b.val * g.target.val at he
  have hp : 0 < g.target.val - g.source.val := sub_pos.mpr g.source_lt_target
  have hm : (a.val - b.val) * (g.target.val - g.source.val) = 0 := by linarith only [he]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hp.ne'))

theorem finite_of_contacts (hf : Function.Injective f) (hfin : (range f ∩ A.boundary).Finite) :
    Finite (LinkageInternalSemichord A f) := by
  have hpre : (f ⁻¹' (range f ∩ A.boundary)).Finite := hfin.preimage hf.injOn
  have hsub : {ab : UnitInterval × UnitInterval |
      ab.1 < ab.2 ∧ f ab.1 ∈ A.boundary ∧ f ab.2 ∈ A.boundary ∧
        ∀ t ∈ Ioo ab.1 ab.2, f t ∉ A.closedDisk} ⊆
      (f ⁻¹' (range f ∩ A.boundary)).prod (f ⁻¹' (range f ∩ A.boundary)) := by
    rintro ⟨a,b⟩ h
    exact ⟨⟨⟨a,rfl⟩,h.2.1⟩,⟨⟨b,rfl⟩,h.2.2.1⟩⟩
  exact (hpre.prod hpre).subset hsub

theorem traceOpen_eq_sdiff_closedDisk (g : LinkageInternalSemichord A f) : g.traceOpen = g.traceClosed \ A.closedDisk := by
  have hp (z : Plane) (hz : z ∈ A.boundary) : z ∈ A.closedDisk := by
    rw [A.boundary_eq_closed_sdiff_open] at hz
    exact hz.1
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,Ioo_subset_Icc_self ht,rfl⟩,g.property.2.2.2 t ht⟩
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,⟨?_,?_⟩,rfl⟩
    · apply lt_of_le_of_ne ht.1
      intro h
      exact hn (h ▸ hp _ g.source_mem)
    · apply lt_of_le_of_ne ht.2
      intro h
      exact hn (h.symm ▸ hp _ g.target_mem)

theorem traceClosed_sdiff_endpoints_exterior (g : LinkageInternalSemichord A f) :
    g.traceClosed \ {f g.source,f g.target} ⊆ A.closedDiskᶜ := by
  rintro _ ⟨⟨t,ht,rfl⟩,hn⟩
  apply g.property.2.2.2
  refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
  · intro h
    exact hn (Or.inl (congrArg f h.symm))
  · intro h
    exact hn (Or.inr (congrArg f h))

theorem component_eq (g : LinkageInternalSemichord A f) (hf : Function.Injective f)
    {t : UnitInterval} (ht : t ∈ Ioo g.source g.target) :
    connectedComponentIn (range f \ A.closedDisk) (f t) = g.traceOpen := by
  have h₁ : f g.source ∉ range f \ A.closedDisk := by
    have hs := g.source_mem
    rw [A.boundary_eq_closed_sdiff_open] at hs
    exact fun h => h.2 hs.1
  have h₂ : f g.target ∉ range f \ A.closedDisk := by
    have hs := g.target_mem
    rw [A.boundary_eq_closed_sdiff_open] at hs
    exact fun h => h.2 hs.1
  have ht' : f t ∈ range f \ A.closedDisk := ⟨⟨t,rfl⟩,g.property.2.2.2 t ht⟩
  refine Subset.antisymm
    (adler_component_between_missing_parameters f hf sdiff_subset ht.1 ht.2 h₁ h₂ ht') ?_
  have hc : IsPreconnected g.traceOpen := isPreconnected_Ioo.image _ f.continuous.continuousOn
  apply hc.subset_connectedComponentIn (mem_image_of_mem _ ht)
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨⟨u,rfl⟩,g.property.2.2.2 u hu⟩

theorem traceOpen_disjoint (g h : LinkageInternalSemichord A f) (hf : Function.Injective f)
    (hne : g ≠ h) : Disjoint g.traceOpen h.traceOpen := by
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
  obtain rfl := hf he
  have he := hf.image_injective ((g.component_eq hf ht).symm.trans (h.component_eq hf hu))
  have hes := congrArg closure he
  rw [closure_Ioo g.source_lt_target.ne,closure_Ioo h.source_lt_target.ne] at hes
  have hfirst : g.source = h.source := le_antisymm
    ((hes.symm ▸ left_mem_Icc.mpr h.source_lt_target.le :
      h.source ∈ Icc g.source g.target).1)
    ((hes ▸ left_mem_Icc.mpr g.source_lt_target.le :
      g.source ∈ Icc h.source h.target).1)
  have hlast : g.target = h.target := le_antisymm
    ((hes ▸ right_mem_Icc.mpr g.source_lt_target.le :
      g.target ∈ Icc h.source h.target).2)
    ((hes.symm ▸ right_mem_Icc.mpr h.source_lt_target.le :
      h.target ∈ Icc g.source g.target).2)
  exact hne (Subtype.ext (Prod.ext hfirst hlast))

end LinkageInternalSemichord

/-- Internal exterior components possess actual nearest base contacts, not
abstract endpoints: characterize the component by their strict interval. -/
theorem exists_indexed_internal_semichord {x y : Plane} (A : JordanDisk) (f : Path x y)
    (hf : Function.Injective f) {S : Set Plane}
    (hS : S ∈ components (range f \ A.closedDisk)) (hx : x ∉ S) (hy : y ∉ S) :
    ∃ g : LinkageInternalSemichord A f, g.traceOpen = S := by
  obtain ⟨_,⟨⟨t,rfl⟩,htA⟩,rfl⟩ := hS
  let O := range f \ A.closedDisk
  let K : Set UnitInterval := f ⁻¹' A.closedDisk
  have hK : IsClosed K := A.closedDisk_isClosed.preimage f.continuous
  have htS : f t ∈ O := ⟨⟨t,rfl⟩,htA⟩
  have hleft : (K ∩ Iic t).Nonempty := by
    by_contra! hn
    have hsub : f '' Icc 0 t ⊆ O := by
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨⟨u,rfl⟩,?_⟩
      intro hu'
      have hh : u ∈ K ∩ Iic t := ⟨hu',hu.2⟩
      rwa [hn] at hh
    have htc : (f '' Icc 0 t).Nonempty := ⟨f t,mem_image_of_mem _ ⟨t.property.1,le_rfl⟩⟩
    have hcon : IsPreconnected (f '' Icc 0 t) := isPreconnected_Icc.image _ f.continuous.continuousOn
    have hc := hcon.subset_connectedComponentIn (mem_image_of_mem f ⟨t.property.1,le_rfl⟩) hsub
    exact hx (hc ⟨0,⟨le_rfl,t.property.1⟩,f.source⟩)
  have hright : (K ∩ Ici t).Nonempty := by
    by_contra! hn
    have hsub : f '' Icc t 1 ⊆ O := by
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨⟨u,rfl⟩,?_⟩
      intro hu'
      have hh : u ∈ K ∩ Ici t := ⟨hu',hu.1⟩
      rwa [hn] at hh
    have hcon : IsPreconnected (f '' Icc t 1) := isPreconnected_Icc.image _ f.continuous.continuousOn
    have hc := hcon.subset_connectedComponentIn (mem_image_of_mem f ⟨le_rfl,t.property.2⟩) hsub
    exact hy (hc ⟨1,⟨t.property.2,le_rfl⟩,f.target⟩)
  have hCL : IsCompact (K ∩ Iic t) := (hK.inter isClosed_Iic).isCompact
  have hCR : IsCompact (K ∩ Ici t) := (hK.inter isClosed_Ici).isCompact
  obtain ⟨a,ha,hamax⟩ := hCL.exists_isGreatest hleft
  obtain ⟨b,hb,hbmin⟩ := hCR.exists_isLeast hright
  have hat : a < t := lt_of_le_of_ne ha.2 (fun h => htA (h ▸ ha.1))
  have htb : t < b := lt_of_le_of_ne hb.2 (fun h => htA (h.symm ▸ hb.1))
  have hou : ∀ s ∈ Ioo a b, f s ∉ A.closedDisk := by
    intro u hu h
    rcases le_total u t with hul | hur
    · exact (not_le_of_gt hu.1) (hamax ⟨h,hul⟩)
    · exact (not_le_of_gt hu.2) (hbmin ⟨h,hur⟩)
  have hco : Icc a b ⊆ f ⁻¹' A.openDiskᶜ := by
    rw [← closure_Ioo (hat.trans htb).ne]
    apply closure_minimal _ (A.openDisk_isOpen.isClosed_compl.preimage f.continuous)
    intro u hu hu'
    obtain ⟨r,_,hr⟩ := hu'
    exact hou u hu ⟨r,hr⟩
  have haB : f a ∈ A.boundary := by
    rw [A.boundary_eq_closed_sdiff_open]
    exact ⟨ha.1,hco (left_mem_Icc.mpr (hat.trans htb).le)⟩
  have hbB : f b ∈ A.boundary := by
    rw [A.boundary_eq_closed_sdiff_open]
    exact ⟨hb.1,hco (right_mem_Icc.mpr (hat.trans htb).le)⟩
  let g : LinkageInternalSemichord A f := ⟨(a,b),hat.trans htb,haB,hbB,hou⟩
  exact ⟨g,(g.component_eq hf ⟨hat,htb⟩).symm⟩

/-- The minimal ear of all actual internal exterior components, with
the face-exclusion output required directly by the Case B adapter. -/
theorem exists_minimal_indexed_semichord_ear {x y : Plane} (A : JordanDisk) (f : Path x y)
    (hf : Function.Injective f) (hfin : (range f ∩ A.boundary).Finite)
    (hNonempty : Nonempty (LinkageInternalSemichord A f)) :
    ∃ g : LinkageInternalSemichord A f, ∃ R : JordanExteriorEar A
      g.traceClosed (f g.source) (f g.target),
      ∀ z ∈ range f \ A.closedDisk,
        connectedComponentIn (range f \ A.closedDisk) z ⊆ f '' Ioo 0 1 →
        Disjoint (connectedComponentIn (range f \ A.closedDisk) z) R.ear.openDisk := by
  letI : Finite (LinkageInternalSemichord A f) := LinkageInternalSemichord.finite_of_contacts hf hfin
  letI : Nonempty (LinkageInternalSemichord A f) := hNonempty
  have ho (i : LinkageInternalSemichord A f) :
      range i.arc \ {f i.source,f i.target} ⊆ A.closedDiskᶜ := by
    rw [i.arc_range]
    exact i.traceClosed_sdiff_endpoints_exterior
  have hd (i j : LinkageInternalSemichord A f) (hne : i ≠ j) :
      Disjoint (range i.arc \ A.closedDisk) (range j.arc \ A.closedDisk) := by
    rw [i.arc_range,j.arc_range,← i.traceOpen_eq_sdiff_closedDisk,← j.traceOpen_eq_sdiff_closedDisk]
    exact i.traceOpen_disjoint j hf hne
  obtain ⟨i,R,hR⟩ := exists_adler_minimal_exterior_ear_for_paths A
    (fun i : LinkageInternalSemichord A f => f i.source) (fun i => f i.target)
    (fun i => i.arc) (fun i => i.arc_injective hf) (fun i => i.source_mem)
    (fun i => i.target_mem) ho hd
  have hTrace : range i.arc = i.traceClosed := i.arc_range
  let R' : JordanExteriorEar A i.traceClosed (f i.source) (f i.target) := {
    ear := R.ear
    glued := R.glued
    baseArc := R.baseArc
    remainingArc := R.remainingArc
    base_arc := R.base_arc
    remaining_arc := R.remaining_arc
    arc_union := R.arc_union
    arc_inter := R.arc_inter
    ear_boundary := R.ear_boundary.trans (congrArg (fun X => R.baseArc ∪ X) hTrace)
    glued_boundary := R.glued_boundary.trans (congrArg (fun X => R.remainingArc ∪ X) hTrace)
    closed_union := R.closed_union
    closed_inter := R.closed_inter
    open_disjoint := R.open_disjoint
    exposed := R.exposed.trans hTrace }
  refine ⟨i,R',?_⟩
  intro z hz hsub
  have hS : connectedComponentIn (range f \ A.closedDisk) z ∈
      components (range f \ A.closedDisk) := ⟨z,hz,rfl⟩
  have hx : x ∉ connectedComponentIn (range f \ A.closedDisk) z := by
    intro h
    obtain ⟨t,ht,hEq⟩ := hsub h
    have ht0 := hf (hEq.trans f.source.symm)
    exact (lt_irrefl (0 : UnitInterval)) (ht0 ▸ ht.1)
  have hy : y ∉ connectedComponentIn (range f \ A.closedDisk) z := by
    intro h
    obtain ⟨t,ht,hEq⟩ := hsub h
    have ht1 := hf (hEq.trans f.target.symm)
    exact (lt_irrefl (1 : UnitInterval)) (ht1 ▸ ht.2)
  obtain ⟨j,hj⟩ := exists_indexed_internal_semichord A f hf hS hx hy
  have hdj := hR j
  rw [j.arc_range,← j.traceOpen_eq_sdiff_closedDisk,hj] at hdj
  exact hdj

#print axioms LinkageInternalSemichord.finite_of_contacts
#print axioms LinkageInternalSemichord.component_eq
#print axioms LinkageInternalSemichord.traceOpen_disjoint
#print axioms exists_indexed_internal_semichord
#print axioms exists_minimal_indexed_semichord_ear
end Q23.Repair
