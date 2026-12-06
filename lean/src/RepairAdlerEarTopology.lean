import RepairNormalizationBoundarySides
import RepairDrawnPathArc

open Set
namespace Q23.Repair

/-- A connected set joining the open union disk to its exterior must meet the
first open disk if it avoids the second disk's portion of the union boundary.
This is the separation step of Adler et al., Lemma 2. -/
theorem adler_ear_meets_first_open
    (A B U : JordanDisk) (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    (S : Set Plane) (hS : IsPreconnected S)
    (hin : (S ∩ U.openDisk).Nonempty) (hout : (S ∩ U.closedDiskᶜ).Nonempty)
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
    obtain ⟨z,hz,hzo⟩ := hout
    refine ⟨z,hz,?_⟩
    rintro ⟨u,_,rfl⟩
    exact hzo ⟨u,rfl⟩
  obtain ⟨z,hz,hzB,hzo⟩ := isPreconnected_closed_iff.mp hS B.closedDisk U.openDiskᶜ
    B.closedDisk_isClosed U.openDisk_isOpen.isClosed_compl hcover hSB hSo
  have hzbd : z ∈ U.boundary := by
    rw [U.boundary_eq_closed_sdiff_open]
    exact ⟨hBsub hzB,hzo⟩
  exact Set.disjoint_left.mp havoid hz ⟨hzbd,hzB⟩

/-- On an injectively parametrized arc, a connected component that contains
points before and after a specified parameter also contains its image.
In particular the two points cannot belong to the same component if the
middle image has been removed. -/
theorem adler_arc_component_ne_of_missing_middle {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) {S : Set Plane} (hS : S ⊆ range f)
    (a q b : UnitInterval) (haq : a.val ≤ q.val) (hqb : q.val ≤ b.val)
    (ha : f a ∈ S) (hb : f b ∈ S) (hq : f q ∉ S) :
    connectedComponentIn S (f a) ≠ connectedComponentIn S (f b) := by
  intro heq
  let V := connectedComponentIn S (f a)
  have hV : V ⊆ range f := (connectedComponentIn_subset _ _).trans hS
  have hVpre : IsPreconnected V := isPreconnected_connectedComponentIn
  have he : f '' (f ⁻¹' V) = V := image_preimage_eq_of_subset hV
  have hemb := (f.continuous.isClosedEmbedding hf).isEmbedding
  have hpre : IsPreconnected (f ⁻¹' V) :=
    hemb.isInducing.isPreconnected_image.mp (he.symm ▸ hVpre)
  have hra : a ∈ f ⁻¹' V := mem_connectedComponentIn ha
  have hrb : b ∈ f ⁻¹' V := by
    change f b ∈ connectedComponentIn S (f a)
    rw [heq]
    exact mem_connectedComponentIn hb
  have hreal : IsPreconnected (Subtype.val '' (f ⁻¹' V)) :=
    hpre.image _ continuous_subtype_val.continuousOn
  have hmid : q.val ∈ Subtype.val '' (f ⁻¹' V) :=
    hreal.Icc_subset ⟨a,hra,rfl⟩ ⟨b,hrb,rfl⟩ ⟨haq,hqb⟩
  obtain ⟨u,hu,huq⟩ := hmid
  have huq' : u = q := Subtype.ext huq
  subst u
  exact hq (connectedComponentIn_subset _ _ hu)

/-- Compose the two half-arc visits with the missing middle point. This is
the exact output of Adler Lemma 2 expressed by original geometric components. -/
theorem adler_two_components_of_half_visits {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (A : JordanDisk) (q : UnitInterval)
    (hq : f q ∉ A.openDisk)
    (hleft : ∃ a : UnitInterval, a.val ≤ q.val ∧ f a ∈ A.openDisk)
    (hright : ∃ b : UnitInterval, q.val ≤ b.val ∧ f b ∈ A.openDisk) :
    ∃ V W : Set Plane, V ∈ components (A.openDisk ∩ range f) ∧
      W ∈ components (A.openDisk ∩ range f) ∧ V ≠ W := by
  obtain ⟨a,haq,ha⟩ := hleft
  obtain ⟨b,hqb,hb⟩ := hright
  let S := A.openDisk ∩ range f
  have ha' : f a ∈ S := ⟨ha,a,rfl⟩
  have hb' : f b ∈ S := ⟨hb,b,rfl⟩
  exact ⟨connectedComponentIn S (f a),connectedComponentIn S (f b),
    ⟨f a,ha',rfl⟩,⟨f b,hb',rfl⟩,
    adler_arc_component_ne_of_missing_middle f hf inter_subset_right a q b haq hqb
      ha' hb' (fun h => hq h.1)⟩

/-- Adler et al., §3.2, Lemma 2. The original overlap condition asks
that the arc meet the trimmed common interface. Under avoidance of the
ear's outer arc, any point of the overlap met by the arc is automatically
an interior point of the union, so the statement can use the whole overlap. -/
theorem adler_ear_two_components {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (A B U : JordanDisk)
    (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    (hdis : Disjoint A.openDisk B.openDisk)
    (hx : x ∉ U.closedDisk) (hy : y ∉ U.closedDisk)
    (havoid : Disjoint (range f) (U.boundary ∩ B.closedDisk))
    (hcontact : (range f ∩ (A.closedDisk ∩ B.closedDisk)).Nonempty) :
    ∃ V W : Set Plane, V ∈ components (A.openDisk ∩ range f) ∧
      W ∈ components (A.openDisk ∩ range f) ∧ V ≠ W := by
  obtain ⟨_,⟨q,rfl⟩,ha,hb⟩ := hcontact
  have hclosed : f q ∈ U.closedDisk := hunion ▸ Or.inl ha
  have hqU : f q ∈ U.openDisk := by
    by_contra hn
    have hbd : f q ∈ U.boundary := by rw [U.boundary_eq_closed_sdiff_open]; exact ⟨hclosed,hn⟩
    exact Set.disjoint_left.mp havoid ⟨q,rfl⟩ ⟨hbd,hb⟩
  have hqA : f q ∉ A.openDisk := by
    intro hqA
    rw [← B.closure_openDisk,mem_closure_iff_nhds] at hb
    obtain ⟨z,hzA,hzB⟩ := hb A.openDisk (A.openDisk_isOpen.mem_nhds hqA)
    exact Set.disjoint_left.mp hdis hzA hzB
  let proj := Set.projIcc (0 : ℝ) 1 (by norm_num)
  let g := f ∘ proj
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have g_eq (u : UnitInterval) : g u.val = f u := by
    change f (Set.projIcc _ _ _ u.val) = f u
    rw [Set.projIcc_of_mem _ u.property]
  have g0 : g 0 = x := (g_eq 0).trans f.source
  have g1 : g 1 = y := (g_eq 1).trans f.target
  have visit (I : Set ℝ) (hI : I ⊆ Icc (0 : ℝ) 1) (hIc : IsPreconnected I)
      (hqI : q.val ∈ I) (heI : ∃ e ∈ I, g e ∉ U.closedDisk) :
      ∃ r ∈ I, g r ∈ A.openDisk := by
    have hr : g '' I ⊆ range f := by
      rintro _ ⟨r,_,rfl⟩
      exact ⟨proj r,rfl⟩
    obtain ⟨e,he,heout⟩ := heI
    have hreach := adler_ear_meets_first_open A B U hunion (g '' I)
      (hIc.image g hg.continuousOn) ⟨f q,⟨q.val,hqI,g_eq q⟩,hqU⟩
      ⟨g e,⟨e,he,rfl⟩,heout⟩ (havoid.mono_left hr)
    obtain ⟨_,⟨r,hr,rfl⟩,hro⟩ := hreach
    exact ⟨r,hr,hro⟩
  have hleft : ∃ a : UnitInterval, a.val ≤ q.val ∧ f a ∈ A.openDisk := by
    have hsub : Icc (0:ℝ) q.val ⊆ Icc 0 1 :=
      fun _ ht => ⟨ht.1,ht.2.trans q.property.2⟩
    obtain ⟨r,hr,hro⟩ := visit _ hsub isPreconnected_Icc ⟨q.property.1,le_rfl⟩
      ⟨0,⟨le_rfl,q.property.1⟩,by rwa [g0]⟩
    let a : UnitInterval := ⟨r,hsub hr⟩
    exact ⟨a,hr.2,(g_eq a) ▸ hro⟩
  have hright : ∃ b : UnitInterval, q.val ≤ b.val ∧ f b ∈ A.openDisk := by
    have hsub : Icc q.val (1:ℝ) ⊆ Icc 0 1 :=
      fun _ ht => ⟨q.property.1.trans ht.1,ht.2⟩
    obtain ⟨r,hr,hro⟩ := visit _ hsub isPreconnected_Icc ⟨le_rfl,q.property.2⟩
      ⟨1,⟨q.property.2,le_rfl⟩,by rwa [g1]⟩
    let b : UnitInterval := ⟨r,hsub hr⟩
    exact ⟨b,hr.1,(g_eq b) ▸ hro⟩
  exact adler_two_components_of_half_visits f hf A q hqA hleft hright

/-- Drawn-graph consumer form: the components are computed from the
actual path support, and there is no auxiliary curve in the conclusion. -/
theorem adler_drawn_path_ear_two_components {G : FiniteMultigraph}
    (d : LocalDrawing G) (p : GraphPath G) (hp : 0 < p.length) (hl : p.edgeSet ⊆ d.localEdges)
    (A B U : JordanDisk) (hunion : A.closedDisk ∪ B.closedDisk = U.closedDisk)
    (hdis : Disjoint A.openDisk B.openDisk)
    (hx : d.vertexPoint p.start ∉ U.closedDisk)
    (hy : d.vertexPoint p.finish ∉ U.closedDisk)
    (havoid : Disjoint (d.pathImage p) (U.boundary ∩ B.closedDisk))
    (hcontact : (d.pathImage p ∩ (A.closedDisk ∩ B.closedDisk)).Nonempty) :
    ∃ V W : Set Plane, V ∈ components (A.openDisk ∩ d.pathImage p) ∧
      W ∈ components (A.openDisk ∩ d.pathImage p) ∧ V ≠ W := by
  obtain ⟨f,hf,hfimg⟩ := d.drawn_path_arc p hp hl
  rw [← hfimg] at havoid hcontact ⊢
  exact adler_ear_two_components f hf A B U hunion hdis hx hy havoid hcontact

#print axioms adler_ear_meets_first_open
#print axioms adler_arc_component_ne_of_missing_middle
#print axioms adler_two_components_of_half_visits
#print axioms adler_ear_two_components
#print axioms adler_drawn_path_ear_two_components
end Q23.Repair
