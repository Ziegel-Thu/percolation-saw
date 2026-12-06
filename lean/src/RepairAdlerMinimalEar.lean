import RepairAdlerExteriorEar
import RepairTightenChord
import Mathlib.Order.Preorder.Finite

open Set
namespace Q23.Repair

private noncomputable abbrev F := Q23.External.planeHomeomorph

/-- An exterior simple arc with its ends on the disk has connected strict
exterior trace, whose closure contains the whole original arc. -/
theorem exterior_semicord_open_connected_closure (D : JordanDisk)
    {P : Set Plane} {p q : Plane}
    (hP : Schoenflies.IsArcBetween (F ⁻¹' P) (F.symm p) (F.symm q))
    (hp : p ∈ D.boundary) (hq : q ∈ D.boundary) (hs : P \ {p,q} ⊆ D.closedDiskᶜ) :
    IsConnected (P \ D.closedDisk) ∧ P ⊆ closure (P \ D.closedDisk) := by
  have hEnd (z : Plane) (hz : z ∈ D.boundary) : z ∈ D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open] at hz
    exact hz.1
  have heq : P \ D.closedDisk = P \ {p,q} := by
    ext z
    constructor
    · rintro ⟨hz,hn⟩
      refine ⟨hz,?_⟩
      rintro (rfl | rfl)
      · exact hn (hEnd _ hp)
      · exact hn (hEnd _ hq)
    · intro hz
      exact ⟨hz.1,hs hz⟩
  have hpair : F ⁻¹' ({p,q} : Set Plane) = {F.symm p,F.symm q} := by
    ext z
    change (F z = p ∨ F z = q) ↔ (z = F.symm p ∨ z = F.symm q)
    constructor
    · rintro (h|h)
      · exact Or.inl (F.injective (h.trans (F.apply_symm_apply _).symm))
      · exact Or.inr (F.injective (h.trans (F.apply_symm_apply _).symm))
    · rintro (rfl|rfl)
      · exact Or.inl (F.apply_symm_apply _)
      · exact Or.inr (F.apply_symm_apply _)
  have hp_diff : F ⁻¹' (P \ D.closedDisk) =
      (F ⁻¹' P) \ {F.symm p,F.symm q} := by rw [heq,preimage_sdiff,hpair]
  refine ⟨F.isConnected_preimage.mp (hp_diff.symm ▸ hP.isConnected_diff),?_⟩
  intro z hz
  by_cases h : z ∈ ({p,q} : Set Plane)
  · have left : F.symm p ∈ closure (F ⁻¹' (P \ D.closedDisk)) :=
      hp_diff.symm ▸ hP.left_mem_closure_diff
    have right : F.symm q ∈ closure (F ⁻¹' (P \ D.closedDisk)) :=
      hp_diff.symm ▸ hP.right_mem_closure_diff
    rw [← F.preimage_closure] at left right
    rcases h with rfl | rfl
    · change F (F.symm _) ∈ closure (P \ D.closedDisk) at left
      rwa [F.apply_symm_apply] at left
    · change F (F.symm _) ∈ closure (P \ D.closedDisk) at right
      rwa [F.apply_symm_apply] at right
  · exact subset_closure (heq.symm ▸ ⟨hz,h⟩)

/-- If the open part of another semicord enters an ear while missing its
exposed cut, its own true bounded ear is strictly smaller by inclusion. -/
theorem adler_ear_strictly_nested_of_trace_hit (D : JordanDisk)
    {P₁ P₂ : Set Plane} {a b c d : Plane}
    (R₁ : JordanExteriorEar D P₁ a b) (R₂ : JordanExteriorEar D P₂ c d)
    (hconn : IsPreconnected (P₂ \ D.closedDisk))
    (hclosure : P₂ ⊆ closure (P₂ \ D.closedDisk))
    (havoid : Disjoint (P₂ \ D.closedDisk) P₁)
    (hhit : ((P₂ \ D.closedDisk) ∩ R₁.ear.openDisk).Nonempty) :
    R₂.ear.closedDisk ⊂ R₁.ear.closedDisk := by
  have hBase (X Y : Set Plane) (h : X ∪ Y = D.boundary) : X ⊆ D.closedDisk := by
    intro x hx
    have hb : x ∈ D.boundary := h ▸ Or.inl hx
    rw [D.boundary_eq_closed_sdiff_open] at hb
    exact hb.1
  have hBase₁ := hBase _ _ R₁.arc_union
  have hRem₂ := hBase _ _ ((union_comm _ _).trans R₂.arc_union)
  have hEarOpen₁ : R₁.ear.openDisk ⊆ R₁.glued.closedDisk := by
    rw [← R₁.closed_union]
    rintro _ ⟨u,_,rfl⟩
    exact Or.inr ⟨u,rfl⟩
  have hR₂cov : (P₂ \ D.closedDisk) ⊆ R₁.ear.openDisk ∪ R₁.glued.closedDiskᶜ := by
    intro x hx
    by_cases h : x ∈ R₁.glued.closedDisk
    · left
      have hB : x ∈ R₁.ear.closedDisk :=
        (show x ∈ D.closedDisk ∪ R₁.ear.closedDisk from R₁.closed_union.symm ▸ h).resolve_left hx.2
      by_contra ho
      have hB' : x ∈ R₁.ear.boundary := by
        rw [R₁.ear.boundary_eq_closed_sdiff_open]
        exact ⟨hB,ho⟩
      rw [R₁.ear_boundary] at hB'
      exact hB'.elim (fun h' => hx.2 (hBase₁ h')) (Set.disjoint_left.mp havoid hx)
    · exact Or.inr h
  have hR₂ : (P₂ \ D.closedDisk) ⊆ R₁.ear.openDisk :=
    hconn.subset_left_of_subset_union R₁.ear.openDisk_isOpen
      R₁.glued.closedDisk_isClosed.isOpen_compl
      (disjoint_left.mpr (fun _ hx hn => hn (hEarOpen₁ hx))) hR₂cov hhit
  have hP₂B₁ : P₂ ⊆ R₁.ear.closedDisk := by
    exact hclosure.trans ((closure_mono hR₂).trans (le_of_eq R₁.ear.closure_openDisk))
  have hU₂U₁ : R₂.glued.closedDisk ⊆ R₁.glued.closedDisk := by
    apply JordanDisk.closedDisk_subset_of_boundary_subset
    rw [R₂.glued_boundary,← R₁.closed_union]
    exact union_subset (hRem₂.trans subset_union_left) (hP₂B₁.trans subset_union_right)
  have hAvoidD : Disjoint R₂.ear.openDisk D.closedDisk := by
    apply Set.disjoint_left.mpr
    intro z hE hD
    rw [← D.closure_openDisk,mem_closure_iff_nhds] at hD
    obtain ⟨w,hwE,hwD⟩ := hD R₂.ear.openDisk (R₂.ear.openDisk_isOpen.mem_nhds hE)
    exact Set.disjoint_left.mp R₂.open_disjoint hwD hwE
  have hR₂o : R₂.ear.openDisk ⊆ R₁.ear.closedDisk := by
    intro z hz
    have hzu : z ∈ R₂.glued.closedDisk := by
      rw [← R₂.closed_union]
      right
      obtain ⟨u,_,rfl⟩ := hz
      exact ⟨u,rfl⟩
    have hz₁ := hU₂U₁ hzu
    rw [← R₁.closed_union] at hz₁
    exact hz₁.resolve_left (Set.disjoint_left.mp hAvoidD hz)
  have hIncl : R₂.ear.closedDisk ⊆ R₁.ear.closedDisk := by
    rw [← R₂.ear.closure_openDisk]
    exact closure_minimal hR₂o R₁.ear.closedDisk_isClosed
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨hIncl,?_⟩
  intro he
  have hOpen : R₂.ear.openDisk = R₁.ear.openDisk := by
    rw [← R₂.ear.interior_closedDisk_eq_openDisk,← R₁.ear.interior_closedDisk_eq_openDisk,he]
  obtain ⟨z,hzP,hzB₁⟩ := hhit
  have hB₂ : z ∈ R₂.ear.boundary := by
    rw [R₂.ear_boundary]
    exact Or.inr hzP.1
  rw [R₂.ear.boundary_eq_closed_sdiff_open,hOpen] at hB₂
  exact hB₂.2 hzB₁

/-- Among a nonempty finite family of exterior semicords with disjoint
strict exterior parts, there is a genuine ear whose open disk meets no
strict exterior part of any family member. This is the minimal-ear
substitute for invoking a simplicial face in a weak dual. -/
theorem exists_adler_minimal_exterior_ear {ι : Type*} [Finite ι] [Nonempty ι]
    (D : JordanDisk) (P : ι → Set Plane) (p q : ι → Plane)
    (hP : ∀ i, Schoenflies.IsArcBetween (F ⁻¹' P i) (F.symm (p i)) (F.symm (q i)))
    (hp : ∀ i, p i ∈ D.boundary) (hq : ∀ i, q i ∈ D.boundary) (hne : ∀ i, p i ≠ q i)
    (hOut : ∀ i, P i \ {p i,q i} ⊆ D.closedDiskᶜ)
    (hDis : ∀ i j, i ≠ j → Disjoint (P i \ D.closedDisk) (P j \ D.closedDisk)) :
    ∃ i, ∃ R : JordanExteriorEar D (P i) (p i) (q i),
      ∀ j, Disjoint (P j \ D.closedDisk) R.ear.openDisk := by
  classical
  let R (i : ι) := Classical.choice (D.exists_physical_exterior_ear (hP i) (hp i) (hq i) (hne i) (hOut i))
  let X : Set (Set Plane) := range (fun i => (R i).ear.closedDisk)
  have hX : X.Finite := finite_range _
  obtain ⟨Y,hY⟩ := hX.exists_minimal (range_nonempty _)
  obtain ⟨i,hi⟩ := hY.prop
  refine ⟨i,R i,?_⟩
  intro j
  apply Set.disjoint_iff_inter_eq_empty.mpr
  by_contra! hHit
  by_cases hji : j = i
  · subst j
    obtain ⟨z,hzP,hzR⟩ := hHit
    have hzB : z ∈ (R i).ear.boundary := by
      rw [(R i).ear_boundary]
      exact Or.inr hzP.1
    rw [(R i).ear.boundary_eq_closed_sdiff_open] at hzB
    exact hzB.2 hzR
  · have hAvoid : Disjoint (P j \ D.closedDisk) (P i) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      exact Set.disjoint_left.mp (hDis j i hji) hz ⟨hz',hz.2⟩
    obtain ⟨hconn,hclosure⟩ := exterior_semicord_open_connected_closure D
      (hP j) (hp j) (hq j) (hOut j)
    have hs := adler_ear_strictly_nested_of_trace_hit D (R i) (R j)
      hconn.isPreconnected hclosure hAvoid hHit
    exact hY.not_lt ⟨j,rfl⟩ (hi ▸ hs)

/-- The glued ear stays in any outer disk containing both the base disk
and the actual exterior semicord. -/
theorem JordanExteriorEar.glued_subset_of_trace_subset {D : JordanDisk}
    {P : Set Plane} {p q : Plane} (R : JordanExteriorEar D P p q) (O : JordanDisk)
    (hD : D.closedDisk ⊆ O.closedDisk) (hP : P ⊆ O.closedDisk) :
    R.glued.closedDisk ⊆ O.closedDisk := by
  apply JordanDisk.closedDisk_subset_of_boundary_subset
  rw [R.glued_boundary]
  refine union_subset ?_ hP
  intro z hz
  have hb : z ∈ D.boundary := R.arc_union ▸ Or.inr hz
  rw [D.boundary_eq_closed_sdiff_open] at hb
  exact hD hb.1

/-- Strict enclosure of the base and semicord implies strict enclosure
of the glued ear, as used within the offending higher-level chord. -/
theorem JordanExteriorEar.glued_strict_inside_of_trace_subset {D : JordanDisk}
    {P : Set Plane} {p q : Plane} (R : JordanExteriorEar D P p q) (O : JordanDisk)
    (hD : D.closedDisk ⊆ O.openDisk) (hP : P ⊆ O.openDisk) :
    R.glued.closedDisk ⊆ O.openDisk := by
  have hOc : O.openDisk ⊆ O.closedDisk := by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩
  have hIncl := R.glued_subset_of_trace_subset O (hD.trans hOc) (hP.trans hOc)
  have hIncl' : R.glued.openDisk ⊆ O.openDisk := by
    rw [← R.glued.interior_closedDisk_eq_openDisk,← O.interior_closedDisk_eq_openDisk]
    exact interior_mono hIncl
  intro z hz
  by_cases ho : z ∈ R.glued.openDisk
  · exact hIncl' ho
  · have hb : z ∈ R.glued.boundary := by rw [R.glued.boundary_eq_closed_sdiff_open]; exact ⟨hz,ho⟩
    rw [R.glued_boundary] at hb
    rcases hb with h | h
    · have hD' : z ∈ D.boundary := R.arc_union ▸ Or.inr h
      rw [D.boundary_eq_closed_sdiff_open] at hD'
      exact hD hD'.1
    · exact hP h

/-- Native Q23 simple paths can be passed to the Jordan arc API without
postulating arc realizability. -/
theorem Path.q23_schoenflies_isArcBetween {p q : Plane} (f : Path p q)
    (hf : Function.Injective f) :
    Schoenflies.IsArcBetween (F ⁻¹' range f) (F.symm p) (F.symm q) := by
  let proj := Set.projIcc (0 : ℝ) 1 (by norm_num)
  let g := F.symm ∘ f ∘ proj
  refine ⟨g,(F.symm.continuous.comp (f.continuous.comp continuous_projIcc)).continuousOn,
    ?_,?_,?_,?_⟩
  · intro x hx y hy h
    have hh := hf (F.symm.injective h)
    change proj x = proj y at hh
    exact congrArg Subtype.val ((Set.projIcc_of_mem _ hx).symm.trans
      (hh.trans (Set.projIcc_of_mem _ hy)))
  · ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      change F (F.symm (f (proj t))) ∈ range f
      rw [F.apply_symm_apply]
      exact ⟨proj t,rfl⟩
    · intro hw
      obtain ⟨t,ht⟩ : F w ∈ range f := hw
      refine ⟨t.val,t.property,?_⟩
      change F.symm (f (Set.projIcc _ _ _ t.val)) = w
      rw [Set.projIcc_of_mem _ t.property,ht,F.symm_apply_apply]
  · change F.symm (f (proj 0)) = _
    rw [show proj 0 = 0 from Subtype.ext (by simp [proj]),f.source]
  · change F.symm (f (proj 1)) = _
    rw [show proj 1 = 1 from Subtype.ext (by simp [proj]),f.target]

/-- The finite ear selection applied directly to a family of actual simple
paths, as obtained by clipping an original linkage segment into intervals. -/
theorem exists_adler_minimal_exterior_ear_for_paths {ι : Type*} [Finite ι] [Nonempty ι]
    (D : JordanDisk) (p q : ι → Plane) (f : ∀ i, Path (p i) (q i))
    (hf : ∀ i, Function.Injective (f i))
    (hp : ∀ i, p i ∈ D.boundary) (hq : ∀ i, q i ∈ D.boundary)
    (hOut : ∀ i, range (f i) \ {p i,q i} ⊆ D.closedDiskᶜ)
    (hDis : ∀ i j, i ≠ j →
      Disjoint (range (f i) \ D.closedDisk) (range (f j) \ D.closedDisk)) :
    ∃ i, ∃ R : JordanExteriorEar D (range (f i)) (p i) (q i),
      ∀ j, Disjoint (range (f j) \ D.closedDisk) R.ear.openDisk := by
  refine exists_adler_minimal_exterior_ear D (fun i => range (f i)) p q
    (fun i => Path.q23_schoenflies_isArcBetween (f i) (hf i))
    hp hq ?_ hOut hDis
  intro i h
  have hh : f i 0 = f i 1 := (f i).source.trans (h.trans (f i).target.symm)
  have hi := congrArg Subtype.val (hf i hh)
  change (0:ℝ) = 1 at hi
  norm_num at hi

#print axioms exterior_semicord_open_connected_closure
#print axioms adler_ear_strictly_nested_of_trace_hit
#print axioms exists_adler_minimal_exterior_ear
#print axioms JordanExteriorEar.glued_strict_inside_of_trace_subset
#print axioms exists_adler_minimal_exterior_ear_for_paths
end Q23.Repair
