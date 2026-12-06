import RepairLinkageClip
import RepairConvexPerChordContact
import RepairDrawnCycleJordan
import Schoenflies.MatchedArc

open Set
namespace Q23.Repair

private theorem arc_relative_interior_of_subset {A W : Set Schoenflies.Plane}
    {p q u v : Schoenflies.Plane}
    (hA : Schoenflies.IsArcBetween A p q) (hW : Schoenflies.IsArcBetween W u v)
    (hAW : A ⊆ W) (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) :
    ∃ U : Set Schoenflies.Plane, IsOpen U ∧ A \ {p,q} = U ∩ W := by
  obtain ⟨f,hcont,hinj,rfl,_,_⟩ := hW
  obtain ⟨a,ha,rfl⟩ := hAW hp
  obtain ⟨b,hb,rfl⟩ := hAW hq
  have hab : a ≠ b := fun h => hne (congrArg f h)
  have iu := Schoenflies.uIcc_subset_I ha hb
  have hB := Schoenflies.isArcBetween_subarc_of_injOn_I hcont hinj ha hb hab
  have hEq := hA.eq_of_subset_arc hB ⟨f,hcont,hinj,rfl,rfl,rfl⟩ hAW (image_mono iu)
  obtain ⟨U,hU,hEqU⟩ := Schoenflies.openArc_subarc_isRelOpen hcont hinj ha hb
  refine ⟨U,hU,?_⟩
  rw [hEq,← hEqU]
  have hsub : ({a,b} : Set ℝ) ⊆ uIcc a b := by
    rintro x (hx|hx)
    · exact (show x = a from hx) ▸ left_mem_uIcc
    · exact (show x = b from hx) ▸ right_mem_uIcc
  have hpair : f '' ({a,b} : Set ℝ) = {f a,f b} := image_pair f a b
  rw [← hpair,← (hinj.mono iu).image_sdiff_subset hsub]
  congr 1
  ext x
  rcases le_total a b with hab'|hba'
  · rw [uIcc_of_le hab',uIoo_of_le hab']
    simp only [mem_sdiff,mem_Icc,mem_Ioo,mem_insert_iff,mem_singleton_iff,not_or]
    constructor
    · rintro ⟨⟨hax,hxb⟩,hna,hnb⟩
      exact ⟨lt_of_le_of_ne hax (Ne.symm hna),lt_of_le_of_ne hxb hnb⟩
    · rintro ⟨hax,hxb⟩
      exact ⟨⟨hax.le,hxb.le⟩,hax.ne',hxb.ne⟩
  · rw [uIcc_of_ge hba',uIoo_of_ge hba']
    simp only [mem_sdiff,mem_Icc,mem_Ioo,mem_insert_iff,mem_singleton_iff,not_or]
    constructor
    · rintro ⟨⟨hbx,hxa⟩,hna,hnb⟩
      exact ⟨lt_of_le_of_ne hbx (Ne.symm hnb),lt_of_le_of_ne hxa hna⟩
    · rintro ⟨hbx,hxa⟩
      exact ⟨⟨hbx.le,hxa.le⟩,hxa.ne,hbx.ne'⟩

private theorem proper_subpath_relOpen {G : FiniteMultigraph} (d : LocalDrawing G)
    (P Q : GraphPath G) (hp : 0 < P.length) (hq : 0 < Q.length)
    (hpL : P.edgeSet ⊆ d.localEdges) (hqL : Q.edgeSet ⊆ d.localEdges)
    (hs : d.pathImage P ⊆ d.pathImage Q) :
    ∃ U : Set Plane, IsOpen U ∧ d.pathInterior P = U ∩ d.pathImage Q := by
  let F := Q23.External.planeHomeomorph
  have ha := d.drawn_path_schoenflies_arc P hp hpL
  have hb := d.drawn_path_schoenflies_arc Q hq hqL
  have hps : F.symm (d.vertexPoint P.start) ∈ F ⁻¹' d.pathImage P := by
    change F (F.symm (d.vertexPoint P.start)) ∈ d.pathImage P
    rw [F.apply_symm_apply]
    exact Or.inl ⟨_,⟨0,rfl⟩,rfl⟩
  have hpf : F.symm (d.vertexPoint P.finish) ∈ F ⁻¹' d.pathImage P := by
    change F (F.symm (d.vertexPoint P.finish)) ∈ d.pathImage P
    rw [F.apply_symm_apply]
    exact Or.inl ⟨_,⟨Fin.last _,rfl⟩,rfl⟩
  have hne : F.symm (d.vertexPoint P.start) ≠ F.symm (d.vertexPoint P.finish) := by
    intro h
    have hh := congrArg Fin.val (P.vertex_injective (d.vertex_injective (F.symm.injective h)))
    change 0 = P.length at hh
    omega
  obtain ⟨U,hU,hEq⟩ := arc_relative_interior_of_subset ha hb (preimage_mono hs) hps hpf hne
  refine ⟨F.symm ⁻¹' U,hU.preimage F.symm.continuous,?_⟩
  ext x
  have hh := Set.ext_iff.mp hEq (F.symm x)
  simpa [LocalDrawing.pathInterior,F,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_inter_iff,Set.mem_preimage] using hh

/-- A proper positive drawn subpath meeting the boundary only at its two
ends occupies the whole open chord component of its containing path.
This is equality, not just the existence of one proper subpath in X. -/
theorem proper_subpath_in_chord_eq {G : FiniteMultigraph} (d : LocalDrawing G)
    (J : JordanDisk) (P Q : GraphPath G)
    (hp : 0 < P.length) (hq : 0 < Q.length)
    (hpL : P.edgeSet ⊆ d.localEdges) (hqL : Q.edgeSet ⊆ d.localEdges)
    (hs : d.pathImage P ⊆ d.pathImage Q)
    (h₀ : d.vertexPoint P.start ∈ J.boundary) (h₁ : d.vertexPoint P.finish ∈ J.boundary)
    {X : Set Plane} (hX : X ∈ diskChords (d.pathImage Q) J)
    (hI : d.pathInterior P ⊆ X) : d.pathInterior P = X := by
  obtain ⟨U,hU,hEq⟩ := proper_subpath_relOpen d P Q hp hq hpL hqL hs
  have hsX : X ⊆ d.pathImage Q ∩ J.openDisk := by
    obtain ⟨x,_,rfl⟩ := hX
    exact connectedComponentIn_subset _ _
  have hcon : IsPreconnected X := by
    obtain ⟨x,_,rfl⟩ := hX
    exact isPreconnected_connectedComponentIn
  have havoid (z : Plane) (hz : z ∈ X) (hP : z ∈ d.pathImage P) : z ∈ d.pathInterior P := by
    refine ⟨hP,?_⟩
    rw [J.boundary_eq_closed_sdiff_open] at h₀ h₁
    rintro (h|h)
    · exact h₀.2 ((show z = d.vertexPoint P.start from h) ▸ (hsX hz).2)
    · exact h₁.2 ((show z = d.vertexPoint P.finish from h) ▸ (hsX hz).2)
  have hnonempty : (d.pathInterior P).Nonempty := by
    let F := Q23.External.planeHomeomorph
    obtain ⟨z,hz⟩ := (d.drawn_path_schoenflies_arc P hp hpL).nonempty_diff
    refine ⟨F z,hz.1,?_⟩
    rintro (h|h)
    · exact hz.2 (Or.inl ((F.symm_apply_apply z).symm.trans (congrArg F.symm h)))
    · exact hz.2 (Or.inr ((F.symm_apply_apply z).symm.trans (congrArg F.symm h)))
  refine Subset.antisymm hI ?_
  intro z hz
  by_contra hn
  have hcover : X ⊆ d.pathImage P ∪ Uᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · have hw : x ∈ d.pathInterior P := hEq.symm ▸ ⟨hxU,(hsX hx).1⟩
      exact Or.inl hw.1
    · exact Or.inr hxU
  obtain ⟨w,hw⟩ := hnonempty
  have hwu : z ∈ Uᶜ := fun hzU => hn (hEq.symm ▸ ⟨hzU,(hsX hz).1⟩)
  obtain ⟨y,hy,hyp,hyc⟩ := (isPreconnected_closed_iff.mp hcon)
    (d.pathImage P) Uᶜ (d.pathImage_isClosed P hpL) hU.isClosed_compl hcover
    ⟨w,hI hw,hw.1⟩ ⟨z,hz,hwu⟩
  exact hyc ((hEq ▸ havoid y hy hyp).1)

#print axioms proper_subpath_in_chord_eq
end Q23.Repair
