import RepairDiskTopology
import RepairDiskPathCrossing
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace Q23.Repair
open Set Metric
noncomputable section

private abbrev CB := closedBall (0:ℂ) 1
private abbrev OB := ball (0:ℂ) 1

private theorem complex_crosscut_separates_interior
    {a b : ℂ} (f : Path a b) (hab : a ≠ b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hproper : ∀ t : UnitInterval, t ≠ 0 → t ≠ 1 → f t ∈ OB) :
    ∃ x ∈ OB \ Set.range f, ∃ y ∈ OB \ Set.range f,
      y ∉ connectedComponentIn (CB \ Set.range f) x := by
  have hf (t : UnitInterval) : f t ∈ CB := by
    by_cases h₀ : t = 0
    · subst t
      simpa [CB,mem_closedBall] using ha.le
    by_cases h₁ : t = 1
    · subst t
      simpa [CB,mem_closedBall] using hb.le
    exact ball_subset_closedBall (hproper t h₀ h₁)
  obtain ⟨c,d,hc,hd,hcd,hac,had,hbc,hbd,p,hp,hm,htrans⟩ :=
    boundary_crossing_chord_exists a b ha hb hab
  let U : Set CB := (Subtype.val : CB → ℂ) ⁻¹' (Set.range f)ᶜ
  have hU : IsOpen U :=
    (isCompact_range f.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val
  have out (z : ℂ) (hz : ‖z‖ = 1) (haz : a ≠ z) (hbz : b ≠ z) : z ∉ Set.range f := by
    rintro ⟨t,ht⟩
    by_cases ht₀ : t = 0
    · subst t
      exact haz (f.source.symm.trans ht)
    by_cases ht₁ : t = 1
    · subst t
      exact hbz (f.target.symm.trans ht)
    have h := hproper t ht₀ ht₁
    rw [ht] at h
    simp [OB,mem_ball,hz] at h
  let c' : CB := ⟨c,by simp [CB,mem_closedBall,hc]⟩
  let d' : CB := ⟨d,by simp [CB,mem_closedBall,hd]⟩
  have hc' : c' ∈ U := out c hc hac hbc
  have hd' : d' ∈ U := out d hd had hbd
  letI : LocallyPathConnectedSpace CB := (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace
  have hsep : d' ∉ connectedComponentIn U c' := by
    intro h
    have hopen : IsOpen (connectedComponentIn U c') := hU.connectedComponentIn
    have hpath := hopen.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hc')
    have hj := hpath.joinedIn _ (mem_connectedComponentIn hc') _ h
    let g : Path c d := hj.somePath.map continuous_subtype_val
    obtain ⟨z,⟨i,hi⟩,⟨j,hj'⟩⟩ := disk_paths_intersect_of_crossing_chords
      f g hf (fun t => (hj.somePath t).2)
      (by simp [mem_ball,ha]) (by simp [mem_ball,hb])
      (by simp [mem_ball,hc]) (by simp [mem_ball,hd]) hab hcd hac had hbc hbd p hp hm htrans
    have hn : g j ∉ Set.range f := connectedComponentIn_subset U c' (hj.somePath_mem j)
    exact hn ⟨i,hi.trans hj'.symm⟩
  have denseO : Dense ((Subtype.val : CB → ℂ) ⁻¹' OB) := by
    intro z
    apply closure_subtype.mpr
    have hImg : (Subtype.val : CB → ℂ) '' ((Subtype.val : CB → ℂ) ⁻¹' OB) = OB :=
      Set.image_preimage_eq_of_subset (by
        rintro z hz
        exact ⟨⟨z,ball_subset_closedBall hz⟩,rfl⟩)
    rw [hImg,show closure OB = CB from closure_ball _ (by norm_num)]
    exact z.2
  obtain ⟨x,hxc,hxo⟩ := denseO.inter_open_nonempty _ hU.connectedComponentIn
    ⟨c',mem_connectedComponentIn hc'⟩
  obtain ⟨y,hyd,hyo⟩ := denseO.inter_open_nonempty _ hU.connectedComponentIn
    ⟨d',mem_connectedComponentIn hd'⟩
  have hxU : x ∈ U := connectedComponentIn_subset _ _ hxc
  have hyU : y ∈ U := connectedComponentIn_subset _ _ hyd
  refine ⟨x,⟨hxo,hxU⟩,y,⟨hyo,hyU⟩,?_⟩
  intro hh
  let W := connectedComponentIn (CB \ Set.range f) (x:ℂ)
  have hWs (z : W) : z.val ∈ CB := (connectedComponentIn_subset _ _ z.2).1
  let lift : W → CB := fun z => ⟨z.val,hWs z⟩
  have hcL : Continuous lift := continuous_subtype_val.subtype_mk _
  have hW : IsPreconnected W := isPreconnected_connectedComponentIn
  letI : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hW
  have hLift : Set.range lift ⊆ U := by
    rintro _ ⟨z,rfl⟩
    exact (connectedComponentIn_subset _ _ z.2).2
  have hxL : x ∈ Set.range lift := ⟨⟨x,mem_connectedComponentIn ⟨x.2,hxU⟩⟩,Subtype.ext rfl⟩
  have hyL : y ∈ Set.range lift := ⟨⟨y,hh⟩,Subtype.ext rfl⟩
  have hxy := (isPreconnected_range hcL).subset_connectedComponentIn hxL hLift hyL
  have E1 := connectedComponentIn_eq hxc
  have E2 := connectedComponentIn_eq hyd
  have E3 := connectedComponentIn_eq hxy
  exact hsep (by rw [E1,E3,← E2]; exact mem_connectedComponentIn hd')

local instance compactUnitParameter : CompactSpace unitClosedDisk :=
  isCompact_iff_compactSpace.mp unitClosedDisk_isCompact

private def complexChart (D : JordanDisk) : D.closedDisk ≃ₜ CB :=
  ((D.continuous.isClosedEmbedding D.injective).isEmbedding.toHomeomorph.symm).trans
    ((Complex.equivRealProdCLM.symm.toHomeomorph).subtype (fun p => by
      change p ∈ unitClosedDisk ↔ (Complex.equivRealProdCLM.symm p) ∈ CB
      change p.1^2+p.2^2 ≤ 1 ↔ _
      rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
        Complex.sq_norm,Complex.normSq_apply]
      simp [pow_two]))

theorem JordanDisk.closedDisk_locallyPathConnected (D : JordanDisk) :
    LocallyPathConnectedSpace D.closedDisk := by
  letI : LocallyPathConnectedSpace CB := (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace
  exact (complexChart D).isOpenEmbedding.locallyPathConnectedSpace

private theorem complexChart_open (D : JordanDisk) (x : D.closedDisk) :
    (complexChart D x : ℂ) ∈ OB ↔ (x:Plane) ∈ D.openDisk := by
  let E := (D.continuous.isClosedEmbedding D.injective).isEmbedding.toHomeomorph
  let p := E.symm x
  have hp : D.map p = x.val := congrArg Subtype.val (E.apply_symm_apply x)
  change ((Complex.equivRealProdCLM.symm p.val) : ℂ) ∈ OB ↔ x.val ∈ D.openDisk
  rw [← hp]
  constructor
  · intro h
    refine ⟨p,?_,rfl⟩
    rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
      Complex.sq_norm,Complex.normSq_apply] at h
    simpa [unitOpenDisk,pow_two] using h
  · rintro ⟨q,hq,hEq⟩
    have : q = p := D.injective hEq
    subst q
    rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
      Complex.sq_norm,Complex.normSq_apply]
    simpa [unitOpenDisk,pow_two] using hq

/-- Proper embedded crosscut separation, with the complement taken in the
closed original disk. No Jordan separation axiom is imported. -/
theorem JordanDisk.crosscut_separation {x y : Plane} (D : JordanDisk)
    (f : Path x y) (hf : Function.Injective f)
    (hx : x ∈ D.boundary) (hy : y ∈ D.boundary)
    (hproper : ∀ t : UnitInterval, t ≠ 0 → t ≠ 1 → f t ∈ D.openDisk) :
    ∃ a ∈ D.openDisk \ Set.range f, ∃ b ∈ D.openDisk \ Set.range f,
      b ∉ connectedComponentIn (D.closedDisk \ Set.range f) a := by
  rw [D.boundary_eq_closed_sdiff_open] at hx hy
  have hfD (t : UnitInterval) : f t ∈ D.closedDisk := by
    by_cases h₀ : t = 0
    · simpa [h₀] using hx.1
    by_cases h₁ : t = 1
    · simpa [h₁] using hy.1
    obtain ⟨u,_,hu⟩ := hproper t h₀ h₁
    exact ⟨u,hu⟩
  let E := complexChart D
  let a : CB := E ⟨x,hx.1⟩
  let b : CB := E ⟨y,hy.1⟩
  let g : Path (a:ℂ) (b:ℂ) :=
    ⟨⟨fun t => E ⟨f t,hfD t⟩,continuous_subtype_val.comp
      (E.continuous.comp (f.continuous.subtype_mk _))⟩,
      congrArg (fun p : D.closedDisk => (E p:ℂ)) (Subtype.ext f.source),
      congrArg (fun p : D.closedDisk => (E p:ℂ)) (Subtype.ext f.target)⟩
  have ne : (a:ℂ) ≠ (b:ℂ) := by
    intro h
    have hxy := congrArg Subtype.val (E.injective (Subtype.ext h))
    have ht := hf (f.source.trans (hxy.trans f.target.symm))
    norm_num at ht
  have hlen (z : D.closedDisk) (hz : z.val ∉ D.openDisk) : ‖(E z:ℂ)‖ = 1 := by
    apply le_antisymm (by simpa only [dist_zero_right] using Metric.mem_closedBall.mp (E z).2)
    by_contra! h
    exact hz ((complexChart_open D z).mp (by simpa [OB,mem_ball] using h))
  have hgProper (t : UnitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) : g t ∈ OB :=
    (complexChart_open D _).mpr (hproper t h0 h1)
  obtain ⟨c,hc,d,hd,hsep⟩ := complex_crosscut_separates_interior g ne
    (hlen _ hx.2) (hlen _ hy.2) hgProper
  let c' : CB := ⟨c,ball_subset_closedBall hc.1⟩
  let d' : CB := ⟨d,ball_subset_closedBall hd.1⟩
  let u := E.symm c'
  let v := E.symm d'
  have eo (q : CB) (hq : q.val ∈ OB) : (E.symm q : Plane) ∈ D.openDisk := by
    apply (complexChart_open D _).mp
    change (E (E.symm q):ℂ) ∈ OB
    simpa using hq
  have en (q : CB) (hq : q.val ∉ Set.range g) : (E.symm q : Plane) ∉ Set.range f := by
    rintro ⟨t,ht⟩
    exact hq ⟨t,by
      change (E ⟨f t,hfD t⟩:ℂ) = q.val
      have e' : (⟨f t,hfD t⟩ : D.closedDisk) = E.symm q := Subtype.ext ht
      rw [e',E.apply_symm_apply]⟩
  refine ⟨u,⟨eo c' hc.1,en c' hc.2⟩,v,⟨eo d' hd.1,en d' hd.2⟩,?_⟩
  intro h
  let W := connectedComponentIn (D.closedDisk \ Set.range f) (u:Plane)
  let J : W → ℂ := fun w => E ⟨w.val,(connectedComponentIn_subset _ _ w.2).1⟩
  have hJ : Continuous J := continuous_subtype_val.comp
    (E.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hW : IsPreconnected W := isPreconnected_connectedComponentIn
  letI : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hW
  have hsub : Set.range J ⊆ CB \ Set.range g := by
    rintro _ ⟨w,rfl⟩
    refine ⟨(E _).2,?_⟩
    rintro ⟨t,ht⟩
    have hh := congrArg Subtype.val (E.injective (Subtype.ext ht))
    exact (connectedComponentIn_subset _ _ w.2).2 ⟨t,hh⟩
  have hcu : c ∈ Set.range J := ⟨⟨u,mem_connectedComponentIn ⟨u.2,en c' hc.2⟩⟩,by
    change (E (E.symm c'):ℂ) = c
    rw [E.apply_symm_apply]⟩
  have hdv : d ∈ Set.range J := ⟨⟨v,h⟩,by
    change (E (E.symm d'):ℂ) = d
    rw [E.apply_symm_apply]⟩
  exact hsep ((isPreconnected_range hJ).subset_connectedComponentIn hcu hsub hdv)

#print axioms JordanDisk.crosscut_separation
end
end Q23.Repair
