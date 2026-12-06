import RepairSaturatedJordanImage
import RepairNormalizationBoundarySides
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
open Set Metric
namespace Q23.Repair

private theorem homeo_image_of_fixes_compl (e : Plane ≃ₜ Plane) {U K : Set Plane}
    (hfix : ∀ z ∉ U, e z = z) (hU : U ⊆ K ∨ Disjoint U K) :
    e '' K = K := by
  have hmem (z : Plane) : e z ∈ U ↔ z ∈ U := by
    constructor
    · intro hz
      by_contra hn
      exact hn ((hfix z hn) ▸ hz)
    · intro hz
      by_contra hn
      exact hn ((e.injective (hfix (e z) hn)).symm ▸ hz)
  have hK (z : Plane) : e z ∈ K ↔ z ∈ K := by
    by_cases hz : z ∈ U
    · have he := (hmem z).2 hz
      rcases hU with hK | hd
      · exact iff_of_true (hK he) (hK hz)
      · exact iff_of_false (fun hk => Set.disjoint_left.mp hd he hk)
          (fun hk => Set.disjoint_left.mp hd hz hk)
    · rw [hfix z hz]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hK x).mpr hx
  · intro hz
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ⟨x,(hK x).mp hz,rfl⟩

/-- Correct exterior points one at a time, keeping those already corrected,
then fix the common interior point without changing any exterior point. -/
private theorem homeo_of_point_corrections (B D : JordanDisk) (o : Plane)
    (hoB : o ∈ B.openDisk) (hoD : o ∈ D.openDisk)
    (S : Finset Plane) (hS : ∀ x ∈ S, x ∉ B.closedDisk ∧ x ∉ D.closedDisk)
    (F : Plane ≃ₜ Plane) (hF : F '' B.closedDisk = D.closedDisk)
    (hIn : ∀ x y : Plane, x ∈ D.openDisk → y ∈ D.openDisk → ∃ e : Plane ≃ₜ Plane, e x = y ∧
      ∀ z ∉ D.openDisk, e z = z)
    (hOut : ∀ T : Finset Plane, ∀ x y : Plane, x ∈ D.closedDiskᶜ \ (T : Set Plane) →
      y ∈ D.closedDiskᶜ \ (T : Set Plane) →
      ∃ e : Plane ≃ₜ Plane, e x = y ∧
        ∀ z ∉ D.closedDiskᶜ \ (T : Set Plane), e z = z) :
    ∃ e : Plane ≃ₜ Plane, e '' B.closedDisk = D.closedDisk ∧ e o = o ∧
      ∀ x ∈ S, e x = x := by
  classical
  have aux (T : Finset Plane) (hT : T ⊆ S) :
      ∃ e : Plane ≃ₜ Plane, e '' B.closedDisk = D.closedDisk ∧
        ∀ x ∈ T, e x = x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨F,hF,by simp⟩
    | @insert p T hp ih =>
      have hpS := hT (Finset.mem_insert_self p T)
      obtain ⟨e,he,heT⟩ := ih (fun x hx => hT (Finset.mem_insert_of_mem hx))
      have hp₁ : e p ∈ D.closedDiskᶜ \ (T : Set Plane) := by
        constructor
        · rintro hh
          rw [← he] at hh
          obtain ⟨z,hz,heq⟩ := hh
          exact (hS p hpS).1 (e.injective heq ▸ hz)
        · rintro hh
          have hh' : e p ∈ T := hh
          exact hp (e.injective (heT (e p) hh').symm ▸ hh')
      have hp₂ : p ∈ D.closedDiskᶜ \ (T : Set Plane) := ⟨(hS p hpS).2,hp⟩
      obtain ⟨g,hg,hfix⟩ := hOut T (e p) p hp₁ hp₂
      have hdis : Disjoint (D.closedDiskᶜ \ (T : Set Plane)) D.closedDisk :=
        Set.disjoint_left.mpr (fun _ h hz => h.1 hz)
      have hgD := homeo_image_of_fixes_compl g hfix (Or.inr hdis)
      refine ⟨e.trans g, ?_, ?_⟩
      · change (g ∘ e) '' B.closedDisk = D.closedDisk
        rw [image_comp,he,hgD]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hg
        · change g (e x) = x
          rw [heT x hx]
          exact hfix x (fun hx' => hx'.2 hx)
  obtain ⟨e,he,hefix⟩ := aux S (Finset.Subset.refl _)
  have heo : e o ∈ D.openDisk := by
    have hx : e o ∈ e '' interior B.closedDisk := ⟨o, B.interior_closedDisk_eq_openDisk ▸ hoB,rfl⟩
    rw [e.image_interior,he,D.interior_closedDisk_eq_openDisk] at hx
    exact hx
  obtain ⟨g,hg,hfix⟩ := hIn (e o) o heo hoD
  have hsub : D.openDisk ⊆ D.closedDisk := by
    rw [← D.interior_closedDisk_eq_openDisk]
    exact interior_subset
  have hgD := homeo_image_of_fixes_compl g hfix (Or.inl hsub)
  refine ⟨e.trans g, ?_, hg, ?_⟩
  · change (g ∘ e) '' B.closedDisk = D.closedDisk
    rw [image_comp,he,hgD]
  · intro x hx
    change g (e x) = x
    rw [hefix x hx]
    exact hfix x (fun hx' => (hS x hx).2 (hsub hx'))


noncomputable section

/-- Radius-preserving rotations with angle depending continuously on radius. -/
private def radialRotation (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((θ ‖z‖ : ℂ) * Complex.I) * z

private theorem radialRotation_norm (θ : ℝ → ℝ) (z : ℂ) :
    ‖radialRotation θ z‖ = ‖z‖ := by
  rw [radialRotation,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

private theorem continuous_radialRotation (θ : ℝ → ℝ) (hθ : Continuous θ) :
    Continuous (radialRotation θ) := by
  unfold radialRotation
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (hθ.comp continuous_norm)).mul continuous_const)).mul continuous_id

private theorem radialRotation_inv (θ : ℝ → ℝ) (z : ℂ) :
    radialRotation (fun s => -θ s) (radialRotation θ z) = z := by
  conv_lhs => rw [radialRotation]
  rw [radialRotation_norm]
  unfold radialRotation
  rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel,
    Complex.exp_zero, one_mul]

private def radialHomeo (θ : ℝ → ℝ) (hθ : Continuous θ) : ℂ ≃ₜ ℂ where
  toFun := radialRotation θ
  invFun := radialRotation fun s => -θ s
  left_inv := radialRotation_inv θ
  right_inv := by
    intro z
    simpa only [neg_neg] using radialRotation_inv (fun s => -θ s) z
  continuous_toFun := continuous_radialRotation θ hθ
  continuous_invFun := continuous_radialRotation _ hθ.neg

/-- A clipped half-turn about the midpoint moves one point to any sufficiently
nearby point while being exactly the identity off the chosen open set. -/
private theorem complex_local_move {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U) :
    ∃ N : Set ℂ, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N,
      ∃ E : ℂ ≃ₜ ℂ, E x = y ∧ ∀ z ∉ U, E z = z := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨ball x (r/2),isOpen_ball,mem_ball_self (by positivity),?_⟩
  intro y hy
  let m : ℂ := (x+y)/2
  let R := r/2
  let θ : ℝ → ℝ := fun s => Real.pi * max 0 (min 1 (2 - 2*s/R))
  have hθ : Continuous θ := by
    unfold θ
    fun_prop
  let tr : ℂ ≃ₜ ℂ := Homeomorph.addRight m
  let E : ℂ ≃ₜ ℂ := tr.symm.trans ((radialHomeo θ hθ).trans tr)
  have hm : ‖x-m‖ < r/4 := by
    have hn : ‖x-y‖ < r/2 := by simpa [dist_eq_norm, norm_sub_rev] using hy
    have h₁ : x-m = (x-y)/2 := by dsimp [m]; ring
    rw [h₁,norm_div]
    have h₂ : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h₂]
    linarith
  refine ⟨E,?_,?_⟩
  · change radialRotation θ (x-m) + m = y
    have hclip : 1 ≤ 2-2*‖x-m‖/R := by
      have hR : 0 < R := by dsimp [R]; positivity
      have h1 : 2*‖x-m‖/R ≤ 1 := (div_le_iff₀ hR).mpr (by dsimp [R]; linarith)
      linarith
    have hval : θ ‖x-m‖ = Real.pi := by
      rw [show θ ‖x-m‖ = Real.pi * max 0 (min 1 (2 - 2*‖x-m‖/R)) from rfl,
        min_eq_left hclip,max_eq_right zero_le_one,mul_one]
    rw [radialRotation,hval,Complex.exp_pi_mul_I]
    dsimp [m]
    ring
  · intro z hz
    have hz' : R ≤ ‖z-m‖ := by
      by_contra! hh
      apply hz
      apply hsub
      have ht := dist_triangle z m x
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev m x] at ht
      show dist z x < r
      rw [dist_eq_norm]
      dsimp [R] at hh
      linarith
    have hclip : 2-2*‖z-m‖/R ≤ 0 := by
      have hR : 0 < R := by dsimp [R]; positivity
      have h1 : 2 ≤ 2*‖z-m‖/R := (le_div_iff₀ hR).mpr (by linarith)
      linarith
    have hval : θ ‖z-m‖ = 0 := by
      rw [show θ ‖z-m‖ = Real.pi * max 0 (min 1 (2 - 2*‖z-m‖/R)) from rfl,
        min_eq_right (by linarith),max_eq_left hclip,mul_zero]
    change radialRotation θ (z-m) + m = z
    simp [radialRotation,hval]

/-- The orbit is relatively open and closed, so the local moves act transitively
on an open preconnected region. -/
private theorem complex_move {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ E : ℂ ≃ₜ ℂ, E x = y ∧ ∀ z ∉ U, E z = z := by
  let S : Set ℂ := {w | ∃ E : ℂ ≃ₜ ℂ, E x = w ∧ ∀ z ∉ U, E z = z}
  have hs : x ∈ S := ⟨Homeomorph.refl _,rfl,fun _ _ => rfl⟩
  have hS : S ⊆ U := by
    rintro w ⟨E,hE,hfix⟩
    by_contra hn
    exact hn (E.injective (hE.trans (hfix w hn).symm) ▸ hx)
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨E,hE,hfix⟩
    obtain ⟨N,hN,hw,hN'⟩ := complex_local_move hU (hS ⟨E,hE,hfix⟩)
    refine Filter.mem_of_superset (hN.mem_nhds hw) ?_
    intro v hv
    obtain ⟨G,hG,hGfix⟩ := hN' v hv
    exact ⟨E.trans G,by change G (E x) = v; rw [hE,hG],
      fun z hz => by change G (E z) = z; rw [hfix z hz,hGfix z hz]⟩
  have hop' : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw,hn⟩
    obtain ⟨N,hN,hwN,hN'⟩ := complex_local_move hU hw
    refine Filter.mem_of_superset ((hN.inter hU).mem_nhds ⟨hwN,hw⟩) ?_
    rintro v ⟨hv,hvU⟩
    refine ⟨hvU,?_⟩
    rintro ⟨E,hE,hfix⟩
    obtain ⟨G,hG,hGfix⟩ := hN' v hv
    apply hn
    refine ⟨E.trans G.symm,?_ ,?_⟩
    · change G.symm (E x) = w
      rw [hE,← hG,G.symm_apply_apply]
    · intro z hz
      change G.symm (E z) = z
      rw [hfix z hz]
      simpa only [hGfix z hz] using G.symm_apply_apply z
  have hsplit : U ⊆ S ∪ (U \ S) := by
    intro z hz
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  exact hc.subset_left_of_subset_union hop hop'
    (Set.disjoint_left.mpr fun _ hz h => h.2 hz) hsplit ⟨x,hx,hs⟩ hy

private theorem complex_punctured_ball (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball p r \ {p}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall p r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source p r
  have ht : e.target = ball p r := OpenPartialHomeomorph.univBall_target p hr
  have hzero : e 0 = p := OpenPartialHomeomorph.univBall_apply_zero p r
  have h : e '' ({0}ᶜ : Set ℂ) = ball p r \ {p} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨ht ▸ e.map_source (show z ∈ e.source by rw [hs]; trivial),?_⟩
      intro he
      have h' := e.injOn (show z ∈ e.source by rw [hs]; trivial)
        (show 0 ∈ e.source by rw [hs]; trivial) ((mem_singleton_iff.mp he).trans hzero.symm)
      exact hz (mem_singleton_iff.mpr h')
    · rintro ⟨hx,hp⟩
      have he : x ∈ e.target := ht.symm ▸ hx
      refine ⟨e.symm x,?_ ,e.right_inv he⟩
      intro hq
      have h' : e.symm x = 0 := mem_singleton_iff.mp hq
      exact hp (mem_singleton_iff.mpr ((e.right_inv he).symm.trans ((congrArg e h').trans hzero)))
  rw [← h]
  have hp := (isConnected_compl_singleton_of_one_lt_rank
    (E := ℂ) (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0).isPreconnected
  exact hp.image e (e.continuousOn.mono (by rw [hs]; exact subset_univ _))

/-- A punctured local ball cannot meet two disjoint open pieces, so one piece
can absorb the deleted center and inherit the same obstruction in U. -/
private theorem complex_preconnected_sdiff_singleton {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (p : ℂ) : IsPreconnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · let A := U \ {p}
    have hA : IsOpen A := hU.sdiff isClosed_singleton
    obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU p hp
    let B := ball p r
    let P := B \ {p}
    have hPB : P ⊆ A := fun _ h => ⟨hrU h.1,h.2⟩
    have hpB : p ∈ B := mem_ball_self hr
    have hpc := complex_punctured_ball p hr
    intro V W hV hW hcov hAV hAW
    by_contra hn
    let V' := A ∩ V
    let W' := A ∩ W
    have hV' : IsOpen V' := hA.inter hV
    have hW' : IsOpen W' := hA.inter hW
    have hd : Disjoint V' W' :=
      Set.disjoint_left.mpr fun x hx hy => hn ⟨x,hx.1,hx.2,hy.2⟩
    have hsplit : ∀ x ∈ A, x ∈ V' ∪ W' := by
      intro x hx
      exact (hcov hx).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have hP : P ⊆ V' ∨ P ⊆ W' := hpc.subset_or_subset hV' hW' hd
      (fun x hx => hsplit x (hPB hx))
    have hcover : ∀ x ∈ U, x ∈ V' ∨ x ∈ W' ∨ x = p := by
      intro x hx
      by_cases he : x = p
      · exact Or.inr (Or.inr he)
      · rcases hsplit x ⟨hx,he⟩ with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    have no_p_V : p ∉ V' := fun h => h.1.2 (mem_singleton p)
    have no_p_W : p ∉ W' := fun h => h.1.2 (mem_singleton p)
    rcases hP with hPV | hPW
    · have hd' : Disjoint (V' ∪ B) W' := by
        apply Set.disjoint_left.mpr
        rintro z (hz | hz) hw
        · exact Set.disjoint_left.mp hd hz hw
        · have hne : z ≠ p := fun he => no_p_W (he ▸ hw)
          exact Set.disjoint_left.mp hd (hPV ⟨hz,hne⟩) hw
      have hsub : U ⊆ (V' ∪ B) ∪ W' := by
        intro x hx
        rcases hcover x hx with hx | hx | rfl
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr hpB)
      obtain ⟨x,hx⟩ := hAV
      obtain ⟨y,hy⟩ := hAW
      have h := hc.subset_left_of_subset_union (hV'.union isOpen_ball) hW' hd' hsub
        ⟨x,hx.1.1,Or.inl hx⟩ hy.1.1
      exact Set.disjoint_left.mp hd' h hy
    · have hd' : Disjoint V' (W' ∪ B) := by
        apply Set.disjoint_left.mpr
        rintro z hv (hz | hz)
        · exact Set.disjoint_left.mp hd hv hz
        · have hne : z ≠ p := fun he => no_p_V (he ▸ hv)
          exact Set.disjoint_left.mp hd hv (hPW ⟨hz,hne⟩)
      have hsub : U ⊆ V' ∪ (W' ∪ B) := by
        intro x hx
        rcases hcover x hx with hx | hx | rfl
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hpB)
      obtain ⟨x,hx⟩ := hAV
      obtain ⟨y,hy⟩ := hAW
      have h := hc.subset_left_of_subset_union hV' (hW'.union isOpen_ball) hd' hsub
        ⟨x,hx.1.1,hx⟩ hy.1.1
      exact Set.disjoint_left.mp hd' h (Or.inl hy)
  · have h : U \ {p} = U := by
      ext x
      constructor
      · exact fun hx => hx.1
      · exact fun hx => ⟨hx,fun he => hp ((mem_singleton_iff.mp he) ▸ hx)⟩
    rwa [h]

private def complexPlane : ℂ ≃ₜ Plane := Complex.equivRealProdCLM.toHomeomorph

private theorem plane_move {U : Set Plane} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ E : Plane ≃ₜ Plane, E x = y ∧ ∀ z ∉ U, E z = z := by
  have hx' : complexPlane.symm x ∈ complexPlane ⁻¹' U := by simpa
  have hy' : complexPlane.symm y ∈ complexPlane ⁻¹' U := by simpa
  obtain ⟨E,hE,hfix⟩ := complex_move (hU.preimage complexPlane.continuous)
    (complexPlane.isPreconnected_preimage.mpr hc) hx' hy'
  refine ⟨complexPlane.symm.trans (E.trans complexPlane),?_,?_⟩
  · change complexPlane (E (complexPlane.symm x)) = y
    rw [hE,complexPlane.apply_symm_apply]
  · intro z hz
    have hz' : complexPlane.symm z ∉ complexPlane ⁻¹' U := by simpa
    change complexPlane (E (complexPlane.symm z)) = z
    rw [hfix _ hz',complexPlane.apply_symm_apply]

/-- Move a point inside any connected open planar region, fixing its whole
complement and preserving the region itself. -/
theorem exists_region_supported_point_move {U : Set Plane} (hU : IsOpen U)
    (hc : IsPreconnected U) {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ E : Plane ≃ₜ Plane, E x = y ∧ E '' U = U ∧ ∀ z ∉ U, E z = z := by
  obtain ⟨E,hE,hfix⟩ := plane_move hU hc hx hy
  exact ⟨E,hE,homeo_image_of_fixes_compl E hfix (Or.inl (subset_refl _)),hfix⟩

private theorem plane_preconnected_sdiff_finset {U : Set Plane} (hU : IsOpen U)
    (hc : IsPreconnected U) (S : Finset Plane) : IsPreconnected (U \ (S : Set Plane)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hc
  | @insert p S hp ih =>
    have h := complex_preconnected_sdiff_singleton
      ((hU.sdiff S.finite_toSet.isClosed).preimage complexPlane.continuous)
      (complexPlane.isPreconnected_preimage.mpr ih) (complexPlane.symm p)
    apply complexPlane.isPreconnected_preimage.mp
    convert h using 1
    ext z
    have he : complexPlane z = p ↔ z = complexPlane.symm p :=
      complexPlane.apply_eq_iff_eq_symm_apply
    simp [Finset.coe_insert, he, and_assoc, and_comm, and_left_comm]

private theorem jordan_disk_ambient (B D : JordanDisk) :
    ∃ F : Plane ≃ₜ Plane, F '' B.closedDisk = D.closedDisk := by
  let H := Q23.External.planeHomeomorph
  obtain ⟨e⟩ := B.boundary_isJordanCurve.homeomorph D.boundary_isJordanCurve
  obtain ⟨T,hT⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    B.boundary_isJordanCurve D.boundary_isJordanCurve e
  let F := H.symm.trans (T.trans H)
  have hb : F '' B.boundary = D.boundary := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      let p : H ⁻¹' B.boundary := ⟨H.symm z,by simpa⟩
      have hp := (e p).property
      change H (T (H.symm z)) ∈ D.boundary
      change H (e p).val ∈ D.boundary at hp
      rw [show T (H.symm z) = (e p).val from hT p]
      exact hp
    · intro hx
      let q : H ⁻¹' D.boundary := ⟨H.symm x,by simpa⟩
      let p := e.symm q
      refine ⟨H p.val,p.property,?_⟩
      change H (T (H.symm (H p.val))) = x
      rw [H.symm_apply_apply,hT p,e.apply_symm_apply]
      exact H.apply_symm_apply x
  refine ⟨F,(B.image_regions_of_saturated_boundary D F.isProperMap F.surjective hb ?_ ?_).2⟩
  · intro x y h
    rw [F.injective h]
  · intro x y h
    rw [F.injective h]

/-- Ambient equivalence of actual Jordan disks, fixing a common point in
their interiors and every point of a prescribed finite exterior set. -/
theorem JordanDisk.exists_protected_homeomorph (B D : JordanDisk) (o : Plane)
    (hoB : o ∈ B.openDisk) (hoD : o ∈ D.openDisk)
    (S : Finset Plane) (hS : ∀ x ∈ S, x ∉ B.closedDisk ∧ x ∉ D.closedDisk) :
    ∃ e : Plane ≃ₜ Plane, e '' B.closedDisk = D.closedDisk ∧ e o = o ∧
      ∀ x ∈ S, e x = x := by
  obtain ⟨F,hF⟩ := jordan_disk_ambient B D
  apply homeo_of_point_corrections B D o hoB hoD S hS F hF
  · intro x y hx hy
    exact plane_move D.openDisk_isOpen D.openDisk_isConnected.isPreconnected hx hy
  · intro T x y hx hy
    have hc := (Schoenflies.jordan_curve_theorem D.boundary_isJordanCurve).isConnected_outside
    rw [D.schoenflies_outside_eq] at hc
    have hc' := Q23.External.planeHomeomorph.isPreconnected_preimage.mp hc.isPreconnected
    exact plane_move (D.closedDisk_isClosed.isOpen_compl.sdiff T.finite_toSet.isClosed)
      (plane_preconnected_sdiff_finset D.closedDisk_isClosed.isOpen_compl hc' T) hx hy

#print axioms JordanDisk.exists_protected_homeomorph
end
end Q23.Repair
