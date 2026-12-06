import RepairSchoenfliesInside
import Mathlib.Topology.MetricSpace.Thickening

open Set Metric
namespace Q23.Repair

local notation "E" => Schoenflies.Plane
private noncomputable abbrev F := Q23.External.planeHomeomorph

private theorem standard_radius_sq (z : E) :
    (F z).1 ^ 2 + (F z).2 ^ 2 = ‖z‖ ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq z
  simp only [Fin.sum_univ_two] at h
  simpa only [Q23.External.planeHomeomorph_fst,Q23.External.planeHomeomorph_snd] using h.symm

private theorem standard_closed_iff (z : E) :
    F z ∈ unitClosedDisk ↔ z ∈ closedBall (0:E) 1 := by
  rw [mem_closedBall_zero_iff]
  change (F z).1 ^ 2 + (F z).2 ^ 2 ≤ 1 ↔ ‖z‖ ≤ 1
  rw [standard_radius_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

private theorem standard_boundary_iff (z : E) :
    F z ∈ unitCircle ↔ z ∈ sphere (0:E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change (F z).1 ^ 2 + (F z).2 ^ 2 = 1 ↔ ‖z‖ = 1
  rw [standard_radius_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

private theorem JordanDisk.exists_normalizing_chart (D : JordanDisk) :
    ∃ e : E ≃ₜ Plane, e '' closedBall 0 1 = D.closedDisk ∧ e '' sphere 0 1 = D.boundary := by
  let C := F ⁻¹' D.boundary
  obtain ⟨u⟩ := Q23.External.unitSphere_isJordanCurve.homeomorph D.boundary_isJordanCurve
  obtain ⟨T,hT⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    Q23.External.unitSphere_isJordanCurve D.boundary_isJordanCurve u
  have ht : T '' sphere (0:E) 1 = C := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [hT ⟨w,hw⟩]
      exact (u ⟨w,hw⟩).property
    · intro hz
      let w := u.symm ⟨z,hz⟩
      refine ⟨w.val,w.property,?_⟩
      rw [hT w]
      exact congrArg Subtype.val (u.apply_symm_apply ⟨z,hz⟩)
  let e := T.trans F
  have he : e '' sphere (0:E) 1 = D.boundary := by
    change (F ∘ T) '' sphere (0:E) 1 = _
    rw [Set.image_comp,ht,F.surjective.image_preimage]
  let V : JordanDisk := ⟨fun x => e (F.symm x),e.continuous.comp
    (F.symm.continuous.comp continuous_subtype_val),fun x y h => Subtype.ext (F.symm.injective (e.injective h))⟩
  have hv : V.boundary = D.boundary := by
    rw [← he]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change x.val ∈ unitCircle at hx
      refine ⟨F.symm x, (standard_boundary_iff _).mp ?_,rfl⟩
      simpa only [F.apply_symm_apply] using hx
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨F x,(standard_closed_iff _).mpr ?_⟩,(standard_boundary_iff _).mpr hx,?_⟩
      · exact sphere_subset_closedBall hx
      · change e (F.symm (F x)) = e x
        rw [F.symm_apply_apply]
  have hvo : V.openDisk = D.openDisk := by
    apply F.surjective.preimage_injective
    rw [← V.schoenflies_inside_eq,hv,D.schoenflies_inside_eq]
  have hvc : V.closedDisk = D.closedDisk := by rw [← V.closure_openDisk,hvo,D.closure_openDisk]
  refine ⟨e,?_ ,he⟩
  rw [← hvc]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨F x,(standard_closed_iff x).mpr hx⟩,?_⟩
    change e (F.symm (F x)) = e x
    rw [F.symm_apply_apply]
  · rintro ⟨x,rfl⟩
    exact ⟨F.symm x,(standard_closed_iff _).mp (by simpa only [F.apply_symm_apply] using x.property),rfl⟩

private theorem cutoff_exists (M : Set E) (hM : IsClosed M) :
    ∃ g : E → ℝ, LipschitzWith 1 g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
       (∀ x, g x = 0 ↔ x ∈ M) := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 1,?_,fun _ => zero_le_one,fun _ => le_rfl,fun _ => by simp⟩
    exact (show LipschitzWith 0 (fun _ : E => (1 : ℝ)) from LipschitzWith.const 1).weaken zero_le
  · let g : E → ℝ := fun x => min 1 (infDist x M)
    refine ⟨g,(lipschitz_infDist_pt M).const_min 1,fun _ => le_min zero_le_one infDist_nonneg,
      fun _ => min_le_left _ _,?_⟩
    intro x
    change min 1 (infDist x M) = 0 ↔ x ∈ M
    rw [hM.mem_iff_infDist_zero hne]
    constructor
    · intro h
      by_contra! hn
      have hpos := lt_of_le_of_ne (infDist_nonneg (x := x) (s := M)) hn.symm
      have hzero : 0 < min 1 (infDist x M) := lt_min zero_lt_one hpos
      exact (ne_of_gt hzero) h
    · intro h
      rw [h,min_eq_right zero_le_one]

private noncomputable def collarMap (g : E → ℝ) (δ : ℝ) (x : E) : E :=
  (1 + δ * g x) • x

private theorem collarMap_continuous (g : E → ℝ) (hg : Continuous g) (δ : ℝ) :
    Continuous (collarMap g δ) := by unfold collarMap; fun_prop

private theorem collarMap_injOn (g : E → ℝ) (hg : LipschitzWith 1 g)
    (h₀ : ∀ x, 0 ≤ g x) (h₁ : ∀ x, g x ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : 2*δ < 1) :
    InjOn (collarMap g δ) (closedBall 0 1) := by
  intro x hx y hy he
  have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  have hl : |g x-g y| ≤ ‖x-y‖ := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul] using hg.dist_le_mul x y
  have hdiff : g y • y - g x • x = g y • (y-x) + (g y-g x) • x := by
    rw [smul_sub,sub_smul]
    abel
  have hh : ‖g y • y - g x • x‖ ≤ 2*‖x-y‖ := calc
    _ ≤ ‖g y • (y-x)‖ + ‖(g y-g x) • x‖ := by rw [hdiff]; exact norm_add_le _ _
    _ ≤ ‖x-y‖ + ‖x-y‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h₀ y),
        norm_sub_rev y x,abs_sub_comm (g y) (g x)]
      exact add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) (h₁ y))
        (le_trans (mul_le_of_le_one_right (abs_nonneg _) hx') hl)
    _ = 2*‖x-y‖ := by ring
  have heq : x-y = δ • (g y • y - g x • x) := by
    unfold collarMap at he
    simp only [add_smul,one_smul,mul_smul] at he
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using he)
  have hb : ‖x-y‖ ≤ 2*δ*‖x-y‖ := calc
    ‖x-y‖ = δ * ‖g y • y - g x • x‖ := by
      conv_lhs => rw [heq]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    _ ≤ _ := by
      have hn := mul_le_mul_of_nonneg_left hh hδ.le
      linarith
  by_contra hne
  have hpos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [mul_pos (sub_pos.mpr hδ') hpos]

private theorem collarMap_covers (g : E → ℝ) (hg : Continuous g)
    (h₀ : ∀ x, 0 ≤ g x) {δ : ℝ} (hδ : 0 ≤ δ) :
    closedBall (0:E) 1 ⊆ collarMap g δ '' closedBall 0 1 := by
  intro y hy
  let r : ℝ → ℝ := fun t => t * (1+ δ*g (t • y))
  have hr : Continuous r := by fun_prop
  have h0 : r 0 = 0 := by simp [r]
  have h1 : 1 ≤ r 1 := by simpa [r] using mul_nonneg hδ (h₀ y)
  obtain ⟨t,ht,hr⟩ := intermediate_value_Icc (f := r) (show (0:ℝ) ≤ 1 from zero_le_one) hr.continuousOn
    (show (1:ℝ) ∈ Icc (r 0) (r 1) from ⟨by rw [h0]; exact zero_le_one,h1⟩)
  refine ⟨t • y,?_ ,?_⟩
  · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_closedBall_zero_iff.mp hy)
  · rw [collarMap,smul_smul,mul_comm (1 + δ * g (t • y)) t,show t*(1+δ*g (t • y))=1 from hr,one_smul]

private theorem collarMap_image_bounded (g : E → ℝ) (δ : ℝ)
    (h₀ : ∀ x, 0 ≤ g x) (h₁ : ∀ x, g x ≤ 1) (hδ : 0 ≤ δ) :
    collarMap g δ '' closedBall (0:E) 1 ⊆ cthickening δ (closedBall 0 1) := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_cthickening_of_dist_le _ x δ _ hx
  rw [dist_eq_norm,collarMap,add_smul,one_smul,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hδ (h₀ x))]
  calc
    δ*g x*‖x‖ ≤ δ*1*‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ x) hδ) (norm_nonneg _)
    _ = δ*‖x‖ := by rw [mul_one]
    _ ≤ δ*1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hδ
    _ = δ := mul_one _

private theorem collarMap_boundary_inter (g : E → ℝ) (M : Set E) (hM : M ⊆ sphere 0 1)
    (hzero : ∀ x, g x = 0 ↔ x ∈ M) (h₀ : ∀ x, 0 ≤ g x) {δ : ℝ} (hδ : 0 < δ) :
    (collarMap g δ '' sphere (0:E) 1) ∩ closedBall 0 1 = M := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hz⟩
    have hx' := mem_sphere_zero_iff_norm.mp hx
    rw [mem_closedBall_zero_iff,collarMap,norm_smul,Real.norm_eq_abs,
      abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ.le (h₀ x))),hx',mul_one] at hz
    have hgz : g x = 0 := by nlinarith [h₀ x]
    simpa only [collarMap,hgz,mul_zero,add_zero,one_smul] using (hzero x).mp hgz
  · intro hz
    have hgz := (hzero z).mpr hz
    exact ⟨⟨z,hM hz,by simp only [collarMap,hgz,mul_zero,add_zero,one_smul]⟩,
      sphere_subset_closedBall (hM hz)⟩

/-- Expand a parameterized Jordan disk within an arbitrary open neighborhood,
keeping precisely a prescribed closed subset of its actual boundary fixed
as a boundary contact. No regularity of the original boundary is needed. -/
theorem JordanDisk.exists_expanded_collar (D : JordanDisk) {M U : Set Plane}
    (hM : IsClosed M) (hMD : M ⊆ D.boundary) (hU : IsOpen U)
    (hDU : D.closedDisk ⊆ U) :
    ∃ B : JordanDisk, D.closedDisk ⊆ B.closedDisk ∧
      B.boundary ∩ D.closedDisk = M ∧ B.closedDisk ⊆ U := by
  obtain ⟨e,hec,heb⟩ := D.exists_normalizing_chart
  let H := e ⁻¹' M
  have hH : H ⊆ sphere 0 1 := by
    change e ⁻¹' M ⊆ sphere 0 1
    rw [← e.preimage_image (sphere 0 1),heb]
    exact preimage_mono hMD
  obtain ⟨g,hg,hg₀,hg₁,hzero⟩ := cutoff_exists H (hM.preimage e.continuous)
  have hUC : closedBall (0:E) 1 ⊆ e ⁻¹' U := by
    intro x hx
    exact hDU (hec ▸ mem_image_of_mem e hx)
  obtain ⟨r,hr,hro⟩ := (isCompact_closedBall (0:E) 1).exists_cthickening_subset_open
    (hU.preimage e.continuous) hUC
  let δ := min (r/2) (1/4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : 2*δ < 1 := by
    have h : δ ≤ 1/4 := min_le_right _ _
    linarith
  have hδr : δ ≤ r := (min_le_left _ _).trans (by linarith)
  let f := collarMap g δ
  let B : JordanDisk :=
    ⟨fun x => e (f (F.symm x)), e.continuous.comp ((collarMap_continuous g hg.continuous δ).comp
      (F.symm.continuous.comp continuous_subtype_val)), fun x y hx => by
      apply Subtype.ext
      apply F.symm.injective
      apply collarMap_injOn g hg hg₀ hg₁ hδ hδ'
      · apply (standard_closed_iff _).mp
        simpa only [F.apply_symm_apply] using x.property
      · apply (standard_closed_iff _).mp
        simpa only [F.apply_symm_apply] using y.property
      · exact e.injective hx⟩
  have hBc : B.closedDisk = e '' (f '' closedBall (0:E) 1) := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨f (F.symm u),⟨F.symm u,(standard_closed_iff _).mp ?_,rfl⟩,rfl⟩
      simpa only [F.apply_symm_apply] using u.property
    · rintro ⟨w,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨⟨F u,(standard_closed_iff u).mpr hu⟩,?_⟩
      change e (f (F.symm (F u))) = e (f u)
      rw [F.symm_apply_apply]
  have hBb : B.boundary = e '' (f '' sphere (0:E) 1) := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      change u.val ∈ unitCircle at hu
      refine ⟨f (F.symm u),⟨F.symm u,(standard_boundary_iff _).mp ?_,rfl⟩,rfl⟩
      simpa only [F.apply_symm_apply] using hu
    · rintro ⟨w,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨⟨F u,(standard_closed_iff u).mpr (sphere_subset_closedBall hu)⟩,
        (standard_boundary_iff u).mpr hu,?_⟩
      change e (f (F.symm (F u))) = e (f u)
      rw [F.symm_apply_apply]
  refine ⟨B,?_ ,?_ ,?_⟩
  · rw [← hec,hBc]
    exact image_mono (collarMap_covers g hg.continuous hg₀ hδ.le)
  · rw [hBb,← hec,← Set.image_inter e.injective]
    change e '' ((collarMap g δ '' sphere 0 1) ∩ closedBall 0 1) = M
    rw [collarMap_boundary_inter g H hH hzero hg₀ hδ,e.surjective.image_preimage]
  · rw [hBc,image_subset_iff]
    exact (collarMap_image_bounded g δ hg₀ hg₁ hδ.le).trans
      ((cthickening_mono hδr _).trans hro)

/-- Finite contact and finite exterior avoidance specialized to the needs
of a local planar normalization. -/
theorem JordanDisk.exists_finite_contact_expansion (D : JordanDisk) (M K : Set Plane)
    (hM : M.Finite) (hMD : M ⊆ D.boundary) (hK : K.Finite)
    (hKD : Disjoint K D.closedDisk) :
    ∃ B : JordanDisk, D.closedDisk ⊆ B.closedDisk ∧
      B.boundary ∩ D.closedDisk = M ∧ Disjoint K B.closedDisk := by
  obtain ⟨B,hDB,hBM,hBK⟩ := D.exists_expanded_collar hM.isClosed hMD
    (U := Kᶜ) hK.isClosed.isOpen_compl (disjoint_left.mp hKD.symm)
  exact ⟨B,hDB,hBM,disjoint_left.mpr (fun _ hk hb => hBK hb hk)⟩

/-- All original closed-disk points except the finite designated contacts
are strictly interior to the expanded disk. The designated contacts are
still on its boundary, and no protected exterior point enters the disk. -/
theorem JordanDisk.exists_finite_contact_collar_interior
    (D : JordanDisk) (M K : Set Plane)
    (hM : M.Finite) (hMD : M ⊆ D.boundary) (hK : K.Finite)
    (hKD : Disjoint K D.closedDisk) :
    ∃ B : JordanDisk, D.closedDisk ⊆ B.closedDisk ∧
      B.boundary ∩ D.closedDisk = M ∧ D.closedDisk \ M ⊆ B.openDisk ∧
      Disjoint K B.closedDisk := by
  obtain ⟨B,hDB,hM',hK'⟩ := D.exists_finite_contact_expansion M K hM hMD hK hKD
  refine ⟨B,hDB,hM',?_,hK'⟩
  rintro x ⟨hx,hxn⟩
  by_contra ho
  have hxB : x ∈ B.boundary := by rw [B.boundary_eq_closed_sdiff_open]; exact ⟨hDB hx,ho⟩
  exact hxn (hM' ▸ ⟨hxB,hx⟩)

#print axioms collarMap_injOn
#print axioms collarMap_covers
#print axioms collarMap_boundary_inter
#print axioms JordanDisk.exists_expanded_collar
#print axioms JordanDisk.exists_finite_contact_expansion
#print axioms JordanDisk.exists_finite_contact_collar_interior
end Q23.Repair
