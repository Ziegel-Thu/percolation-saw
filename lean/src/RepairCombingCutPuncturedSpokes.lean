import RepairCombingCutDiskSpokes

open Set
namespace Q23.Repair

private def diskMix (c p : Plane) (t : ℝ) : Plane :=
  ((1-t)*c.1+t*p.1, (1-t)*c.2+t*p.2)

private def diskSq (c : Plane) : ℝ := c.1^2+c.2^2

private theorem diskMix_continuous (c p : Plane) : Continuous (diskMix c p) := by
  unfold diskMix
  fun_prop

private theorem diskMix_strict {c p : Plane} (hc : c ∈ unitOpenDisk) (hp : p ∈ unitClosedDisk)
    {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) : diskMix c p t ∈ unitOpenDisk := by
  change diskSq c < 1 at hc
  change diskSq p ≤ 1 at hp
  change diskSq (diskMix c p t) < 1
  have eq : diskSq (diskMix c p t) =
      (1-t)*diskSq c + t*diskSq p - (1-t)*t*((c.1-p.1)^2+(c.2-p.2)^2) := by
    unfold diskSq diskMix
    ring
  rw [eq]
  have hgap := mul_pos (sub_pos.mpr h1) (sub_pos.mpr hc)
  have hp' := mul_nonneg ht (sub_nonneg.mpr hp)
  have hd := mul_nonneg (mul_nonneg (sub_pos.mpr h1).le ht)
    (add_nonneg (sq_nonneg (c.1-p.1)) (sq_nonneg (c.2-p.2)))
  linarith

private theorem diskMix_interior_le {c p : Plane} (hc : c ∈ unitOpenDisk)
    (hp : p ∈ unitClosedDisk) (t : UnitInterval) : diskMix c p t.val ∈ unitClosedDisk := by
  by_cases e : t.val = 1
  · simpa [e,diskMix] using hp
  · change diskSq (diskMix c p t.val) ≤ 1
    exact le_of_lt (show diskSq (diskMix c p t.val) < 1 from
      diskMix_strict hc hp t.property.1 (lt_of_le_of_ne t.property.2 e))

private theorem diskMix_ratio {c p q : Plane} {t u : ℝ} (ht : t ≠ 0)
    (e : diskMix c p t = diskMix c q u) :
    p = diskMix c q (u/t) := by
  apply Prod.ext
  · have h := congrArg Prod.fst e
    change (1-t)*c.1+t*p.1 = (1-u)*c.1+u*q.1 at h
    change p.1 = (1-u/t)*c.1+(u/t)*q.1
    apply (mul_right_inj' ht).mp
    field_simp
    nlinarith
  · have h := congrArg Prod.snd e
    change (1-t)*c.2+t*p.2 = (1-u)*c.2+u*q.2 at h
    change p.2 = (1-u/t)*c.2+(u/t)*q.2
    apply (mul_right_inj' ht).mp
    field_simp
    nlinarith

private theorem diskMix_equal_times {c p q : Plane} (hc : c ∈ unitOpenDisk)
    (hp : p ∈ unitCircle) (hq : q ∈ unitCircle) (t u : UnitInterval)
    (e : diskMix c p t.val = diskMix c q u.val) : t = u := by
  apply Subtype.ext
  by_contra h
  rcases lt_or_gt_of_ne h with hh|hh
  · have hn : u.val ≠ 0 := ne_of_gt (t.property.1.trans_lt hh)
    have eq := diskMix_ratio hn e.symm
    have hi : q ∈ unitOpenDisk := eq ▸ diskMix_strict hc (le_of_eq hp) (div_nonneg t.property.1
      (t.property.1.trans_lt hh).le) ((div_lt_one (t.property.1.trans_lt hh)).mpr hh)
    exact (ne_of_lt hi) hq
  · have hn : t.val ≠ 0 := ne_of_gt (u.property.1.trans_lt hh)
    have eq := diskMix_ratio hn e
    have hi : p ∈ unitOpenDisk := eq ▸ diskMix_strict hc (le_of_eq hq) (div_nonneg u.property.1
      (u.property.1.trans_lt hh).le) ((div_lt_one (u.property.1.trans_lt hh)).mpr hh)
    exact (ne_of_lt hi) hp

private def rayDet (x y : Plane) : ℝ := x.1*y.2-x.2*y.1

private theorem diskMix_ne_puncture {c p b : Plane} (h : rayDet (p-b) (c-b) ≠ 0)
    (hb : p ≠ b) (t : ℝ) : diskMix c p t ≠ b := by
  intro eq
  by_cases ht : t = 1
  · exact hb (by simpa [ht,diskMix] using eq)
  · have eq1 := congrArg Prod.fst eq
    have eq2 := congrArg Prod.snd eq
    change (1-t)*c.1+t*p.1 = b.1 at eq1
    change (1-t)*c.2+t*p.2 = b.2 at eq2
    have hh : (1-t)*rayDet (p-b) (c-b) = 0 := by
      simp only [rayDet,Prod.fst_sub,Prod.snd_sub]
      linear_combination (p.1-b.1)*eq2 - (p.2-b.2)*eq1
    exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) h) hh

private theorem disk_center_avoiding {ι : Type*} [Finite ι] (p : ι → Plane)
    (b : Plane) (hbi : b ∈ unitOpenDisk) (hp : ∀ i, p i ≠ b) :
    ∃ c ∈ unitOpenDisk, c ≠ b ∧ ∀ i, rayDet (p i - b) (c-b) ≠ 0 := by
  let B : Set ℝ := Set.range (fun i => ((p i).2-b.2)/((p i).1-b.1))
  have hB : B.Finite := finite_range _
  have hBn : B ≠ univ := fun he => infinite_univ.not_finite (he ▸ hB)
  obtain ⟨m,hm⟩ := Set.nonempty_compl.2 hBn
  have hd (i : ι) : rayDet (p i-b) (1,m) ≠ 0 := by
    intro eq
    simp only [rayDet,Prod.fst_sub,Prod.snd_sub,mul_one] at eq
    by_cases h : (p i).1-b.1 = 0
    · exact hp i (Prod.ext (sub_eq_zero.mp h) (by rw [h,zero_mul] at eq; linarith))
    · exact hm ⟨i, (div_eq_iff h).mpr (by nlinarith)⟩
  let γ (s : ℝ) : Plane := (b.1+s,b.2+s*m)
  have hc : Continuous γ := by unfold γ; fun_prop
  have hon : IsOpen unitOpenDisk := by
    change IsOpen {x : Plane | x.1^2+x.2^2 < 1}
    exact isOpen_lt (by fun_prop) continuous_const
  have hz : γ 0 ∈ unitOpenDisk := by simpa [γ] using hbi
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hon.preimage hc) 0 hz
  have ht : ε / 2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  refine ⟨γ (ε/2),hball ht,?_,?_⟩
  · intro e
    have hh := congrArg Prod.fst e
    change b.1+ε/2=b.1 at hh
    linarith
  · intro i
    have he : rayDet (p i-b) (γ (ε/2)-b) = ε/2 * rayDet (p i-b) (1,m) := by
      simp only [rayDet,γ,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [he]
    exact mul_ne_zero (half_pos hε).ne' (hd i)

/-- In a punctured closed Jordan disk, the face center and every incident
arc can be chosen to avoid the puncture while keeping the original tips. -/
theorem JordanDisk.exists_interiorSpokes_avoiding
    (D : JordanDisk) {ι : Type*} [Finite ι] (tip : ι → Plane)
    (inj : Function.Injective tip) (on : ∀ i, tip i ∈ D.boundary)
    (b : Plane) (hb : b ∈ D.openDisk) :
    ∃ S : D.InteriorSpokes tip, S.center ≠ b ∧ ∀ i t, S.arc i t ≠ b := by
  classical
  obtain ⟨b',hbi,rfl⟩ := hb
  choose p hp htip using on
  have hne (i : ι) : (p i).val ≠ b'.val := by
    intro eq
    have hh : diskSq (p i).val = 1 := hp i
    rw [eq] at hh
    exact (ne_of_lt (show diskSq (b'.val) < 1 from hbi)) hh
  obtain ⟨c,hc,hcb,hdet⟩ := disk_center_avoiding (fun i => (p i).val) b'.val hbi hne
  let z : unitClosedDisk := ⟨c,show diskSq c ≤ 1 from le_of_lt (show diskSq c < 1 from hc)⟩
  let q (i : ι) (t : UnitInterval) : unitClosedDisk :=
    ⟨diskMix c (p i).val t.val,diskMix_interior_le hc (p i).property t⟩
  have start (i : ι) : q i intervalZero = z := Subtype.ext (by simp [q,diskMix,z,intervalZero])
  have finish (i : ι) : q i intervalOne = p i := Subtype.ext (by simp [q,diskMix,intervalOne])
  let S : D.InteriorSpokes tip := {
    center := D.map z
    center_mem := ⟨z,hc,rfl⟩
    arc := fun i t => D.map (q i t)
    start := fun i => congrArg D.map (start i)
    finish := fun i => (congrArg D.map (finish i)).trans (htip i)
    continuous := fun i => D.continuous.comp
      (((diskMix_continuous c (p i)).comp continuous_subtype_val).subtype_mk _)
    injective := fun i t u e => diskMix_equal_times hc (hp i) (hp i) t u
      (congrArg Subtype.val (D.injective e))
    inside := fun i t h => ⟨q i t,diskMix_strict hc (p i).property t.property.1
      (lt_of_le_of_ne t.property.2 (fun e => h (Subtype.ext e))),rfl⟩
    only_common_center := by
      intro i j ij t u e
      have eq := congrArg Subtype.val (D.injective e)
      have et := diskMix_equal_times hc (hp i) (hp j) t u eq
      subst u
      by_contra hn
      have ht : t.val ≠ 0 := fun h => hn ⟨Subtype.ext h,Subtype.ext h⟩
      have hh := diskMix_ratio ht eq
      rw [div_self ht] at hh
      have hpq : p i = p j := Subtype.ext (by simpa [diskMix] using hh)
      exact ij (inj ((htip i).symm.trans ((congrArg D.map hpq).trans (htip j)))) }
  exact ⟨S,fun e => hcb (congrArg Subtype.val (D.injective e)),fun i t e =>
    diskMix_ne_puncture (hdet i) (hne i) t.val (congrArg Subtype.val (D.injective e))⟩
end Q23.Repair
#print axioms Q23.Repair.JordanDisk.exists_interiorSpokes_avoiding
