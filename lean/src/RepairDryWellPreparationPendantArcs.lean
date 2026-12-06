import RepairDryWellPreparationCollarChart

open Set Metric
namespace Q23.Repair

private def prepRay (p : Plane) (b : Bool) (s : ℝ) : Plane :=
  let t : ℝ := if b then s else 0
  ((1+s)*p.1-t*p.2,(1+s)*p.2+t*p.1)

private theorem prepRay_zero (p : Plane) (b : Bool) : prepRay p b 0 = p := by
  cases b <;> simp [prepRay]

private theorem prepRay_continuous (p : Plane) (b : Bool) : Continuous (prepRay p b) := by
  cases b <;> unfold prepRay <;> dsimp <;> fun_prop

private theorem prepRay_out (p : Plane) (hp : p ∈ unitCircle) (b : Bool)
    {s : ℝ} (h : 0 < s) : prepRay p b s ∉ unitClosedDisk := by
  change p.1^2+p.2^2=1 at hp
  let t : ℝ := if b then s else 0
  have hcalc : ((1+s)*p.1-t*p.2)^2 + ((1+s)*p.2+t*p.1)^2 = (1+s)^2+t^2 := by
    calc
      _ = ((1+s)^2+t^2)*(p.1^2+p.2^2) := by ring
      _ = _ := by rw [hp,mul_one]
  change ¬ (((1+s)*p.1-t*p.2)^2 + ((1+s)*p.2+t*p.1)^2 ≤ 1)
  rw [hcalc]
  nlinarith [sq_nonneg s,sq_nonneg t]

private theorem prepRay_inter (p : Plane) (hp : p ∈ unitCircle) (b c : Bool)
    (s t : ℝ) (h : prepRay p b s = prepRay p c t) :
    s = t ∧ (b ≠ c → s = 0) := by
  change p.1^2+p.2^2=1 at hp
  have dot (d : Bool) (u : ℝ) :
      (prepRay p d u).1*p.1+(prepRay p d u).2*p.2 = 1+u := by
    unfold prepRay
    calc
      _ = (1+u)*(p.1^2+p.2^2) := by ring
      _ = _ := by rw [hp,mul_one]
  have cross (d : Bool) (u : ℝ) :
      (prepRay p d u).2*p.1-(prepRay p d u).1*p.2 = if d then u else 0 := by
    unfold prepRay
    calc
      _ = (if d then u else 0)*(p.1^2+p.2^2) := by ring
      _ = _ := by rw [hp,mul_one]
  have hs : s = t := by
    have hh := (dot b s).symm.trans ((congrArg (fun z : Plane => z.1*p.1+z.2*p.2) h).trans (dot c t))
    linarith
  refine ⟨hs,?_⟩
  intro hne
  subst t
  have hh := (cross b s).symm.trans
    ((congrArg (fun z : Plane => z.2*p.1-z.1*p.2) h).trans (cross c s))
  cases b <;> cases c <;> simp_all

/-- A simultaneous pair of exterior leaves at each marked boundary point.
At a singleton branch both leaves can use the same old vertex: the arcs have
distinct exterior endpoints and meet each other only at their starts. -/
structure JordanDisk.PendantArcs (D : JordanDisk) {ι : Type*} (pos : ι → Plane) where
  arc : ι → Bool → UnitInterval → Plane
  starts : ∀ i b, arc i b intervalZero = pos i
  continuous : ∀ i b, Continuous (arc i b)
  injective : ∀ i b, Function.Injective (arc i b)
  outside : ∀ i b t, t ≠ intervalZero → arc i b t ∉ D.closedDisk
  only_common_start : ∀ i j b c t u,
    arc i b t = arc j c u → (i,b) ≠ (j,c) → i = j ∧ t = intervalZero ∧ u = intervalZero

theorem JordanDisk.exists_pendantArcs (D : JordanDisk) {ι : Type*} [Finite ι]
    (pos : ι → Plane) (hinj : Function.Injective pos) (hp : ∀ i, pos i ∈ D.boundary) :
    Nonempty (D.PendantArcs pos) := by
  classical
  obtain ⟨F,hcircle,hdisk⟩ := D.exists_unitCollarChart
  let p := fun i => F.symm (pos i)
  have hp' (i : ι) : p i ∈ unitCircle := by
    have hx := hp i
    rw [← hcircle] at hx
    obtain ⟨w,hw,hww⟩ := hx
    have hs : p i = w := by dsimp [p]; rw [← hww,F.symm_apply_apply]
    rwa [hs]
  have hpinj : Function.Injective p := F.symm.injective.comp hinj
  obtain ⟨U,hU,hd⟩ := (finite_range p).t2_separation
  have hr (i : ι) (b : Bool) : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ,
      |t| < ε → prepRay (p i) b t ∈ U (p i) := by
    obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp (hU (p i)).2 (p i) (hU (p i)).1
    have hc : ContinuousAt (prepRay (p i) b) 0 := (prepRay_continuous (p i) b).continuousAt
    obtain ⟨ε,hε,hclose⟩ := Metric.continuousAt_iff.mp hc ρ hρ
    refine ⟨ε,hε,?_⟩
    intro t ht
    apply hsub
    change dist (prepRay (p i) b t) (p i) < ρ
    have hdist : dist t 0 < ε := by simpa [Real.dist_eq] using ht
    simpa only [prepRay_zero] using hclose hdist
  choose δ hδ hnear using hr
  let ε := fun i => (min (δ i false) (δ i true))/2
  have hε (i : ι) : 0 < ε i := by
    dsimp [ε]
    exact half_pos (lt_min (hδ i false) (hδ i true))
  have hεlt (i : ι) (b : Bool) : ε i < δ i b := by
    have hm : min (δ i false) (δ i true) ≤ δ i b := by
      cases b
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hh := hδ i b
    dsimp [ε]
    linarith
  let a := fun i b (t : UnitInterval) => F (prepRay (p i) b (ε i*t.val))
  have takes (i : ι) (b : Bool) (t : UnitInterval) :
      prepRay (p i) b (ε i*t.val) ∈ U (p i) := by
    apply hnear
    rw [abs_of_nonneg (mul_nonneg (hε i).le t.property.1)]
    exact (mul_le_of_le_one_right (hε i).le t.property.2).trans_lt (hεlt i b)
  refine ⟨⟨a,?_,?_,?_,?_,?_⟩⟩
  · intro i b
    change F (prepRay (p i) b (ε i * 0)) = pos i
    rw [mul_zero,prepRay_zero]
    exact F.apply_symm_apply (pos i)
  · intro i b
    exact F.continuous.comp ((prepRay_continuous _ _).comp (continuous_const.mul continuous_subtype_val))
  · intro i b t u he
    have hs := (prepRay_inter (p i) (hp' i) b b _ _ (F.injective he)).1
    exact Subtype.ext ((mul_right_inj' (hε i).ne').mp hs)
  · intro i b t ht hx
    have htt : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
    apply prepRay_out (p i) (hp' i) b (mul_pos (hε i) htt)
    rw [← hdisk] at hx
    obtain ⟨w,hw,he⟩ := hx
    exact (F.injective he) ▸ hw
  · intro i j b c t u he hne
    have he' := F.injective he
    have hij : i = j := by
      by_contra hh
      have hdis := hd (mem_range_self i) (mem_range_self j) (fun h => hh (hpinj h))
      exact disjoint_left.mp hdis (takes i b t) (he'.symm ▸ takes j c u)
    subst j
    have hbc : b ≠ c := fun h => hne (Prod.ext rfl h)
    obtain ⟨hst,hs0⟩ := prepRay_inter (p i) (hp' i) b c _ _ he'
    have ht0 := (mul_eq_zero.mp (hs0 hbc)).resolve_left (hε i).ne'
    have hu0 := (mul_eq_zero.mp (hst.symm.trans (hs0 hbc))).resolve_left (hε i).ne'
    exact ⟨rfl,Subtype.ext ht0,Subtype.ext hu0⟩

#print axioms JordanDisk.exists_pendantArcs
end Q23.Repair
