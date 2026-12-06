import SoftConvexData
import SoftConvexScalar

namespace Q23.ConvexMoment
noncomputable section

/-- Delete the distinguished Option coordinate. -/
def optionTail {ι : Type} [Fintype ι] :
    EuclideanSpace ℝ (Option ι) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun z := WithLp.toLp 2 (fun i => z (some i))
  map_add' z w := by ext i; rfl
  map_smul' c z := by ext i; rfl

/-- Insert the old coordinates with zero in the distinguished coordinate. -/
def optionTailEmbed {ι : Type} [Fintype ι] :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (Option ι) where
  toFun z := WithLp.toLp 2 (fun i => i.elim 0 z)
  map_add' z w := by ext i; cases i <;> simp
  map_smul' c z := by ext i; cases i <;> simp

/-- Affine insertion of a prescribed Bool vertex in the new coordinate. -/
def optionLift {ι : Type} [Fintype ι] (b : Bool) :
    EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ (Option ι) :=
  optionTailEmbed.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ ι)
    (WithLp.toLp 2 (fun i => i.elim (if b then (0 : ℝ) else 1) (fun _ => 0)))

@[simp] lemma optionTail_apply {ι : Type} [Fintype ι]
    (z : EuclideanSpace ℝ (Option ι)) (i : ι) : optionTail z i = z (some i) := rfl

@[simp] lemma optionLift_none {ι : Type} [Fintype ι] (b : Bool)
    (z : EuclideanSpace ℝ ι) : optionLift b z none = if b then 0 else 1 := by
  simp [optionLift, optionTailEmbed]

@[simp] lemma optionLift_some {ι : Type} [Fintype ι] (b : Bool)
    (z : EuclideanSpace ℝ ι) (i : ι) : optionLift b z (some i) = z i := by
  simp [optionLift, optionTailEmbed]

@[simp] lemma optionTail_vertex {ι : Type} [Fintype ι] (b : Bool) (x : ι → Bool) :
    optionTail (softClosedCoords (joinOption b x)) = softClosedCoords x := by
  ext i
  rfl

@[simp] lemma optionLift_vertex {ι : Type} [Fintype ι] (b : Bool) (x : ι → Bool) :
    optionLift b (softClosedCoords x) = softClosedCoords (joinOption b x) := by
  ext i
  cases i <;> simp [softClosedCoords, joinOption]

@[simp] lemma optionTail_lift {ι : Type} [Fintype ι] (b : Bool)
    (z : EuclideanSpace ℝ ι) : optionTail (optionLift b z) = z := by
  ext i
  simp

/-- A nearest point exists for every nonempty finite-vertex convex hull. -/
lemma vertexHull_nearest {ι : Type} [Fintype ι] (A : Set (ι → Bool))
    (hA : A.Nonempty) (x : ι → Bool) :
    ∃ z ∈ convexHull ℝ (softClosedCoords '' A),
      convexDistance x A = dist (softClosedCoords x) z := by
  have hfinite : (softClosedCoords '' A).Finite := (Set.toFinite A).image _
  have hne : (convexHull ℝ (softClosedCoords '' A)).Nonempty :=
    (hA.image softClosedCoords).mono (subset_convexHull ℝ _)
  exact (hfinite.isCompact_convexHull ℝ).exists_infDist_eq_dist hne _

/-- Projecting vertex sets gives exactly the union of their two sections. -/
lemma optionTail_vertex_image {ι : Type} [Fintype ι] (A : Set (Option ι → Bool)) :
    optionTail '' (softClosedCoords '' A) = softClosedCoords '' (optionProjection A) := by
  ext y
  constructor
  · rintro ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    let x : ι → Bool := fun i => ω (some i)
    have hj : joinOption (ω none) x = ω := by
      ext i; cases i <;> rfl
    have hs : x ∈ optionSection A (ω none) := by
      change joinOption (ω none) x ∈ A
      rw [hj]
      exact hω
    refine ⟨x, ?_, ?_⟩
    · change x ∈ optionSection A false ∪ optionSection A true
      cases hb : ω none with
      | false => exact Or.inl (by simpa [hb] using hs)
      | true => exact Or.inr (by simpa [hb] using hs)
    · ext i; rfl
  · rintro ⟨x, hx, rfl⟩
    change x ∈ optionSection A false ∪ optionSection A true at hx
    rcases hx with hx | hx
    · exact ⟨softClosedCoords (joinOption false x), ⟨joinOption false x, hx, rfl⟩,
        optionTail_vertex false x⟩
    · exact ⟨softClosedCoords (joinOption true x), ⟨joinOption true x, hx, rfl⟩,
        optionTail_vertex true x⟩

/-- Projection commutes with the finite vertex convex hull. -/
lemma optionTail_hull {ι : Type} [Fintype ι] (A : Set (Option ι → Bool)) :
    optionTail '' (convexHull ℝ (softClosedCoords '' A)) =
      convexHull ℝ (softClosedCoords '' (optionProjection A)) := by
  rw [optionTail.image_convexHull, optionTail_vertex_image]

/-- Lifting a point of a matching-section hull lands in the full hull. -/
lemma optionLift_hull {ι : Type} [Fintype ι] (A : Set (Option ι → Bool)) (b : Bool)
    {z : EuclideanSpace ℝ ι}
    (hz : z ∈ convexHull ℝ (softClosedCoords '' optionSection A b)) :
    optionLift b z ∈ convexHull ℝ (softClosedCoords '' A) := by
  have hsub : optionLift b '' (softClosedCoords '' optionSection A b) ⊆
      softClosedCoords '' A := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨joinOption b x, hx, (optionLift_vertex b x).symm⟩
  apply convexHull_mono hsub
  rw [← (optionLift b).image_convexHull]
  exact ⟨z, hz, rfl⟩

/-- Every point of the full vertex hull has new coordinate in `[0,1]`. -/
lemma optionHull_head_mem {ι : Type} [Fintype ι] (A : Set (Option ι → Bool))
    {z : EuclideanSpace ℝ (Option ι)} (hz : z ∈ convexHull ℝ (softClosedCoords '' A)) :
    z none ∈ Set.Icc (0 : ℝ) 1 := by
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Option ι) | z none ∈ Set.Icc (0 : ℝ) 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Set.mem_Icc] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1,
      mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg hb (sub_nonneg.mpr hy.2)]
  apply convexHull_min ?_ hconv hz
  rintro _ ⟨ω, hω, rfl⟩
  change (if ω none then (0 : ℝ) else 1) ∈ Set.Icc 0 1
  cases ω none <;> norm_num

/-- Pythagoras for the distinguished coordinate and the remaining coordinates. -/
lemma option_norm_sq {ι : Type} [Fintype ι] (z : EuclideanSpace ℝ (Option ι)) :
    ‖z‖ ^ 2 = (z none) ^ 2 + ‖optionTail z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_option]
  rfl

lemma optionProjection_nonempty {ι : Type} [Fintype ι] (A : Set (Option ι → Bool))
    (hA : A.Nonempty) : (optionProjection A).Nonempty := by
  obtain ⟨ω, hω⟩ := hA
  let x : ι → Bool := fun i => ω (some i)
  have hj : joinOption (ω none) x = ω := by ext i; cases i <;> rfl
  have hs : x ∈ optionSection A (ω none) := by
    change joinOption (ω none) x ∈ A
    rw [hj]
    exact hω
  refine ⟨x, ?_⟩
  change x ∈ optionSection A false ∪ optionSection A true
  cases hb : ω none with
  | false => exact Or.inl (by simpa [hb] using hs)
  | true => exact Or.inr (by simpa [hb] using hs)

/-- Lift a nearest point of the projected hull to the full vertex hull. -/
lemma optionProjection_nearest_lift {ι : Type} [Fintype ι]
    (A : Set (Option ι → Bool)) (hA : A.Nonempty) (x : ι → Bool) :
    ∃ w ∈ convexHull ℝ (softClosedCoords '' A),
      convexDistance x (optionProjection A) = dist (softClosedCoords x) (optionTail w) := by
  obtain ⟨v, hv, hvdist⟩ := vertexHull_nearest (optionProjection A)
    (optionProjection_nonempty A hA) x
  have hmem : v ∈ optionTail '' convexHull ℝ (softClosedCoords '' A) := by
    rw [optionTail_hull]
    exact hv
  obtain ⟨w, hw, hwv⟩ := hmem
  refine ⟨w, hw, ?_⟩
  rw [hwv]
  exact hvdist

set_option maxHeartbeats 1200000 in
/-- Euclidean convex-hull distance under the matching-section/projection split. -/
theorem option_distance_mix : OptionDistanceMix := by
  intro ι _ A b x θ hsection hθ0 hθ1
  have hA : A.Nonempty := by
    obtain ⟨y, hy⟩ := hsection
    exact ⟨joinOption b y, hy⟩
  obtain ⟨u, hu, husec⟩ := vertexHull_nearest (optionSection A b) hsection x
  obtain ⟨w, hw, hwproj⟩ := optionProjection_nearest_lift A hA x
  have hU := optionLift_hull A b hu
  let X : EuclideanSpace ℝ (Option ι) := softClosedCoords (joinOption b x)
  let z : EuclideanSpace ℝ (Option ι) := θ • optionLift b u + (1 - θ) • w
  have hθ' : 0 ≤ 1 - θ := by linarith
  have hz : z ∈ convexHull ℝ (softClosedCoords '' A) := by
    exact (convex_convexHull ℝ _) hU hw hθ0 hθ' (by ring)
  have hdist0 : Metric.infDist X (convexHull ℝ (softClosedCoords '' A)) ≤ dist X z :=
    Metric.infDist_le_dist_of_mem hz
  have hdist : convexDistance (joinOption b x) A ≤ ‖X - z‖ := by
    change Metric.infDist X (convexHull ℝ (softClosedCoords '' A)) ≤ ‖X - z‖
    simpa only [dist_eq_norm] using hdist0
  have hd0 : 0 ≤ convexDistance (joinOption b x) A := Metric.infDist_nonneg
  have hsq : (convexDistance (joinOption b x) A)^2 ≤ ‖X - z‖^2 := by
    nlinarith [norm_nonneg (X - z)]
  have hw0 := optionHull_head_mem A hw
  have hheadbase : |X none - w none| ≤ 1 := by
    change |(if b then (0 : ℝ) else 1) - w none| ≤ 1
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      rw [abs_le] <;> constructor <;> linarith [hw0.1, hw0.2]
  have hXhead : X none = optionLift b u none := by
    cases b <;> simp [X, softClosedCoords, joinOption]
  have hhead_eq : (X - z) none = (1 - θ) * (X none - w none) := by
    simp only [PiLp.sub_apply, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hXhead]
    ring
  have hhead : |(X - z) none| ≤ 1 - θ := by
    rw [hhead_eq, abs_mul, abs_of_nonneg hθ']
    nlinarith [mul_nonneg hθ' (sub_nonneg.mpr hheadbase)]
  have hheadsq : ((X - z) none)^2 ≤ (1 - θ)^2 := by
    have hb := abs_le.mp hhead
    nlinarith
  have htail_eq : optionTail (X - z) =
      θ • (softClosedCoords x - u) + (1 - θ) • (softClosedCoords x - optionTail w) := by
    rw [map_sub]
    simp only [X, z, map_add, map_smul, optionTail_vertex, optionTail_lift]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have htail : ‖optionTail (X - z)‖ ≤
      θ * convexDistance x (optionSection A b) +
        (1 - θ) * convexDistance x (optionProjection A) := by
    rw [htail_eq]
    calc
      _ ≤ ‖θ • (softClosedCoords x - u)‖ +
          ‖(1 - θ) • (softClosedCoords x - optionTail w)‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hθ0, abs_of_nonneg hθ', ← dist_eq_norm, ← dist_eq_norm,
          ← husec, ← hwproj]
  have hdsec : 0 ≤ convexDistance x (optionSection A b) := Metric.infDist_nonneg
  have hdproj : 0 ≤ convexDistance x (optionProjection A) := Metric.infDist_nonneg
  have htailSq : ‖optionTail (X - z)‖ ^ 2 ≤
      θ * (convexDistance x (optionSection A b)) ^ 2 +
        (1 - θ) * (convexDistance x (optionProjection A)) ^ 2 := by
    have hn := norm_nonneg (optionTail (X - z))
    have hweighted := Q23.convex_distance_weighted_square
      (convexDistance x (optionSection A b)) (convexDistance x (optionProjection A)) θ hθ0 hθ1
    nlinarith
  rw [option_norm_sq] at hsq
  linarith

/-- Projection-only geometry is needed also for nonempty zero-mass sections. -/
theorem option_distance_projection : OptionDistanceProjectionOnly := by
  intro ι _ A b x hA
  obtain ⟨w, hw, hnear⟩ := optionProjection_nearest_lift A hA x
  let X := softClosedCoords (joinOption b x)
  have hdist : convexDistance (joinOption b x) A ≤ ‖X - w‖ := by
    exact Metric.infDist_le_dist_of_mem hw
  have hd0 : 0 ≤ convexDistance (joinOption b x) A := Metric.infDist_nonneg
  have hsq : (convexDistance (joinOption b x) A)^2 ≤ ‖X - w‖^2 := by
    nlinarith [norm_nonneg (X - w)]
  have hw0 := optionHull_head_mem A hw
  have hhead : |X none - w none| ≤ 1 := by
    change |(if b then (0 : ℝ) else 1) - w none| ≤ 1
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      rw [abs_le] <;> constructor <;> linarith [hw0.1, hw0.2]
  have htail : ‖optionTail (X - w)‖ = convexDistance x (optionProjection A) := by
    rw [map_sub]
    change ‖optionTail (softClosedCoords (joinOption b x)) - optionTail w‖ = _
    rw [optionTail_vertex, ← dist_eq_norm, ← hnear]
  rw [option_norm_sq, htail] at hsq
  have hheadsq : (X none - w none)^2 ≤ 1 := by
    have := (abs_le.mp hhead)
    nlinarith
  simp only [PiLp.sub_apply] at hsq
  linarith

end
end Q23.ConvexMoment
#print axioms Q23.ConvexMoment.option_distance_mix
#print axioms Q23.ConvexMoment.option_distance_projection
