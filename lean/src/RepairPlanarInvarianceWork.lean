import RepairPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Planar invariance of domain via covering-space phases

This module proves the topology input, not an extra assumption on Jordan disks.
For an injective map on a closed complex unit disk, suppose a nearby value `y`
is omitted. Three nonvanishing homotopies on its boundary successively give
continuous real phases for `f(z)-y`, `f(z)-f(0)`, and `f(z)-f(-z)`. The last
map is odd, which contradicts uniqueness of lifts for `Circle.exp`.

The only covering inputs are the proved mathlib declarations
`Circle.isCoveringMap_exp`, `IsCoveringMap.liftHomotopy_lifts`, and
`IsCoveringMap.const_of_comp`. No Jordan, Brouwer, degree, or no-retraction
statement is assumed. Small closed-disk charts then give an open map on every
open complex region, and the standard coordinate homeomorphism gives `Plane`.
-/

namespace Q23.Repair

noncomputable section

open Set Topology

namespace PlanarInvariance

/-- Radial projection, used only at nonzero complex numbers. -/
def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖ : ℂ)⁻¹ * z, by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_mul, norm_inv, Complex.norm_real, norm_norm, hz]⟩

theorem continuous_direction {X : Type*} [TopologicalSpace X] (g : X → ℂ)
    (hg : Continuous g) (h0 : ∀ x, g x ≠ 0) :
    Continuous (fun x => direction (g x) (h0 x)) := by
  apply Continuous.subtype_mk
  exact ((Complex.continuous_ofReal.comp hg.norm).inv₀
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h0 x)))).mul hg

@[simp] theorem direction_neg (z : ℂ) (hz : z ≠ 0) :
    direction (-z) (neg_ne_zero.mpr hz) = -direction z hz := by
  apply Circle.ext
  simp [direction]

/-- A real-valued continuous phase of a circle-valued map. -/
def HasLog (g : C(Circle, Circle)) : Prop :=
  ∃ l : C(Circle, ℝ), ∀ z, Circle.exp (l z) = g z

/-- Covering homotopy lifting transports a real phase from one end to the other. -/
theorem hasLog_end (H : C(unitInterval × Circle, Circle))
    (l : C(Circle, ℝ)) (h0 : ∀ z, H (0, z) = Circle.exp (l z)) :
    HasLog ⟨fun z => H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
  let L := Circle.isCoveringMap_exp.liftHomotopy H l h0
  refine ⟨⟨fun z => L (1, z), L.continuous.comp
    (continuous_const.prodMk continuous_id)⟩, fun z => ?_⟩
  exact congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H l h0) (1, z)

/-- An odd circle map has no continuous real phase.  The phase difference at
antipodes would be constant by uniqueness of covering lifts, and its own negative. -/
theorem odd_not_hasLog (g : C(Circle, Circle)) (ho : ∀ z, g (-z) = -g z) :
    ¬ HasLog g := by
  rintro ⟨l, hl⟩
  let d : Circle → ℝ := fun z => l (-z) - l z
  have hd : Continuous d := (l.continuous.comp continuous_neg).sub l.continuous
  have he (z : Circle) : Circle.exp (d z) = (-1 : Circle) := by
    simp only [d, Circle.exp_sub, hl, ho]
    apply Circle.ext
    simp
  have hc := Circle.isCoveringMap_exp.const_of_comp hd
    (fun z w => (he z).trans (he w).symm) (1 : Circle) (-1 : Circle)
  have hz : d 1 = 0 := by
    dsimp [d] at hc ⊢
    simp only [neg_neg] at hc
    linarith
  have hb := he 1
  rw [hz, Circle.exp_zero] at hb
  have := congrArg (fun z : Circle => (z : ℂ)) hb
  norm_num at this

/-- The parameter disk for the local argument, with its Euclidean norm. -/
abbrev Disk := Metric.closedBall (0 : ℂ) 1

def center : Disk := ⟨0, by simp⟩

def radial (t : unitInterval) (z : Circle) : Disk :=
  ⟨(t : ℝ) • (z : ℂ), by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg t.2.1, Circle.norm_coe, mul_one]
    exact t.2.2⟩

theorem continuous_radial : Continuous (fun p : unitInterval × Circle => radial p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)

@[simp] theorem radial_zero (z : Circle) : radial 0 z = center := by
  apply Subtype.ext
  simp [radial, center]

@[simp] theorem radial_one_coe (z : Circle) : (radial 1 z : ℂ) = z := by
  simp [radial]

/-- Explicit nonvanishing complex homotopies transport real phases. -/
theorem phase_transport (H : unitInterval × Circle → ℂ) (hc : Continuous H)
    (hne : ∀ p, H p ≠ 0) (l : C(Circle, ℝ))
    (hl : ∀ z, Circle.exp (l z) = direction (H (0, z)) (hne (0, z))) :
    ∃ m : C(Circle, ℝ), ∀ z,
      Circle.exp (m z) = direction (H (1, z)) (hne (1, z)) := by
  exact hasLog_end ⟨fun p => direction (H p) (hne p), continuous_direction H hc hne⟩
    l (fun z => (hl z).symm)

theorem antipodal_difference_ne_zero (f : Disk → ℂ) (hi : Function.Injective f)
    (z : Circle) : f (radial 1 z) - f (radial 1 (-z)) ≠ 0 := by
  intro h
  have he := congrArg (fun p : Disk => (p : ℂ)) (hi (sub_eq_zero.mp h))
  exact Circle.neg_ne_self z (Circle.ext (by simpa using he.symm))

/-- The antipodal difference of an embedded disk cannot have a real phase. -/
theorem antipodal_difference_not_hasLog (f : Disk → ℂ) (hf : Continuous f)
    (hi : Function.Injective f) :
    ¬ HasLog ⟨fun z => direction (f (radial 1 z) - f (radial 1 (-z)))
      (antipodal_difference_ne_zero f hi z),
      continuous_direction _
        ((hf.comp (continuous_radial.comp (continuous_const.prodMk continuous_id))).sub
          (hf.comp (continuous_radial.comp (continuous_const.prodMk continuous_neg)))) _⟩ := by
  apply odd_not_hasLog
  intro z
  change direction (f (radial 1 (-z)) - f (radial 1 (- -z)))
    (antipodal_difference_ne_zero f hi (-z)) =
      -direction (f (radial 1 z) - f (radial 1 (-z))) (antipodal_difference_ne_zero f hi z)
  simpa only [neg_neg, neg_sub] using
    direction_neg (f (radial 1 z) - f (radial 1 (-z))) (antipodal_difference_ne_zero f hi z)

/-- A compact boundary stays away from the embedded center. -/
theorem boundary_avoidance (f : Disk → ℂ) (hf : Continuous f)
    (hi : Function.Injective f) :
    ∃ ε > 0, ∀ y ∈ Metric.ball (f center) ε, ∀ z : Circle, f (radial 1 z) ≠ y := by
  let b : Circle → ℂ := fun z => f (radial 1 z)
  have hb : Continuous b := hf.comp
    (continuous_radial.comp (continuous_const.prodMk continuous_id))
  have hn : f center ∈ (Set.range b)ᶜ := by
    rintro ⟨z, hz⟩
    have he := congrArg (fun p : Disk => (p : ℂ)) (hi hz)
    exact Circle.coe_ne_zero z (by simpa [center] using he)
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp (isCompact_range hb).isClosed.isOpen_compl
    (f center) hn
  exact ⟨ε, hε, fun y hy z h => hs hy ⟨z, h⟩⟩

/-- Local planar degree argument. Its proof uses only radial homotopies and the
nonexistence of a phase for an odd circle map; no Jordan or Brouwer axiom. -/
theorem disk_center_mem_interior (f : Disk → ℂ) (hf : Continuous f)
    (hi : Function.Injective f) : f center ∈ interior (Set.range f) := by
  obtain ⟨ε, hε, havoid⟩ := boundary_avoidance f hf hi
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Metric.ball_mem_nhds (f center) hε)
  intro y hy
  by_contra hmiss
  have hmiss' (p : Disk) : f p - y ≠ 0 :=
    fun h => hmiss ⟨p, sub_eq_zero.mp h⟩
  -- If y were missing, contraction of the source disk gives a phase at its boundary.
  let H₀ : unitInterval × Circle → ℂ := fun p => f (radial p.1 p.2) - y
  have H₀c : Continuous H₀ := (hf.comp continuous_radial).sub continuous_const
  have H₀n : ∀ p, H₀ p ≠ 0 := fun p => hmiss' _
  let c := direction (f center - y) (hmiss' center)
  obtain ⟨l₁, hl₁⟩ := phase_transport H₀ H₀c H₀n
    (.const Circle (Complex.arg (c : ℂ))) (fun z => by
      simpa [H₀, c] using Circle.exp_arg c)
  -- Move the omitted value y to f(0), inside a ball missing the boundary image.
  let H₁ : unitInterval × Circle → ℂ := fun p =>
    f (radial 1 p.2) - (f center + (1 - (p.1 : ℝ)) • (y - f center))
  have H₁c : Continuous H₁ := by
    apply Continuous.sub
    · exact hf.comp (continuous_radial.comp (continuous_const.prodMk continuous_snd))
    · exact continuous_const.add ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
  have H₁n : ∀ p, H₁ p ≠ 0 := by
    intro p he
    apply havoid _ ((convex_ball (f center) ε).add_smul_sub_mem (t := 1 - (p.1 : ℝ))
      (Metric.mem_ball_self hε) hy ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩) p.2
    exact sub_eq_zero.mp he
  obtain ⟨l₂, hl₂⟩ := phase_transport H₁ H₁c H₁n l₁ (fun z => by
    simpa [H₁, H₀] using hl₁ z)
  -- Slide the second source point from 0 to the antipode. Injectivity avoids zero.
  let H₂ : unitInterval × Circle → ℂ := fun p =>
    f (radial 1 p.2) - f (radial p.1 (-p.2))
  have H₂c : Continuous H₂ := by
    exact (hf.comp (continuous_radial.comp (continuous_const.prodMk continuous_snd))).sub
      (hf.comp (continuous_radial.comp (continuous_fst.prodMk continuous_snd.neg)))
  have H₂n : ∀ p, H₂ p ≠ 0 := by
    rintro ⟨t, z⟩ he
    have hv := congrArg (fun p : Disk => (p : ℂ)) (hi (sub_eq_zero.mp he))
    have hn := congrArg norm hv
    have ht : (t : ℝ) = 1 := by
      simpa [radial, norm_smul, abs_of_nonneg t.2.1] using hn.symm
    exact Circle.neg_ne_self z (Circle.ext (by simpa [radial, ht] using hv.symm))
  obtain ⟨l₃, hl₃⟩ := phase_transport H₂ H₂c H₂n l₂ (fun z => by
    simpa [H₂, H₁] using hl₂ z)
  apply antipodal_difference_not_hasLog f hf hi
  exact ⟨l₃, hl₃⟩

/-- Rescaling a small closed disk inside each source neighborhood reduces
openness to the center theorem. -/
theorem complex_openMap (U : Set ℂ) (hU : IsOpen U) (f : U → ℂ)
    (hf : Continuous f) (hi : Function.Injective f) : IsOpenMap f := by
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hA : IsOpen (Subtype.val '' V : Set ℂ) := hU.isOpenMap_subtype_val V hV
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp hA (x : ℂ) ⟨x, hx, rfl⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hsmall (z : Disk) : (x : ℂ) + r • (z : ℂ) ∈ Subtype.val '' V := by
    apply hs
    rw [Metric.mem_ball, dist_eq_norm]
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      r * ‖(z : ℂ)‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.le
      _ < ε := by dsimp [r]; linarith
  let d : Disk → U := fun z => ⟨(x : ℂ) + r • (z : ℂ), by
    obtain ⟨q, hq, he⟩ := hsmall z
    exact he ▸ q.2⟩
  have hd : Continuous d := by
    apply Continuous.subtype_mk
    change Continuous (fun z : Disk => (x : ℂ) + r • (z : ℂ))
    fun_prop
  have hdi : Function.Injective d := by
    intro z w he
    apply Subtype.ext
    exact smul_right_injective ℂ hr.ne' (add_left_cancel (congrArg Subtype.val he))
  have hdV (z : Disk) : d z ∈ V := by
    obtain ⟨q, hq, he⟩ := hsmall z
    have he' : q = d z := Subtype.ext he
    simpa only [← he'] using hq
  have hdc : d center = x := by
    apply Subtype.ext
    simp [d, center]
  have hc := disk_center_mem_interior (f ∘ d) (hf.comp hd) (hi.comp hdi)
  have hsub : Set.range (f ∘ d) ⊆ f '' V := by
    rintro _ ⟨z, rfl⟩
    exact ⟨d z, hdV z, rfl⟩
  have hm := mem_interior_iff_mem_nhds.mp (interior_mono hsub hc)
  simpa only [Function.comp_apply, hdc] using hm

/-- Transport the complex-plane result through the standard real-coordinate
homeomorphism; the metric on `Plane` need not be Euclidean. -/
theorem plane_openMap (U : Set Plane) (hU : IsOpen U) (f : U → Plane)
    (hf : Continuous f) (hi : Function.Injective f) : IsOpenMap f := by
  let e : Plane ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  let W : Set ℂ := e.symm ⁻¹' U
  let d : W ≃ₜ U := e.symm.subtype (fun _ => Iff.rfl)
  let g : W → ℂ := e ∘ f ∘ d
  have hg : Continuous g := e.continuous.comp (hf.comp d.continuous)
  have hgi : Function.Injective g := e.injective.comp (hi.comp d.injective)
  have ho := complex_openMap W (hU.preimage e.symm.continuous) g hg hgi
  have hcomp := e.symm.isOpenMap.comp (ho.comp d.symm.isOpenMap)
  convert hcomp using 1
  funext x
  simp [g, Function.comp_def]

end PlanarInvariance

end

end Q23.Repair

#print axioms Q23.Repair.PlanarInvariance.hasLog_end
#print axioms Q23.Repair.PlanarInvariance.odd_not_hasLog
#print axioms Q23.Repair.PlanarInvariance.antipodal_difference_not_hasLog
#print axioms Q23.Repair.PlanarInvariance.boundary_avoidance
#print axioms Q23.Repair.PlanarInvariance.disk_center_mem_interior
#print axioms Q23.Repair.PlanarInvariance.complex_openMap
#print axioms Q23.Repair.PlanarInvariance.plane_openMap
