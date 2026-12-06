import SoftConvexConcentration
import SoftEstimates
import Mathlib.MeasureTheory.Order.Group.Lattice

open MeasureTheory
namespace Q23
noncomputable section

abbrev SoftCoord (v : Vertex) (n : ℕ) := {e : Edge // e ∈ softRelevantEdges v n}

/-- The genuine finite-SAW log-sum-exp extension from closed indicators to ℝ. -/
def softRealLog (v : Vertex) (n : ℕ) (β : ℝ)
    (x : EuclideanSpace ℝ (SoftCoord v n)) : ℝ :=
  Real.log (∑ γ : SAW v n,
    Real.exp (-β * ∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then x e else 0))

/-- Convex analytic and distributional representation of the actual model.
No concentration estimate is assumed here. The last equality includes root
stationarity under the unconditioned environment measure. -/
def SoftModelConvexRepresentation : Prop :=
  ∀ (p β : ℝ), 0 < β → ∀ (v : Vertex) (n : ℕ), 1 ≤ n →
    Continuous (softRealLog v n β) ∧
    ConvexOn ℝ (softCube (SoftCoord v n)) (softRealLog v n β) ∧
    (∀ x ∈ softCube (SoftCoord v n), ∀ y ∈ softCube (SoftCoord v n),
      |softRealLog v n β x - softRealLog v n β y| ≤
        (β * Real.sqrt (n : ℝ)) * ‖x - y‖) ∧
    (∀ s : Set ℝ, MeasurableSet s →
      (Measure.pi (fun _ : SoftCoord v n => edgeMeasure p)).real
          {x : SoftCoord v n → Bool | softRealLog v n β (softClosedCoords x) ∈ s} =
        (percolationMeasure p).real {ω | softLog ω v n β ∈ s}) ∧
    (∫ x : SoftCoord v n → Bool, softRealLog v n β (softClosedCoords x)
        ∂(Measure.pi (fun _ : SoftCoord v n => edgeMeasure p))) =
      meanSoftLog p n β

/-- Finite log-sum-exp of affine forms: regularity and convexity on the cube. -/
def SoftAnalyticConvex : Prop :=
  ∀ (v : Vertex) (n : ℕ) (β : ℝ),
    Continuous (softRealLog v n β) ∧
    ConvexOn ℝ (softCube (SoftCoord v n)) (softRealLog v n β)

/-- Dimension-free Euclidean estimate for the actual rooted n-step paths. -/
def SoftAnalyticLipschitz : Prop :=
  ∀ (v : Vertex) (n : ℕ) (β : ℝ), 0 < β →
    ∀ x ∈ softCube (SoftCoord v n), ∀ y ∈ softCube (SoftCoord v n),
      |softRealLog v n β x - softRealLog v n β y| ≤
        (β * Real.sqrt (n : ℝ)) * ‖x - y‖

/-- Finite-coordinate law and expectation at the SAME root. This does not
assert a tail estimate, convexity, Lipschitzness or translation invariance. -/
def SoftFiniteModelLaw : Prop :=
  ∀ (p : ℝ) (v : Vertex) (n : ℕ) (β : ℝ),
    (∀ s : Set ℝ, MeasurableSet s →
      (Measure.pi (fun _ : SoftCoord v n => edgeMeasure p)).real
          {x : SoftCoord v n → Bool | softRealLog v n β (softClosedCoords x) ∈ s} =
        (percolationMeasure p).real {ω | softLog ω v n β ∈ s}) ∧
    (∫ x : SoftCoord v n → Bool, softRealLog v n β (softClosedCoords x)
        ∂(Measure.pi (fun _ : SoftCoord v n => edgeMeasure p))) =
      ∫ ω : Environment, softLog ω v n β ∂(percolationMeasure p)

/-- Root stationarity of the actual soft-model mean; p may be any real
because the existing edge law itself clamps to [0,1]. -/
def SoftMeanStationarity : Prop :=
  ∀ (p : ℝ) (v : Vertex) (n : ℕ) (β : ℝ),
    (∫ ω : Environment, softLog ω v n β ∂(percolationMeasure p)) =
      meanSoftLog p n β

/-! Finite log-sum-exp and genuine path incidence estimates. -/
namespace SoftAnalysis

variable {ι : Type} [Fintype ι] [Nonempty ι]

def lse (u : ι → ℝ) : ℝ := Real.log (∑ i, Real.exp (u i))

theorem exp_sum_pos (u : ι → ℝ) : 0 < ∑ i, Real.exp (u i) := by
  exact Finset.sum_pos' (fun i _ => (Real.exp_pos _).le)
    (by obtain ⟨i⟩ := ‹Nonempty ι›; exact ⟨i, Finset.mem_univ i, Real.exp_pos _⟩)

theorem lse_convex (u v : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lse (fun i => a * u i + b * v i) ≤ a * lse u + b * lse v := by
  let A := lse u
  let B := lse v
  have hA : Real.exp A = ∑ i, Real.exp (u i) := Real.exp_log (exp_sum_pos u)
  have hB : Real.exp B = ∑ i, Real.exp (v i) := Real.exp_log (exp_sum_pos v)
  have hsumA : (∑ i, Real.exp (u i - A)) = 1 := by
    simp_rw [Real.exp_sub, ← Finset.sum_div, hA, div_self (ne_of_gt (exp_sum_pos u))]
  have hsumB : (∑ i, Real.exp (v i - B)) = 1 := by
    simp_rw [Real.exp_sub, ← Finset.sum_div, hB, div_self (ne_of_gt (exp_sum_pos v))]
  have heach (i : ι) :
      Real.exp (a * (u i - A) + b * (v i - B)) ≤
        a * Real.exp (u i - A) + b * Real.exp (v i - B) := by
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hs : (∑ i, Real.exp (a * (u i - A) + b * (v i - B))) ≤ 1 := by
    calc
      _ ≤ ∑ i, (a * Real.exp (u i - A) + b * Real.exp (v i - B)) :=
        Finset.sum_le_sum (fun i _ => heach i)
      _ = 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumA, hsumB]; linarith
  have hfactor : (∑ i, Real.exp (a * u i + b * v i)) /
      Real.exp (a * A + b * B) =
      ∑ i, Real.exp (a * (u i - A) + b * (v i - B)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.exp_sub]
    congr 1
    ring
  have hZ : (∑ i, Real.exp (a * u i + b * v i)) ≤ Real.exp (a * A + b * B) := by
    apply (div_le_one (Real.exp_pos _)).mp
    rw [hfactor]
    exact hs
  exact (Real.log_le_iff_le_exp (exp_sum_pos _)).2 hZ

theorem lse_le_of_component_le (u v : ι → ℝ) (D : ℝ)
    (h : ∀ i, u i ≤ v i + D) : lse u ≤ lse v + D := by
  have hZ : (∑ i, Real.exp (u i)) ≤
      Real.exp D * (∑ i, Real.exp (v i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h i])
  have hlog := Real.log_le_log (exp_sum_pos u) hZ
  rw [Real.log_mul (ne_of_gt (Real.exp_pos D)) (ne_of_gt (exp_sum_pos v)), Real.log_exp] at hlog
  dsimp [lse]
  linarith

theorem lse_abs_le (u v : ι → ℝ) (D : ℝ)
    (h : ∀ i, |u i - v i| ≤ D) : |lse u - lse v| ≤ D := by
  apply abs_le.mpr
  constructor
  · have h' := lse_le_of_component_le v u D (fun i => by have := (abs_le.mp (h i)).1; linarith)
    linarith
  · have h' := lse_le_of_component_le u v D (fun i => by have := (abs_le.mp (h i)).2; linarith)
    linarith


def energy (v : Vertex) (n : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (SoftCoord v n))
    (γ : SAW v n) : ℝ := -β * ∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then x e else 0

instance saw_nonempty (v : Vertex) (n : ℕ) : Nonempty (SAW v n) := ⟨straightSAW v n⟩

theorem energy_linear (v : Vertex) (n : ℕ) (β a b : ℝ)
    (x y : EuclideanSpace ℝ (SoftCoord v n)) (γ : SAW v n) :
    energy v n β (a • x + b • y) γ = a * energy v n β x γ + b * energy v n β y γ := by
  classical
  unfold energy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hs : (∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then a * x e + b * y e else 0) =
      a * (∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then x e else 0) +
      b * (∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then y e else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    split_ifs <;> ring
  rw [hs]
  ring

theorem energy_continuous (v : Vertex) (n : ℕ) (β : ℝ) (γ : SAW v n) :
    Continuous (fun x => energy v n β x γ) := by
  classical
  unfold energy
  apply continuous_const.mul
  apply continuous_finset_sum
  intro e he
  by_cases h : e.val ∈ walkEdges γ
  · simp only [if_pos h]
    fun_prop
  · simp only [if_neg h]
    exact continuous_const

theorem realLog_eq_lse (v : Vertex) (n : ℕ) (β : ℝ)
    (x : EuclideanSpace ℝ (SoftCoord v n)) : softRealLog v n β x = lse (energy v n β x) := rfl

theorem log_continuous (v : Vertex) (n : ℕ) (β : ℝ) : Continuous (softRealLog v n β) := by
  have hc : Continuous (fun x => ∑ γ : SAW v n, Real.exp (energy v n β x γ)) := by
    apply continuous_finset_sum
    intro γ hγ
    exact Real.continuous_exp.comp (energy_continuous v n β γ)
  have hp : ∀ x, (∑ γ : SAW v n, Real.exp (energy v n β x γ)) ≠ 0 :=
    fun x => ne_of_gt (exp_sum_pos _)
  exact hc.log hp

theorem cube_convex (ι : Type) [Fintype ι] : Convex ℝ (softCube ι) := by
  intro x hx y hy a b ha hb hab e
  have hxe := hx e
  have hye := hy e
  simp only [Set.mem_Icc] at hxe hye ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

theorem analytic_convex : SoftAnalyticConvex := by
  intro v n β
  refine ⟨log_continuous v n β, cube_convex _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rw [realLog_eq_lse, realLog_eq_lse, realLog_eq_lse]
  have h := lse_convex (energy v n β x) (energy v n β y) a b ha hb hab
  have heq : energy v n β (a • x + b • y) =
      fun γ => a * energy v n β x γ + b * energy v n β y γ := by
    funext γ
    exact energy_linear v n β a b x y γ
  rw [heq]
  exact h


def incidence (v : Vertex) (n : ℕ) (γ : SAW v n) : EuclideanSpace ℝ (SoftCoord v n) :=
  WithLp.toLp 2 (fun e => if e.val ∈ walkEdges γ then (1 : ℝ) else 0)

theorem incidence_norm (v : Vertex) (n : ℕ) (γ : SAW v n) :
    ‖incidence v n γ‖ = Real.sqrt (n : ℝ) := by
  classical
  have hsubset : walkEdges γ ⊆ softRelevantEdges v n := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_univ γ, he⟩
  have hcard : (Finset.univ.filter (fun e : SoftCoord v n => e.val ∈ walkEdges γ)).card =
      (walkEdges γ).card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro a ha b hb hab
      exact Subtype.ext hab
    · intro e he
      exact ⟨⟨e, hsubset he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hnorm : ‖incidence v n γ‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [incidence, WithLp.ofLp_toLp, ite_pow, one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    rw [Finset.sum_boole, hcard, walkEdges_card]
  have h := congrArg Real.sqrt hnorm
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using h

theorem energy_difference_bound (v : Vertex) (n : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (x y : EuclideanSpace ℝ (SoftCoord v n)) (γ : SAW v n) :
    |(-β * ∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then x e else 0) -
       (-β * ∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then y e else 0)| ≤
      (β * Real.sqrt (n : ℝ)) * ‖x - y‖ := by
  classical
  let w := incidence v n γ
  have hinner : inner ℝ w (x - y) =
      ∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then x e - y e else 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro e he
    simp only [w, incidence, WithLp.ofLp_toLp, PiLp.sub_apply, real_inner_comm, RCLike.inner_apply]
    by_cases h : e.val ∈ walkEdges γ <;> simp [h]
  have hsum : (∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then x e else 0) -
      (∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then y e else 0) = inner ℝ w (x - y) := by
    rw [hinner, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : e.val ∈ walkEdges γ <;> simp [h]
  have hcs := abs_real_inner_le_norm w (x - y)
  rw [show ‖w‖ = Real.sqrt (n : ℝ) from incidence_norm v n γ] at hcs
  have heq : (-β * ∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then x e else 0) -
      (-β * ∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then y e else 0) =
      -β * inner ℝ w (x - y) := by rw [← hsum]; ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hβ]
  calc
    _ ≤ β * (Real.sqrt (n : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hcs hβ
    _ = _ := by ring


end SoftAnalysis

theorem soft_analytic_convex : SoftAnalyticConvex :=
  SoftAnalysis.analytic_convex

theorem soft_analytic_lipschitz : SoftAnalyticLipschitz := by
  intro v n β hβ x hx y hy
  rw [SoftAnalysis.realLog_eq_lse, SoftAnalysis.realLog_eq_lse]
  apply SoftAnalysis.lse_abs_le
  intro γ
  exact SoftAnalysis.energy_difference_bound v n β hβ.le x y γ

/-- The real edge energy is the actual number of closed walk edges on a Boolean environment. -/
theorem soft_coordinate_energy_eq_defect (ω : Environment) (v : Vertex) (n : ℕ)
    (γ : SAW v n) :
    (∑ e : SoftCoord v n, if e.val ∈ walkEdges γ then
      (softClosedCoords (softRestrict v n ω)) e else 0) =
      ((defectEdges ω γ).card : ℝ) := by
  classical
  have hsubset : walkEdges γ ⊆ softRelevantEdges v n := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_univ γ, he⟩
  have hfilter : (softRelevantEdges v n).filter (fun e => e ∈ walkEdges γ) = walkEdges γ := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsubset h, h⟩⟩
  calc
    _ = ∑ e ∈ softRelevantEdges v n,
        if e ∈ walkEdges γ then (if ω e then (0 : ℝ) else 1) else 0 := by
          apply Finset.sum_bij (fun e _ => e.val)
          · intro e _
            exact e.property
          · intro a _ b _ hab
            exact Subtype.ext hab
          · intro b hb
            exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
          · intro e _
            by_cases he : e.val ∈ walkEdges γ <;>
              simp [he, softClosedCoords, softRestrict]
    _ = ∑ e ∈ (softRelevantEdges v n).filter (fun e => e ∈ walkEdges γ),
        (if ω e then (0 : ℝ) else 1) := by rw [Finset.sum_filter]
    _ = ∑ e ∈ walkEdges γ, (if ω e then (0 : ℝ) else 1) := by rw [hfilter]
    _ = ((defectEdges ω γ).card : ℝ) := by
      unfold defectEdges
      rw [← Finset.sum_boole (fun e => ω e = false) (walkEdges γ)]
      apply Finset.sum_congr rfl
      intro e he
      cases h : ω e <;> simp [h]

/-- Restriction of the continuous extension gives the actual soft log. -/
theorem soft_boolean_extension (ω : Environment) (v : Vertex) (n : ℕ) (β : ℝ) :
    softRealLog v n β (softClosedCoords (softRestrict v n ω)) = softLog ω v n β := by
  classical
  unfold softRealLog softLog softPartition
  congr 1
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [soft_coordinate_energy_eq_defect ω v n γ]

/-- The genuine finite collection of relevant coordinates has the independent edge law. -/
theorem soft_relevant_coordinates_law (p : ℝ) (v : Vertex) (n : ℕ) :
    (percolationMeasure p).map (softRestrict v n) =
      Measure.pi (fun _ : SoftCoord v n => edgeMeasure p) := by
  have hr : softRestrict v n = (softRelevantEdges v n).restrict := by
    funext ω e
    rfl
  rw [hr]
  exact Measure.infinitePi_map_restrict (μ := fun _ : Edge => edgeMeasure p)
    (I := softRelevantEdges v n)

/-- Pushforward and Bochner integration of the actual finite-coordinate factor. -/
theorem soft_finite_model_law : SoftFiniteModelLaw := by
  classical
  intro p v n β
  let f : (SoftCoord v n → Bool) → ℝ := fun a => softRealLog v n β (softClosedCoords a)
  have hf : Measurable f := measurable_of_finite _
  have hr : Measurable (softRestrict v n) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply e.1
  have hmap := soft_relevant_coordinates_law p v n
  constructor
  · intro s hs
    have heq :
        (Measure.pi (fun _ : SoftCoord v n => edgeMeasure p)) (f ⁻¹' s) =
          (percolationMeasure p) {ω | softLog ω v n β ∈ s} := by
      rw [← hmap, Measure.map_apply hr (hf hs)]
      congr 1
      ext ω
      change f (softRestrict v n ω) ∈ s ↔ softLog ω v n β ∈ s
      dsimp [f]
      rw [soft_boolean_extension ω v n β]
    exact congrArg ENNReal.toReal heq
  · change (∫ x, f x ∂(Measure.pi (fun _ : SoftCoord v n => edgeMeasure p))) = _
    rw [← hmap, integral_map_of_stronglyMeasurable hr hf.stronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ω => soft_boolean_extension ω v n β)

/- Translation helpers below are adapted from the sibling project files
`Q23FoundationTranslation.lean`, `Q23SoftP2Basics.lean` and `Q23SoftDefs.lean`;
source SHA256 hashes and independent rechecking are in S03 outbox. -/
namespace SoftTranslation

theorem latticeAdj_translate (x y z : Vertex) :
    latticeAdj (x + z) (y + z) ↔ latticeAdj x y := by
  simp [latticeAdj, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

private theorem saw_ext {v : Vertex} {n : ℕ} (γ δ : SAW v n)
    (h : γ.vertices = δ.vertices) : γ = δ := by
  cases γ with
  | mk γv γs γa γi =>
    cases δ with
    | mk δv δs δa δi =>
      dsimp at h
      cases h
      rfl

def saw_translation (z v : Vertex) (n : ℕ) : SAW v n ≃ SAW (v + z) n where
  toFun γ :=
    { vertices := fun i => γ.vertices i + z
      start := by simpa only [γ.start]
      adjacent := by
        intro i
        exact (latticeAdj_translate (γ.vertices i.castSucc) (γ.vertices i.succ) z).2
          (γ.adjacent i)
      injective := by
        intro i j h
        exact γ.injective (add_right_cancel h) }
  invFun γ :=
    { vertices := fun i => γ.vertices i - z
      start := by simpa only [γ.start, add_sub_cancel_right]
      adjacent := by
        intro i
        apply (latticeAdj_translate (γ.vertices i.castSucc - z)
          (γ.vertices i.succ - z) z).1
        simpa only [sub_add_cancel] using γ.adjacent i
      injective := by
        intro i j h
        apply γ.injective
        have h' := congrArg (fun x : Vertex => x + z) h
        simpa only [sub_add_cancel] using h' }
  left_inv := by
    intro γ
    apply saw_ext
    funext i
    exact add_sub_cancel_right _ _
  right_inv := by
    intro γ
    apply saw_ext
    funext i
    exact sub_add_cancel _ _

def edge_translation (z : Vertex) : Edge ≃ Edge where
  toFun e := ⟨Sym2.map (fun x : Vertex => x + z) e.val, by
    rcases e with ⟨e, x, y, h, rfl⟩
    exact ⟨x + z, y + z, (latticeAdj_translate x y z).2 h, rfl⟩⟩
  invFun e := ⟨Sym2.map (fun x : Vertex => x - z) e.val, by
    rcases e with ⟨e, x, y, h, rfl⟩
    refine ⟨x - z, y - z, ?_, rfl⟩
    simpa only [sub_eq_add_neg] using
      (latticeAdj_translate x y (-z)).2 h⟩
  left_inv := by
    intro e
    apply Subtype.ext
    change Sym2.map (fun x : Vertex => x - z) (Sym2.map (fun x : Vertex => x + z) e.val) = e.val
    rw [Sym2.map_map]
    have hf : ((fun x : Vertex => x - z) ∘ (fun x : Vertex => x + z)) = id := by
      funext x
      simp
    rw [hf, Sym2.map_id]
    rfl
  right_inv := by
    intro e
    apply Subtype.ext
    change Sym2.map (fun x : Vertex => x + z) (Sym2.map (fun x : Vertex => x - z) e.val) = e.val
    rw [Sym2.map_map]
    have hf : ((fun x : Vertex => x + z) ∘ (fun x : Vertex => x - z)) = id := by
      funext x
      simp
    rw [hf, Sym2.map_id]
    rfl

theorem edge_translation_edgeOfAdjacent (z x y : Vertex) (h : latticeAdj x y) :
    edge_translation z (edgeOfAdjacent x y h) =
      edgeOfAdjacent (x + z) (y + z) ((latticeAdj_translate x y z).2 h) := by
  apply Subtype.ext
  rfl

def translateEnvironment (z : Vertex) (ω : Environment) : Environment :=
  fun e => ω (edge_translation z e)

theorem translate_measurePreserving (p : ℝ) (z : Vertex) :
    MeasurePreserving (translateEnvironment z)
      (percolationMeasure p) (percolationMeasure p) := by
  refine ⟨?_, ?_⟩
  · exact measurable_pi_iff.mpr (fun d => measurable_pi_apply (edge_translation z d))
  · exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Edge => edgeMeasure p) (edge_translation z).injective

theorem walkEdges_translate (z v : Vertex) (n : ℕ) (γ : SAW v n) :
    walkEdges ((saw_translation z v n) γ) =
      (walkEdges γ).image (edge_translation z) := by
  classical
  simp only [walkEdges, Finset.image_image]
  apply Finset.image_congr
  intro i hi
  exact (edge_translation_edgeOfAdjacent z (γ.vertices i.castSucc)
    (γ.vertices i.succ) (γ.adjacent i)).symm

theorem defectEdges_translate (z v : Vertex) (n : ℕ)
    (ω : Environment) (γ : SAW v n) :
    defectEdges ω ((saw_translation z v n) γ) =
      (defectEdges (translateEnvironment z ω) γ).image (edge_translation z) := by
  classical
  unfold defectEdges
  rw [walkEdges_translate]
  ext e
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hω⟩
    exact ⟨d, ⟨hd, hω⟩, rfl⟩
  · rintro ⟨d, ⟨hd, hω⟩, rfl⟩
    exact ⟨⟨d, hd, rfl⟩, hω⟩

theorem defect_card_translate (z v : Vertex) (n : ℕ)
    (ω : Environment) (γ : SAW v n) :
    (defectEdges (translateEnvironment z ω) γ).card =
      (defectEdges ω ((saw_translation z v n) γ)).card := by
  classical
  rw [defectEdges_translate]
  exact (Finset.card_image_of_injective _ (edge_translation z).injective).symm

theorem weight_sum_translate (z v : Vertex) (n : ℕ)
    (ω : Environment) (β : ℝ) :
    (∑ γ : SAW v n,
      Real.exp (-β * ((defectEdges (translateEnvironment z ω) γ).card : ℝ))) =
    (∑ γ : SAW (v + z) n,
      Real.exp (-β * ((defectEdges ω γ).card : ℝ))) := by
  classical
  apply Fintype.sum_equiv (saw_translation z v n)
  intro γ
  rw [defect_card_translate z v n ω γ]

end SoftTranslation

/-- The mean is root-independent under the actual unconditioned product law. -/
theorem soft_mean_stationarity : SoftMeanStationarity := by
  intro p v n β
  have hcov (ω : Environment) :
      softLog (SoftTranslation.translateEnvironment v ω) (0, 0) n β = softLog ω v n β := by
    have h := SoftTranslation.weight_sum_translate v (0 : Vertex) n ω β
    rw [zero_add] at h
    exact congrArg Real.log h
  have hpres := SoftTranslation.translate_measurePreserving p v
  have hmap :
      (∫ ω : Environment, softLog ω (0, 0) n β ∂percolationMeasure p) =
      ∫ ω : Environment, softLog (SoftTranslation.translateEnvironment v ω) (0, 0) n β
        ∂percolationMeasure p := by
    have h := integral_map (μ := percolationMeasure p) hpres.measurable.aemeasurable
      ((soft_log_measurable (0, 0) n β).aestronglyMeasurable)
    rw [hpres.map_eq] at h
    exact h
  unfold meanSoftLog
  calc
    (∫ ω : Environment, softLog ω v n β ∂percolationMeasure p) =
        ∫ ω : Environment, softLog (SoftTranslation.translateEnvironment v ω) (0, 0) n β
          ∂percolationMeasure p := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun ω => (hcov ω).symm)
    _ = ∫ ω : Environment, softLog ω (0, 0) n β ∂percolationMeasure p := hmap.symm

/-- Model representation composed from regularity, gradient control, finite
projection and stationarity; none of these assumptions is a tail estimate. -/
theorem soft_model_representation_of_four
    (ha : SoftAnalyticConvex) (hl : SoftAnalyticLipschitz)
    (hd : SoftFiniteModelLaw) (hm : SoftMeanStationarity) :
    SoftModelConvexRepresentation := by
  intro p β hβ v n hn
  obtain ⟨hcont, hconv⟩ := ha v n β
  obtain ⟨hdist, havg⟩ := hd p v n β
  refine ⟨hcont, hconv, hl v n β hβ, hdist, ?_⟩
  rw [havg, hm p v n β]

theorem soft_model_convex_representation : SoftModelConvexRepresentation :=
  soft_model_representation_of_four soft_analytic_convex soft_analytic_lipschitz
    soft_finite_model_law soft_mean_stationarity

/-- Lemma 5.1, actually composed from distinct probabilistic and analytic inputs. -/
theorem soft_concentration_of_split
    (hJS : FiniteBernoulliConvexConcentration)
    (hModel : SoftModelConvexRepresentation) : SoftConcentrationBound := by
  classical
  intro p β hβ v n hn t ht
  obtain ⟨hfcont, hfconv, hflip, hdist, hmean⟩ := hModel p β hβ v n hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hL : 0 < β * Real.sqrt (n : ℝ) := mul_pos hβ (Real.sqrt_pos.2 hnreal)
  have h := hJS (SoftCoord v n) (fun _ => edgeMeasure p) (softRealLog v n β)
    hfcont hfconv (β * Real.sqrt (n : ℝ)) t hL ht hflip
  rw [hmean] at h
  let s : Set ℝ := {z | |z - meanSoftLog p n β| > t}
  have hs : MeasurableSet s := by
    dsimp [s]
    exact measurableSet_lt measurable_const ((measurable_id.sub measurable_const).abs)
  have hdist' := hdist s hs
  change (Measure.pi (fun _ : SoftCoord v n => edgeMeasure p)).real
      {x : SoftCoord v n → Bool | |softRealLog v n β (softClosedCoords x) - meanSoftLog p n β| > t} =
    (percolationMeasure p).real {ω | |softLog ω v n β - meanSoftLog p n β| > t} at hdist'
  rw [← hdist']
  rw [mul_pow, Real.sq_sqrt (le_of_lt hnreal)] at h
  simpa only [mul_assoc] using h

/-- Biased Bernoulli, volume-free, mean-centered two-tail bound (5.3). -/
theorem soft_concentration : SoftConcentrationBound :=
  soft_concentration_of_split finite_bernoulli_convex_concentration
    soft_model_convex_representation

end
end Q23
#print axioms Q23.soft_coordinate_energy_eq_defect
#print axioms Q23.soft_boolean_extension
#print axioms Q23.soft_relevant_coordinates_law
#print axioms Q23.soft_finite_model_law
#print axioms Q23.SoftTranslation.translate_measurePreserving
#print axioms Q23.SoftTranslation.weight_sum_translate
#print axioms Q23.soft_mean_stationarity
#print axioms Q23.soft_concentration_of_split
#print axioms Q23.soft_model_convex_representation
#print axioms Q23.soft_concentration

#print axioms Q23.SoftAnalysis.lse_convex
#print axioms Q23.SoftAnalysis.incidence_norm
#print axioms Q23.soft_analytic_convex
#print axioms Q23.soft_analytic_lipschitz
