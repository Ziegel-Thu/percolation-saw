import RepairCircleFrontierRealize
import RepairCircleRayParityFrontier
import RepairUniformSupplyPatchActual
import RepairBandSupplyData
import RepairEndpointData
import RepairDualDecay
import Mathlib.Analysis.PSeries

open Filter MeasureTheory
open scoped BigOperators
namespace Q23.Repair

/-- The common local failure estimate furnished by planar crossing duality and
an O(L) union bound over starting dual vertices. -/
def LocalSupplyFailureBounds (p : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 1 ≤ L → 4 ∣ L → ∀ x : Vertex,
    percolationMeasure p (LocalOpenCircle x L)ᶜ ≤
      ENNReal.ofReal (C * (L : ℝ) * Real.exp (-c * (L : ℝ))) ∧
    ∀ dir : Fin 2, percolationMeasure p (LocalLongCrossing x L dir)ᶜ ≤
      ENNReal.ofReal (C * (L : ℝ) * Real.exp (-c * (L : ℝ)))

/-- Deterministic square-annulus duality interface, with the actual circle
event and a boundary-sized finite set of dual starts. -/
private def CircleFailureFiniteDualStarts : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L → 4 ∣ L → ∀ x : Vertex,
    ∃ T : Finset Vertex, T.card ≤ M*L ∧
      (LocalOpenCircle x L)ᶜ ⊆
        ⋃ v ∈ T, Q23.RepairPercolation.ClosedDualConnection v (L/4)

/-- The remaining parity step: the odd signed ray count at the certified
lattice polygon implies its central face lies strictly inside the actual disk. -/
private theorem circle_frontier_center_inside {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S) (D : JordanDisk)
    (htrace : P.trace = D.boundary) :
    ((x.1:ℝ)+1/2,(x.2:ℝ)+1/2) ∈ D.openDisk := by
  exact P.faceCenter_mem_openDisk D htrace

private theorem circle_open_of_face_separator (x : Vertex) (L : ℕ) (hL : 1 ≤ L)
    (h4 : 4 ∣ L) (ω : Environment) (S : CircleFaceSeparator x L ω) :
    ω ∈ LocalOpenCircle x L := by
  obtain ⟨P⟩ := S.certified_polygon_exists hL h4
  obtain ⟨D,htrace⟩ := P.exists_disk
  have hcenter := circle_frontier_center_inside P D htrace
  have hbox : ((x.1:ℝ)+1/2,(x.2:ℝ)+1/2) ∈ geometricBox (endpointVertexPoint x) L := by
    have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
    change |(x.1:ℝ)+1/2-(x.1:ℝ)| ≤ L ∧ |(x.2:ℝ)+1/2-(x.2:ℝ)| ≤ L
    rw [add_sub_cancel_left,add_sub_cancel_left,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    constructor <;> linarith
  exact ⟨P.toEndpointLatticeCircle D htrace,P.toEndpointLatticeCircle_isOpen D htrace,
    P.inner_of_center_inside D htrace _ hbox hcenter,P.outer_of_boundary D htrace⟩

private theorem circle_failure_finite_dual_starts_of_extraction
    (extract : ∀ (x : Vertex) (L : ℕ), 1 ≤ L → 4 ∣ L → ∀ ω : Environment,
      CircleFaceSeparator x L ω → ω ∈ LocalOpenCircle x L) :
    CircleFailureFiniteDualStarts := by
  classical
  refine ⟨16,by decide,?_⟩
  intro L hL h4 x
  refine ⟨circleSeedStarts x L,circleSeedStarts_card x L hL,?_⟩
  intro ω hfail
  by_contra hdual
  have hn (v : Vertex) (hv : v ∈ circleSeedStarts x L) :
      ω ∉ Q23.RepairPercolation.ClosedDualConnection v (L/4) := by
    intro h
    exact hdual (Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,h⟩⟩)
  obtain ⟨S⟩ := finite_circle_face_separator x L ω hn
  exact hfail (extract x L hL h4 ω S)

#print axioms circle_failure_finite_dual_starts_of_extraction

private theorem circle_failure_finite_dual_starts : CircleFailureFiniteDualStarts :=
  circle_failure_finite_dual_starts_of_extraction circle_open_of_face_separator

private theorem local_dual_finite_start_bound (p C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (L : ℕ) (hL : 1 ≤ L) (h4 : 4 ∣ L) (M : ℕ) (U : Set Environment)
    (hdecay : ∀ x : Vertex, ∀ r : ℕ, 1 ≤ r →
      percolationMeasure p (Q23.RepairPercolation.ClosedDualConnection x r) ≤
        ENNReal.ofReal (C * Real.exp (-c * (r : ℝ))))
    (T : Finset Vertex) (hT : T.card ≤ M*L)
    (hU : U ⊆ ⋃ v ∈ T, Q23.RepairPercolation.ClosedDualConnection v (L/4)) :
    percolationMeasure p U ≤ ENNReal.ofReal (((M:ℝ)*C) * (L:ℝ) * Real.exp (-(c/4)*(L:ℝ))) := by
  classical
  have hq : 1 ≤ L/4 := by
    obtain ⟨k,hk⟩ := h4
    omega
  have hcast : ((L/4 : ℕ) : ℝ) = (L : ℝ)/4 := by
    obtain ⟨k,hk⟩ := h4
    have hh : L/4 = k := by omega
    rw [hh,hk,Nat.cast_mul]
    norm_num
  let E := ENNReal.ofReal (C * Real.exp (-c * ((L/4 : ℕ) : ℝ)))
  have hE : 0 ≤ C * Real.exp (-c * ((L/4 : ℕ) : ℝ)) := by positivity
  have H : (T.card : ℝ) ≤ (M:ℝ)*(L:ℝ) := by exact_mod_cast hT
  calc
    percolationMeasure p U ≤ percolationMeasure p
      (⋃ v ∈ T, Q23.RepairPercolation.ClosedDualConnection v (L/4)) := measure_mono hU
    _ ≤ ∑ v ∈ T, percolationMeasure p (Q23.RepairPercolation.ClosedDualConnection v (L/4)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ T, E := Finset.sum_le_sum fun v _ => hdecay v _ hq
    _ = (T.card : ENNReal) * E := by simp [nsmul_eq_mul]
    _ = ENNReal.ofReal ((T.card : ℝ) * (C * Real.exp (-c * ((L/4 : ℕ) : ℝ)))) := by
      unfold E
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ T.card),ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [hcast,show -c * ((L : ℝ)/4) = -(c/4)*(L:ℝ) by ring]
      calc
        _ ≤ ((M:ℝ)*(L:ℝ)) * (C * Real.exp (-(c/4)*(L:ℝ))) :=
          mul_le_mul_of_nonneg_right H (by positivity)
        _ = _ := by ring

#print axioms local_dual_finite_start_bound

/-- Measure conversion and exponent are common; the two separate geometry
leaves have no assumptions about Bernoulli measures or decay. -/
private theorem local_failure_bounds_of_dual_decay_with_circle_cover (p : ℝ)
    (hdecay : Q23.RepairPercolation.ClosedDualDecayBound p)
    (hcircle : CircleFailureFiniteDualStarts) : LocalSupplyFailureBounds p := by
  obtain ⟨C,c,hC,hc,hdecay⟩ := hdecay
  obtain ⟨M,hm,hA⟩ := hcircle
  obtain ⟨N,hn,hR⟩ := rectangle_failure_finite_dual_starts
  let B : ℕ := max M N
  have hB : 0 < B := hm.trans_le (le_max_left _ _)
  refine ⟨(B:ℝ)*C,c/4,by positivity,by positivity,?_⟩
  intro L hL h4 x
  obtain ⟨T,hT,hcover⟩ := hA L hL h4 x
  refine ⟨local_dual_finite_start_bound p C c hC hc L hL h4 B _ hdecay T
    (hT.trans (Nat.mul_le_mul_right _ (le_max_left _ _))) hcover,?_⟩
  intro dir
  obtain ⟨T,hT,hcover⟩ := hR L hL h4 x dir
  exact local_dual_finite_start_bound p C c hC hc L hL h4 B _ hdecay T
    (hT.trans (Nat.mul_le_mul_right _ (le_max_right _ _))) hcover

#print axioms local_failure_bounds_of_dual_decay_with_circle_cover

theorem local_failure_bounds_of_dual_decay (p : ℝ)
    (hdecay : Q23.RepairPercolation.ClosedDualDecayBound p) : LocalSupplyFailureBounds p :=
  local_failure_bounds_of_dual_decay_with_circle_cover p hdecay circle_failure_finite_dual_starts

/-- The finite lattice box of possible centers. -/
private noncomputable def localGoodCenters (n : ℕ) : Finset Vertex :=
  let s := Finset.Icc (-(5 * (n : ℤ))) (5 * (n : ℤ))
  s.product s

/-- Every required center lies in this finite box. -/
private lemma localGood_mem_centers (n : ℕ) (x : Vertex)
    (hx : x ∈ box (0, 0) (5 * (n : ℝ))) : x ∈ localGoodCenters n := by
  have hx' : |(x.1 : ℝ)| ≤ 5 * (n : ℝ) ∧ |(x.2 : ℝ)| ≤ 5 * (n : ℝ) := by
    simpa [box] using hx
  have h1 := abs_le.mp hx'.1
  have h2 := abs_le.mp hx'.2
  have hl1 : -(5 * (n : ℤ)) ≤ x.1 := by exact_mod_cast h1.1
  have hu1 : x.1 ≤ 5 * (n : ℤ) := by exact_mod_cast h1.2
  have hl2 : -(5 * (n : ℤ)) ≤ x.2 := by exact_mod_cast h2.1
  have hu2 : x.2 ≤ 5 * (n : ℤ) := by exact_mod_cast h2.2
  simp [localGoodCenters, hl1, hu1, hl2, hu2]

/-- The center box has exactly (10n+1)² lattice points. -/
private lemma localGood_card_centers (n : ℕ) : (localGoodCenters n).card = (10 * n + 1)^2 := by
  have hi : (5 * (n : ℤ) + 1 - -(5 * (n : ℤ))).toNat = 10 * n + 1 := by
    have he : 5 * (n : ℤ) + 1 - -(5 * (n : ℤ)) = ((10 * n + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  simp only [localGoodCenters, Finset.product_eq_sprod, Finset.card_product, Int.card_Icc, hi, pow_two]

/-- Subadditivity over the finite centers and three local requirements. -/
private lemma localGood_union_bound (p : ℝ) (C c a : ℝ) (n : ℕ)
    (hlocal : ∀ x : Vertex,
      percolationMeasure p (LocalOpenCircle x (localSupplyScale a n))ᶜ ≤
        ENNReal.ofReal (C * (localSupplyScale a n : ℝ) * Real.exp (-c * (localSupplyScale a n : ℝ))) ∧
      ∀ dir : Fin 2, percolationMeasure p (LocalLongCrossing x (localSupplyScale a n) dir)ᶜ ≤
        ENNReal.ofReal (C * (localSupplyScale a n : ℝ) * Real.exp (-c * (localSupplyScale a n : ℝ)))) :
    percolationMeasure p (CommonLocalGood a n)ᶜ ≤
      ((localGoodCenters n).card : ENNReal) *
        (3 * ENNReal.ofReal (C * (localSupplyScale a n : ℝ) * Real.exp (-c * (localSupplyScale a n : ℝ)))) := by
  classical
  let B : ENNReal := ENNReal.ofReal (C * (localSupplyScale a n : ℝ) * Real.exp (-c * (localSupplyScale a n : ℝ)))
  let F : Vertex → Set Environment := fun x => (LocalOpenCircle x (localSupplyScale a n))ᶜ ∪
    ⋃ dir : Fin 2, (LocalLongCrossing x (localSupplyScale a n) dir)ᶜ
  have hsub : (CommonLocalGood a n)ᶜ ⊆ ⋃ x ∈ localGoodCenters n, F x := by
    intro ω hω
    simp only [Set.mem_compl_iff, CommonLocalGood, Set.mem_setOf_eq] at hω
    push Not at hω
    obtain ⟨x, hx, hbad⟩ := hω
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨localGood_mem_centers n x hx, ?_⟩⟩
    by_cases hc : ω ∈ LocalOpenCircle x (localSupplyScale a n)
    · obtain ⟨dir, hd⟩ := hbad hc
      exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨dir, hd⟩)
    · exact Set.mem_union_left _ hc
  have hF (x : Vertex) : percolationMeasure p (F x) ≤ 3 * B := by
    calc
      _ ≤ percolationMeasure p (LocalOpenCircle x (localSupplyScale a n))ᶜ +
        ∑ dir : Fin 2, percolationMeasure p (LocalLongCrossing x (localSupplyScale a n) dir)ᶜ := by
          apply (measure_union_le _ _).trans
          gcongr
          exact measure_iUnion_fintype_le _ _
      _ ≤ B + ∑ _dir : Fin 2, B := add_le_add (hlocal x).1 (Finset.sum_le_sum fun dir _ => (hlocal x).2 dir)
      _ = 3 * B := by simp; ring
  calc
    _ ≤ percolationMeasure p (⋃ x ∈ localGoodCenters n, F x) := measure_mono hsub
    _ ≤ ∑ x ∈ localGoodCenters n, percolationMeasure p (F x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ localGoodCenters n, 3 * B := Finset.sum_le_sum fun x _ => hF x
    _ = _ := by simp [nsmul_eq_mul, B]

/-- The rounded scale is positive, divisible by four, and has logarithmic lower and linear upper bounds. -/
private lemma localGood_scale_bounds (a : ℝ) (ha : 0 < a) (n : ℕ) :
    1 ≤ localSupplyScale a n ∧ 4 ∣ localSupplyScale a n ∧
    a * Real.log ((n : ℝ) + 2) ≤ (localSupplyScale a n : ℝ) ∧
    (localSupplyScale a n : ℝ) ≤ (a + 4) * ((n : ℝ) + 2) := by
  have hx : (1 : ℝ) < (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hxpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hl : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos hx
  have hcpos : (0 : ℝ) < a * Real.log ((n : ℝ) + 2) / 4 := by positivity
  have hceilpos : 1 ≤ ⌈a * Real.log ((n : ℝ) + 2) / 4⌉₊ := Nat.ceil_pos.mpr hcpos
  have hceilmin := Nat.le_ceil (a * Real.log ((n : ℝ) + 2) / 4)
  have hceilmax := Nat.ceil_lt_add_one hcpos.le
  have hlogmax := Real.log_le_sub_one_of_pos hxpos
  have hscalelo : a * Real.log ((n : ℝ) + 2) ≤ (localSupplyScale a n : ℝ) := by
    simp only [localSupplyScale, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hscalehi : (localSupplyScale a n : ℝ) ≤ (a + 4) * ((n : ℝ) + 2) := by
    simp only [localSupplyScale, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_nonneg ha.le (show ((n : ℝ) + 2) - Real.log ((n : ℝ) + 2) ≥ 0 by linarith)]
  exact ⟨by simp only [localSupplyScale]; omega, by simp [localSupplyScale], hscalelo, hscalehi⟩

/-- Choosing c*a at least six yields a uniformly summable inverse-cube majorant. -/
private lemma localGood_summable_real_bound (C c a : ℝ) (hC : 0 < C) (hc : 0 < c) (ha : 0 < a)
    (hca : 6 ≤ c * a) (n : ℕ) :
    (((localGoodCenters n).card : ℝ) *
      (3 * (C * (localSupplyScale a n : ℝ) * Real.exp (-c * (localSupplyScale a n : ℝ))))) ≤
      (300 * C * (a + 4)) / ((n : ℝ) + 2) ^ 3 := by
  let x : ℝ := (n : ℝ) + 2
  let L : ℝ := (localSupplyScale a n : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hscale := localGood_scale_bounds a ha n
  have hLlo : a * Real.log x ≤ L := hscale.2.2.1
  have hLhi : L ≤ (a + 4) * x := hscale.2.2.2
  have hLex : 0 ≤ L := by dsimp [L]; positivity
  have harg : -c * L ≤ -(6 * Real.log x) := by
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hLlo),
      mul_nonneg hl (sub_nonneg.mpr hca)]
  have hexp : Real.exp (-c * L) ≤ 1 / x ^ 6 := by
    calc
      _ ≤ Real.exp (-(6 * Real.log x)) := Real.exp_le_exp.mpr harg
      _ = 1 / x ^ 6 := by
        have he : Real.exp (6 * Real.log x) = x ^ 6 := by
          simpa only [Nat.cast_ofNat, Real.exp_log hxpos] using Real.exp_nat_mul (Real.log x) 6
        rw [Real.exp_neg, he, one_div]
  have hcent : ((localGoodCenters n).card : ℝ) ≤ 100 * x ^ 2 := by
    rw [localGood_card_centers]
    push_cast
    dsimp [x]
    nlinarith [sq_nonneg ((n : ℝ) + 2)]
  calc
    _ ≤ (100 * x ^ 2) * (3 * (C * ((a + 4) * x) * (1 / x ^ 6))) := by
      gcongr
    _ = (300 * C * (a + 4)) / x ^ 3 := by
      field_simp
      ring

/-- The finite-center union-bound/analytic part ONLY: choose the logarithmic
scale so that failures of the actual common event form a summable sequence. -/
theorem commonLocalGood_failure_sum (p : ℝ) (hb : LocalSupplyFailureBounds p) :
    ∃ a : ℝ, 0 < a ∧
      (∑' n : ℕ, percolationMeasure p (CommonLocalGood a n)ᶜ) ≠ ⊤ := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hb
  let a : ℝ := 6 / c
  have ha : 0 < a := by dsimp [a]; positivity
  have hca : 6 ≤ c * a := by dsimp [a]; field_simp; norm_num
  refine ⟨a, ha, ?_⟩
  have hprob (n : ℕ) : percolationMeasure p (CommonLocalGood a n)ᶜ ≤
      ENNReal.ofReal ((300 * C * (a + 4)) / ((n : ℝ) + 2) ^ 3) := by
    have hscale := localGood_scale_bounds a ha n
    have hloc := hbound (localSupplyScale a n) hscale.1 hscale.2.1
    calc
      _ ≤ ((localGoodCenters n).card : ENNReal) *
          (3 * ENNReal.ofReal (C * (localSupplyScale a n : ℝ) * Real.exp (-c * (localSupplyScale a n : ℝ)))) :=
        localGood_union_bound p C c a n hloc
      _ = ENNReal.ofReal (((localGoodCenters n).card : ℝ) *
          (3 * (C * (localSupplyScale a n : ℝ) * Real.exp (-c * (localSupplyScale a n : ℝ))))) := by
        symm
        calc
          _ = ENNReal.ofReal ((localGoodCenters n).card : ℝ) *
              ENNReal.ofReal (3 * (C * (localSupplyScale a n : ℝ) * Real.exp (-c * (localSupplyScale a n : ℝ)))) :=
            ENNReal.ofReal_mul (by positivity)
          _ = _ := by
            rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (p := (3 : ℝ)) (by norm_num)]
            norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (localGood_summable_real_bound C c a hC hc ha hca n)
  have hs : Summable (fun n : ℕ => (300 * C * (a + 4)) / ((n : ℝ) + 2) ^ 3) := by
    have hs0 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (3 : ℕ))
    have hs1 := (summable_nat_add_iff 2).mpr hs0
    have hs2 := hs1.mul_left (300 * C * (a + 4))
    apply hs2.congr
    intro n
    simp only [Nat.cast_add, Nat.cast_ofNat]
    ring
  exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hprob)


/-- Finite-center union bound, logarithmic scale choice, summability and the
first Borel–Cantelli lemma; no independence between local events is required. -/
theorem commonLocalGood_ae_of_failure_bounds (p : ℝ) (hb : LocalSupplyFailureBounds p) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂percolationMeasure p,
      ∀ᶠ n : ℕ in atTop, ω ∈ CommonLocalGood a n := by
  obtain ⟨a, ha, hsum⟩ := commonLocalGood_failure_sum p hb
  refine ⟨a, ha, ?_⟩
  simpa only [Set.notMem_compl_iff] using (ae_eventually_notMem hsum)

/-- Actual probability-side combination used in Lemma 4.1 and sharing the
SAME closed-dual decay theorem as interface A. -/
theorem commonLocalGood_ae (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂percolationMeasure p,
      ∀ᶠ n : ℕ in atTop, ω ∈ CommonLocalGood a n := by
  exact commonLocalGood_ae_of_failure_bounds p (local_failure_bounds_of_dual_decay p
    (Q23.RepairPercolation.closedDual_subcritical_decay p hp_lower hp_upper))

/-- The named geometric child: build the physical nested circles and rails
on the prescribed finite coarse patch. The parent handles only uniform
coverage, scales and the eventual radius budget. -/
private theorem uniform_supply_patch_lift : UniformSupplyPatchLift := by
  exact uniform_supply_patch_lift_actual

/-- Deterministic coarse-grid connector, vertex-tree and lifting construction
from §4.1. All centers and real H are covered deterministically. -/
theorem uniform_supply_of_commonLocalGood (a B₀ : ℝ) (ha : 0 < a) (hB₀ : 0 < B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ω : Environment,
      ω ∈ CommonLocalGood a n → UniformBandSupplyAt ω C B₀ n := by
  exact uniform_supply_of_commonLocalGood_of_patch_lift a B₀ ha hB₀ uniform_supply_patch_lift

#print axioms circle_open_of_face_separator
#print axioms circle_failure_finite_dual_starts

end Q23.Repair

#print axioms Q23.Repair.rectangle_failure_finite_dual_starts
#print axioms Q23.Repair.local_failure_bounds_of_dual_decay
#print axioms Q23.Repair.commonLocalGood_failure_sum
#print axioms Q23.Repair.commonLocalGood_ae
#print axioms Q23.Repair.uniform_supply_of_commonLocalGood

