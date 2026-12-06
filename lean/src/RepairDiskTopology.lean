import RepairDiskCompact
import RepairPlanarInvariance

namespace Q23.Repair

theorem unitOpenDisk_isOpen : IsOpen unitOpenDisk :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

/-- Actual restriction-to-open-unit-disk combination; the only deep input is
the separately named planar invariance-of-domain theorem, still to be proved. -/
theorem JordanDisk.openDisk_isOpen (D : JordanDisk) : IsOpen D.openDisk := by
  let inc : unitOpenDisk → unitClosedDisk := fun u => ⟨u.val, by
    change u.val.1 ^ 2 + u.val.2 ^ 2 ≤ 1
    exact le_of_lt u.property⟩
  have hc : Continuous inc :=
    (continuous_subtype_val : Continuous (fun u : unitOpenDisk => u.val)).subtype_mk
      (fun u => (inc u).property)
  have hi : Function.Injective inc := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun t : unitClosedDisk => t.val) h
  let f : unitOpenDisk → Plane := fun u => D.map (inc u)
  have hf : Continuous f := D.continuous.comp hc
  have hfi : Function.Injective f := D.injective.comp hi
  have hopen := planar_invariance_of_domain unitOpenDisk unitOpenDisk_isOpen f hf hfi
  have hrange : Set.range f = D.openDisk := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨inc u, u.property, rfl⟩
    · rintro ⟨u, hu, hup⟩
      exact ⟨⟨u.val, hu⟩, hup⟩
  rw [← hrange]
  exact hopen.isOpen_range

/-- Elementary injectivity/unit-disk classification, independent of invariance
of domain: the parameterized circle is exactly closed image minus open image. -/
theorem JordanDisk.boundary_eq_closed_sdiff_open (D : JordanDisk) :
    D.boundary = D.closedDisk \ D.openDisk := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, rfl⟩, ?_⟩
    rintro ⟨v, hv, hvm⟩
    have hvu : v = u := D.injective hvm
    subst v
    change u.val.1 ^ 2 + u.val.2 ^ 2 = 1 at hu
    change u.val.1 ^ 2 + u.val.2 ^ 2 < 1 at hv
    linarith
  · rintro ⟨⟨u, rfl⟩, hnot⟩
    have hnu : ¬ u.val.1 ^ 2 + u.val.2 ^ 2 < 1 := by
      intro hlt
      exact hnot ⟨u, hlt, rfl⟩
    exact ⟨u, le_antisymm u.property (le_of_not_gt hnu), rfl⟩

/-- The exterior-case interface only needs this frontier inclusion. It follows
from true image closedness, open-interior inclusion and parameter classification;
no separate Jordan separation axiom is introduced. -/
theorem JordanDisk.frontier_closedDisk_subset_boundary (D : JordanDisk) :
    frontier D.closedDisk ⊆ D.boundary := by
  intro p hp
  change p ∈ closure D.closedDisk ∧ p ∉ interior D.closedDisk at hp
  rw [D.boundary_eq_closed_sdiff_open]
  refine ⟨?_, ?_⟩
  · simpa only [D.closedDisk_isClosed.closure_eq] using hp.1
  · intro hopen
    have hsub : D.openDisk ⊆ D.closedDisk := by
      rintro q ⟨u, _hu, huq⟩
      exact ⟨u, huq⟩
    apply hp.2
    apply interior_mono hsub
    simpa only [D.openDisk_isOpen.interior_eq] using hopen

open Filter in
open scoped Topology in
/-- Density of the open parameter disk in its closed disk, transported by the
continuous parameterization. This needs no invariance-of-domain theorem. -/
theorem JordanDisk.closure_openDisk (D : JordanDisk) :
    closure D.openDisk = D.closedDisk := by
  apply Set.Subset.antisymm
  · apply closure_minimal ?_ D.closedDisk_isClosed
    rintro y ⟨u, hu, rfl⟩
    exact ⟨u, rfl⟩
  · rintro y ⟨u, rfl⟩
    let t : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
    have ht0 (n : ℕ) : 0 ≤ t n := by
      have hd : 0 < (n : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) ≤ n := by positivity
      have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one₀ hd).2 (by linarith)
      dsimp [t]
      linarith
    have ht1 (n : ℕ) : t n < 1 := by
      have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [t]
      linarith
    have hin (n : ℕ) : (t n * u.val.1, t n * u.val.2) ∈ unitOpenDisk := by
      change (t n * u.val.1)^2 + (t n * u.val.2)^2 < 1
      calc
        _ = (t n)^2 * (u.val.1^2 + u.val.2^2) := by ring
        _ ≤ (t n)^2 * 1 := mul_le_mul_of_nonneg_left u.property (sq_nonneg _)
        _ < 1 := by nlinarith [ht0 n, ht1 n]
    let us : ℕ → unitClosedDisk := fun n =>
      ⟨(t n * u.val.1, t n * u.val.2), by
        have h := hin n
        change (t n * u.val.1)^2 + (t n * u.val.2)^2 < 1 at h
        exact h.le⟩
    have ht : Tendsto t atTop (𝓝 1) := by
      have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [t] using (tendsto_const_nhds.sub h)
    have hu : Tendsto us atTop (𝓝 u) := by
      apply tendsto_subtype_rng.mpr
      have h1 := ht.mul_const u.val.1
      have h2 := ht.mul_const u.val.2
      change Tendsto (fun n : ℕ => (t n * u.val.1, t n * u.val.2)) atTop
        (𝓝 (u.val.1, u.val.2))
      rw [nhds_prod_eq]
      simpa using h1.prodMk h2
    refine mem_closure_of_tendsto ((D.continuous.tendsto u).comp hu) ?_
    exact Filter.Eventually.of_forall (fun n => ⟨us n, hin n, rfl⟩)

theorem JordanDisk.boundary_eq_frontier (D : JordanDisk) :
    D.boundary = frontier D.openDisk := by
  rw [D.boundary_eq_closed_sdiff_open, frontier, D.closure_openDisk,
    D.openDisk_isOpen.interior_eq]

/-- Shared separation interface requested by the endpoint cases. It is an
actual preconnected-set argument from open/closed image topology, not a new
planar separation axiom. -/
theorem JordanDisk.connected_avoids_boundary_outside (D : JordanDisk) (S : Set Plane)
    (hS : IsPreconnected S) (havoid : Disjoint S D.boundary)
    (hout : ∃ p ∈ S, p ∉ D.closedDisk) : S ⊆ D.closedDiskᶜ := by
  have hdis : Disjoint D.closedDiskᶜ D.openDisk := by
    apply Set.disjoint_left.mpr
    rintro p hpc ⟨u, _hu, hup⟩
    exact hpc ⟨u, hup⟩
  have hcover : S ⊆ D.closedDiskᶜ ∪ D.openDisk := by
    intro p hp
    by_cases hclosed : p ∈ D.closedDisk
    · right
      by_contra hopen
      have hb : p ∈ D.boundary := by
        rw [D.boundary_eq_closed_sdiff_open]
        exact ⟨hclosed, hopen⟩
      exact Set.disjoint_left.mp havoid hp hb
    · exact Or.inl hclosed
  exact hS.subset_left_of_subset_union D.closedDisk_isClosed.isOpen_compl D.openDisk_isOpen
    hdis hcover hout

end Q23.Repair

#print axioms Q23.Repair.JordanDisk.boundary_eq_closed_sdiff_open
#print axioms Q23.Repair.JordanDisk.closure_openDisk
#print axioms Q23.Repair.JordanDisk.openDisk_isOpen
#print axioms Q23.Repair.JordanDisk.connected_avoids_boundary_outside
