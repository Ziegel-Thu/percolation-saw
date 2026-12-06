import RepairHarrisUniqueData

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

private def finiteOpenReach : ℕ → Vertex → Vertex → Set Environment
  | 0, v, w => {_ω | v = w}
  | n + 1, v, w => ⋃ u : Vertex,
      finiteOpenReach n v u ∩ {ω : Environment | openAdj ω u w}

private theorem openAdj_event_measurable (v w : Vertex) :
    MeasurableSet {ω : Environment | openAdj ω v w} := by
  by_cases h : latticeAdj v w
  · have heq : {ω : Environment | openAdj ω v w} =
        (fun ω : Environment => ω (edgeOfAdjacent v w h)) ⁻¹' {true} := by
      ext ω
      simp [openAdj, h]
    rw [heq]
    exact (measurable_pi_apply (edgeOfAdjacent v w h)) (measurableSet_singleton true)
  · simp [openAdj, h]

private theorem finiteOpenReach_measurable (n : ℕ) (v w : Vertex) :
    MeasurableSet (finiteOpenReach n v w) := by
  induction n generalizing w with
  | zero =>
    by_cases h : v = w <;> simp [finiteOpenReach, h]
  | succ n ih =>
    exact MeasurableSet.iUnion fun u => (ih u).inter (openAdj_event_measurable u w)

private theorem openCluster_iff_finiteOpenReach (ω : Environment) (v w : Vertex) :
    w ∈ openCluster ω v ↔ ∃ n : ℕ, ω ∈ finiteOpenReach n v w := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail u w _h hstep ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Set.mem_iUnion.mpr ⟨u, hn, hstep⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing w with
    | zero =>
      have h : v = w := hn
      subst w
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨u, hu, huw⟩ := Set.mem_iUnion.mp hn
      exact Relation.ReflTransGen.tail (ih u hu) huw

/-- Fixed-endpoint connectivity is a countable union of finite open-path events. -/
theorem openCluster_event_measurable (v w : Vertex) :
    MeasurableSet {ω : Environment | w ∈ openCluster ω v} := by
  have heq : {ω : Environment | w ∈ openCluster ω v} =
      ⋃ n : ℕ, finiteOpenReach n v w := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact openCluster_iff_finiteOpenReach ω v w
  rw [heq]
  exact MeasurableSet.iUnion fun n => finiteOpenReach_measurable n v w

/-- Infinitude is expressed through escape from every finite set of vertices. -/
theorem infiniteRoot_event_measurable (v : Vertex) :
    MeasurableSet {ω : Environment | inInfiniteCluster ω v} := by
  have heq : {ω : Environment | inInfiniteCluster ω v} =
      {ω : Environment | ∀ F : Finset Vertex,
        ∃ w : Vertex, w ∈ openCluster ω v ∧ w ∉ F} := by
    ext ω
    constructor
    · intro h F
      exact h.exists_notMem_finset F
    · intro h
      change (openCluster ω v).Infinite
      intro hfin
      obtain ⟨w, hw, hwF⟩ := h hfin.toFinset
      exact hwF (hfin.mem_toFinset.mpr hw)
  rw [heq]
  simp_rw [Set.setOf_forall, Set.setOf_exists]
  refine MeasurableSet.iInter fun F => MeasurableSet.iUnion fun w => ?_
  by_cases hw : w ∈ F
  · simp only [hw, not_true_eq_false, and_false, Set.setOf_false]
    exact MeasurableSet.empty
  · simpa only [hw, not_false_eq_true, and_true] using openCluster_event_measurable v w

/-- A finite lower bound on the number of distinct infinite components is
equivalent to finitely many infinite roots in pairwise different components.
This quantifies over the countable lattice, not over all subsets of it. -/
theorem clusterCount_ge_nat_iff_distinct_roots (ω : Environment) (n : ℕ) :
    (n : ℕ∞) ≤ clusterCount ω ↔
      ∃ a : Fin n → Vertex,
        (∀ i, inInfiniteCluster ω (a i)) ∧
        ∀ i j, i ≠ j → a j ∉ openCluster ω (a i) := by
  classical
  constructor
  · intro h
    have hcard : (Set.univ : Set (Fin n)).encard ≤ (infiniteClusters ω).encard := by
      simpa only [clusterCount, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin] using h
    obtain ⟨f, hf, hinj⟩ :=
      (Set.finite_univ : (Set.univ : Set (Fin n)).Finite).exists_injOn_of_encard_le hcard
    have hroot (i : Fin n) : ∃ v : Vertex,
        inInfiniteCluster ω v ∧ f i = openCluster ω v := hf (Set.mem_univ i)
    choose a ha hfa using hroot
    refine ⟨a, ha, ?_⟩
    intro i j hij hconn
    have hsame : f i = f j := by
      rw [hfa i, hfa j]
      exact cluster_eq_of_connected ω hconn
    exact hij (hinj (Set.mem_univ i) (Set.mem_univ j) hsame)
  · rintro ⟨a, ha, hdis⟩
    let f : Fin n → infiniteClusters ω := fun i =>
      ⟨openCluster ω (a i), ⟨a i, ha i, rfl⟩⟩
    have hf : Function.Injective f := by
      intro i j heq
      by_contra hij
      apply hdis i j hij
      have hsame : openCluster ω (a i) = openCluster ω (a j) :=
        congrArg Subtype.val heq
      rw [hsame]
      exact Relation.ReflTransGen.refl
    have hcard := ENat.card_le_card_of_injective hf
    change (n : ℕ∞) ≤ ENat.card (infiniteClusters ω)
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using hcard

/-- Actual assembly of the countable-root characterization and event
measurability; no measurability assumption on the cluster-count map is used. -/
theorem clusterCount_ge_nat_measurable (n : ℕ) :
    MeasurableSet {ω : Environment | (n : ℕ∞) ≤ clusterCount ω} := by
  have heq : {ω : Environment | (n : ℕ∞) ≤ clusterCount ω} =
      ⋃ a : Fin n → Vertex,
        (⋂ i : Fin n, {ω : Environment | inInfiniteCluster ω (a i)}) ∩
          ⋂ i : Fin n, ⋂ j : Fin n,
            {ω : Environment | i ≠ j → a j ∉ openCluster ω (a i)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    exact clusterCount_ge_nat_iff_distinct_roots ω n
  rw [heq]
  refine MeasurableSet.iUnion fun a =>
    (MeasurableSet.iInter fun i => infiniteRoot_event_measurable (a i)).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp only [hij, ne_eq, not_true_eq_false, false_implies, Set.setOf_true]
    exact MeasurableSet.univ
  · simpa only [hij, ne_eq, not_false_eq_true, true_implies, Set.compl_setOf] using
      (openCluster_event_measurable (a i) (a j)).compl

/-- Fiber measurability is reduced to countable unions over finite tuples of
pairwise disconnected infinite roots; Environment itself is not countable.
Root infinitude is proved measurable through finite-set exhaustion. -/
theorem clusterCount_fiber_measurable (k : ℕ∞) :
    MeasurableSet {ω : Environment | clusterCount ω = k} := by
  have heq : {ω : Environment | clusterCount ω = k} =
      ⋂ n : ℕ, {ω : Environment |
        ((n : ℕ∞) ≤ clusterCount ω) ↔ ((n : ℕ∞) ≤ k)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h n
      rw [h]
    · exact ENat.eq_of_forall_natCast_le_iff
  rw [heq]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hnk : (n : ℕ∞) ≤ k
  · simpa only [hnk, iff_true] using clusterCount_ge_nat_measurable n
  · simpa only [hnk, iff_false, Set.compl_setOf] using (clusterCount_ge_nat_measurable n).compl

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.openCluster_event_measurable
#print axioms Q23.RepairPercolation.Harris.infiniteRoot_event_measurable
#print axioms Q23.RepairPercolation.Harris.clusterCount_ge_nat_iff_distinct_roots
#print axioms Q23.RepairPercolation.Harris.clusterCount_ge_nat_measurable
#print axioms Q23.RepairPercolation.Harris.clusterCount_fiber_measurable
