import RepairFiniteSizeData
import HardInfinite
import RepairExplorationPath

open MeasureTheory
namespace Q23.RepairPercolation.FiniteSize

/-- Every vertex of a genuine open SAW is reachable from its root. -/
theorem open_saw_vertex_reachable (ω : Environment) (v : Vertex) (n : ℕ)
    (γ : SAW v n) (hγ : isOpenWalk ω γ) (i : Fin (n + 1)) :
    γ.vertices i ∈ openCluster ω v := by
  have hstep (j : Fin n) : openAdj ω (γ.vertices j.castSucc) (γ.vertices j.succ) := by
    refine ⟨γ.adjacent j, ?_⟩
    apply hγ
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  induction i using Fin.induction with
  | zero =>
    change Relation.ReflTransGen (openAdj ω) v (γ.vertices 0)
    rw [γ.start]
  | succ i ih => exact Relation.ReflTransGen.tail ih (hstep i)

/-- Actual infinite open cluster iff strict escape from every finite box.
Use finite-box finiteness and genuine open SAWs/prefixes; no infinite-ray axiom. -/
theorem infinite_cluster_eq_iInter_one_arm : OneArmEventIdentity := by
  classical
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iInter]
  constructor
  · intro hinf r
    let B := originBoxVertices r
    let N := B.card
    obtain ⟨γ, hγ⟩ := exists_open_saw_of_infinite ω (0, 0) N hinf
    have hout : ∃ i : Fin (N + 1), γ.vertices i ∉ B := by
      by_contra h
      push_neg at h
      let f : Fin (N + 1) → B := fun i => ⟨γ.vertices i, h i⟩
      have hf : Function.Injective f := by
        intro i j hij
        apply γ.injective
        exact congrArg Subtype.val hij
      have hcard := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    obtain ⟨i, hi⟩ := hout
    have hiN : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    refine ⟨i.val, sawPrefix γ hiN, sawPrefix_open ω γ hiN hγ, ?_⟩
    have hb : γ.vertices i ∉ box (0, 0) (r : ℝ) := by
      exact fun h => hi ((mem_originBoxVertices r _).2 h)
    have heq : Fin.castLE (Nat.add_le_add_right hiN 1) (Fin.last i.val) = i := by
      apply Fin.ext
      simp
    simpa only [sawPrefix, heq] using hb
  · intro hall
    by_contra hnot
    have hfinite : (openCluster ω (0, 0)).Finite := Set.not_infinite.mp hnot
    let S := hfinite.toFinset
    obtain ⟨L, hL⟩ := Exploration.scale_exists S
    obtain ⟨n, γ, hγ, hout⟩ := hall (L - 1)
    have hmem : γ.vertices (Fin.last n) ∈ S := by
      exact hfinite.mem_toFinset.mpr (open_saw_vertex_reachable ω (0, 0) n γ hγ _)
    exact hout (hL.2.1 _ hmem)

/-- Reuse the true empty-C avoid-support lemma, not a new measurable-event axiom. -/
theorem one_arm_measurable : OneArmMeasurability := by
  intro n
  have hle (I : Set Edge) : Exploration.coordinateSigma I ≤
      (inferInstance : MeasurableSpace Environment) := by
    apply iSup_le
    intro e
    apply iSup_le
    intro he
    exact (measurable_pi_apply (X := fun _ : Edge => Bool) e).comap_le
  have h := Exploration.avoid_connection_supported ∅ (0, 0) n
  have heq : Exploration.AvoidConnection ∅ (0, 0) n = OpenConnection (0, 0) n := by
    ext ω
    simp [Exploration.AvoidConnection, OpenConnection]
  rw [← heq]
  exact hle _ _ h

theorem one_arm_antitone : OneArmAntitonicity := by
  intro a b hab ω hω
  obtain ⟨n, γ, hγ, hout⟩ := hω
  refine ⟨n, γ, hγ, ?_⟩
  intro hin
  apply hout
  have hr : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact ⟨le_trans hin.1 hr, le_trans hin.2 hr⟩

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.infinite_cluster_eq_iInter_one_arm
#print axioms Q23.RepairPercolation.FiniteSize.one_arm_measurable
#print axioms Q23.RepairPercolation.FiniteSize.one_arm_antitone
