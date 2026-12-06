import SoftEstimates
import HardCounting

open scoped BigOperators

namespace Q23

/-- A finite deterministic superset of every a-step endpoint. -/
noncomputable def softEndpointBox (v : Vertex) (a : ℕ) : Finset Vertex :=
  (Finset.Icc (v.1 - (a : ℤ)) (v.1 + (a : ℤ))).product
    (Finset.Icc (v.2 - (a : ℤ)) (v.2 + (a : ℤ)))

/-- Maximum of the continuation log-partition over the finite endpoint box. -/
noncomputable def softEndpointMax (ω : Environment) (v : Vertex) (a b : ℕ)
    (β : ℝ) : ℝ :=
  sSup ((fun x : Vertex => softLog ω x b β) '' (softEndpointBox v a : Set Vertex))

/-- Prefix of the actual longer walk. -/
private def splitPrefix {v : Vertex} {a b : ℕ} (γ : SAW v (a + b)) : SAW v a :=
  sawPrefix γ (Nat.le_add_right a b)

/-- Its suffix, still rooted at the actual random endpoint, not translated. -/
private def splitSuffix {v : Vertex} {a b : ℕ} (γ : SAW v (a + b)) :
    SAW ((splitPrefix γ).vertices (Fin.last a)) b where
  vertices := fun i => γ.vertices ⟨a + i.val, by omega⟩
  start := by
    change γ.vertices ⟨a + 0, by omega⟩ = γ.vertices ⟨a, by omega⟩
    rfl
  adjacent := by
    intro i
    let k : Fin (a + b) := ⟨a + i.val, by omega⟩
    have h₁ : k.castSucc = (⟨a + i.val, by omega⟩ : Fin (a + b + 1)) := Fin.ext rfl
    have h₂ : k.succ = (⟨a + (i.val + 1), by omega⟩ : Fin (a + b + 1)) := by
      apply Fin.ext
      simp only [Fin.val_succ]
      dsimp [k]
      omega
    have ha := γ.adjacent k
    rw [h₁, h₂] at ha
    exact ha
  injective := by
    intro i j h
    apply Fin.ext
    have hij := γ.injective h
    have hi := congrArg (fun k : Fin (a + b + 1) => k.val) hij
    change a + i.val = a + j.val at hi
    omega

private def splitCode {v : Vertex} {a b : ℕ} (γ : SAW v (a + b)) :
    Σ p : SAW v a, SAW (p.vertices (Fin.last a)) b :=
  ⟨splitPrefix γ, splitSuffix γ⟩

private theorem splitCode_injective {v : Vertex} {a b : ℕ} :
    Function.Injective (@splitCode v a b) := by
  intro γ δ h
  have hp : splitPrefix γ = splitPrefix δ := congrArg Sigma.fst h
  have hs : (splitSuffix γ).vertices = (splitSuffix δ).vertices :=
    congrArg (fun t : Σ p : SAW v a, SAW (p.vertices (Fin.last a)) b => t.2.vertices) h
  have hv : γ.vertices = δ.vertices := by
    funext i
    by_cases hi : i.val ≤ a
    · have he := congrFun (congrArg SAW.vertices hp) (⟨i.val, by omega⟩ : Fin (a + 1))
      simpa [splitPrefix, sawPrefix] using he
    · have he := congrFun hs (⟨i.val - a, by omega⟩ : Fin (b + 1))
      simpa [splitSuffix, Nat.add_sub_of_le (Nat.le_of_not_ge hi)] using he
  cases γ with
  | mk γv γs γa γi =>
    cases δ with
    | mk δv δs δa δi =>
      dsimp at hv
      cases hv
      rfl

private theorem splitPrefix_edges_subset {v : Vertex} {a b : ℕ} (γ : SAW v (a+b)) :
    walkEdges (splitPrefix γ) ⊆ walkEdges γ := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  apply Finset.mem_image.mpr
  refine ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  rfl

private theorem splitSuffix_edges_subset {v : Vertex} {a b : ℕ} (γ : SAW v (a+b)) :
    walkEdges (splitSuffix γ) ⊆ walkEdges γ := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  apply Finset.mem_image.mpr
  refine ⟨⟨a + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  congr 1

private theorem split_edges_union {v : Vertex} {a b : ℕ} (γ : SAW v (a+b)) :
    walkEdges γ = walkEdges (splitPrefix γ) ∪ walkEdges (splitSuffix γ) := by
  classical
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    by_cases hi : i.val < a
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      rfl
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨⟨i.val - a, by omega⟩, Finset.mem_univ _, ?_⟩
      have h₁ : (⟨a + (i.val - a), by omega⟩ : Fin (a+b+1)) = i.castSucc := by
        apply Fin.ext
        simp only [Fin.val_castSucc]
        omega
      have h₂ : (⟨a + (i.val - a + 1), by omega⟩ : Fin (a+b+1)) = i.succ := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      apply Subtype.ext
      change s(γ.vertices ⟨a + (i.val - a), by omega⟩,
        γ.vertices ⟨a + (i.val - a + 1), by omega⟩) =
        s(γ.vertices i.castSucc, γ.vertices i.succ)
      rw [h₁, h₂]
  · exact Finset.union_subset (splitPrefix_edges_subset γ) (splitSuffix_edges_subset γ)

private theorem split_edges_disjoint {v : Vertex} {a b : ℕ} (γ : SAW v (a+b)) :
    Disjoint (walkEdges (splitPrefix γ)) (walkEdges (splitSuffix γ)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he₁ he₂
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he₁
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he₂
  let k : Fin (a+b) := ⟨i.val, by omega⟩
  let l : Fin (a+b) := ⟨a+j.val, by omega⟩
  have hk : edgeOfAdjacent (γ.vertices k.castSucc) (γ.vertices k.succ) (γ.adjacent k) = e := by
    apply Eq.trans _ hi
    apply Subtype.ext
    rfl
  have hl : edgeOfAdjacent (γ.vertices l.castSucc) (γ.vertices l.succ) (γ.adjacent l) = e := by
    apply Eq.trans _ hj
    apply Subtype.ext
    congr 1
  have hkl := foundationP1_walkStepEdge_injective γ (hk.trans hl.symm)
  have hc := congrArg Fin.val hkl
  dsimp [k, l] at hc
  omega

private theorem split_defect_card {v : Vertex} {a b : ℕ} (ω : Environment)
    (γ : SAW v (a+b)) :
    (defectEdges ω γ).card = (defectEdges ω (splitPrefix γ)).card +
      (defectEdges ω (splitSuffix γ)).card := by
  classical
  have hu : defectEdges ω γ = defectEdges ω (splitPrefix γ) ∪
      defectEdges ω (splitSuffix γ) := by
    simp only [defectEdges, split_edges_union, Finset.filter_union]
  rw [hu, Finset.card_union_of_disjoint]
  exact (split_edges_disjoint γ).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- The endpoint lies in the declared deterministic box, including a = 0. -/
private theorem split_endpoint_mem {v : Vertex} {a : ℕ} (p : SAW v a) :
    p.vertices (Fin.last a) ∈ softEndpointBox v a := by
  have hb := saw_vertices_mem_box p (Fin.last a)
  change |((p.vertices (Fin.last a)).1 : ℝ) - (v.1 : ℝ)| ≤ (a : ℝ) ∧
    |((p.vertices (Fin.last a)).2 : ℝ) - (v.2 : ℝ)| ≤ (a : ℝ) at hb
  have h₁ : |(p.vertices (Fin.last a)).1 - v.1| ≤ (a : ℤ) := by exact_mod_cast hb.1
  have h₂ : |(p.vertices (Fin.last a)).2 - v.2| ≤ (a : ℤ) := by exact_mod_cast hb.2
  have h₁' := abs_le.mp h₁
  have h₂' := abs_le.mp h₂
  change ((p.vertices (Fin.last a)).1, (p.vertices (Fin.last a)).2) ∈
    (Finset.Icc (v.1 - (a : ℤ)) (v.1 + (a : ℤ))).product
      (Finset.Icc (v.2 - (a : ℤ)) (v.2 + (a : ℤ)))
  simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  constructor <;> constructor <;> omega

private theorem split_endpoint_partition_le (ω : Environment) (v : Vertex) (a b : ℕ)
    (β : ℝ) (p : SAW v a) :
    softPartition ω (p.vertices (Fin.last a)) b β ≤ Real.exp (softEndpointMax ω v a b β) := by
  have hf : ((fun x : Vertex => softLog ω x b β) ''
      (softEndpointBox v a : Set Vertex)).Finite :=
    (Finset.finite_toSet _).image _
  have hm : softLog ω (p.vertices (Fin.last a)) b β ≤ softEndpointMax ω v a b β := by
    apply le_csSup hf.bddAbove
    exact ⟨p.vertices (Fin.last a), split_endpoint_mem p, rfl⟩
  have hh := Real.exp_le_exp.mpr hm
  simpa only [softLog, Real.exp_log (soft_partition_pos ω _ b β)] using hh

private noncomputable def splitWeight (ω : Environment) {v : Vertex} {n : ℕ}
    (β : ℝ) (γ : SAW v n) : ℝ :=
  Real.exp (-β * ((defectEdges ω γ).card : ℝ))

private theorem split_weight_mul {v : Vertex} {a b : ℕ} (ω : Environment)
    (β : ℝ) (γ : SAW v (a+b)) :
    splitWeight ω β γ = splitWeight ω β (splitPrefix γ) * splitWeight ω β (splitSuffix γ) := by
  simp only [splitWeight, split_defect_card ω γ, Nat.cast_add, ← Real.exp_add]
  congr 1
  ring

private theorem split_partition_le (ω : Environment) (v : Vertex) (a b : ℕ) (β : ℝ) :
    softPartition ω v (a+b) β ≤
      softPartition ω v a β * Real.exp (softEndpointMax ω v a b β) := by
  classical
  let T := Σ p : SAW v a, SAW (p.vertices (Fin.last a)) b
  let f : T → ℝ := fun t => splitWeight ω β t.1 * splitWeight ω β t.2
  have hsum : (∑ γ : SAW v (a+b), f (splitCode γ)) ≤ ∑ t : T, f t := by
    calc
      (∑ γ : SAW v (a+b), f (splitCode γ)) =
          ∑ t ∈ (Finset.univ : Finset (SAW v (a+b))).image splitCode, f t := by
            rw [Finset.sum_image]
            intro x _ y _ h
            exact splitCode_injective h
      _ ≤ ∑ t : T, f t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro t _ _
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hs : (∑ t : T, f t) =
      ∑ p : SAW v a, splitWeight ω β p * softPartition ω (p.vertices (Fin.last a)) b β := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    change (∑ y : SAW (p.vertices (Fin.last a)) b, splitWeight ω β p * splitWeight ω β y) =
      splitWeight ω β p * ∑ y : SAW (p.vertices (Fin.last a)) b, splitWeight ω β y
    rw [Finset.mul_sum]
  calc
    softPartition ω v (a+b) β = ∑ γ : SAW v (a+b), f (splitCode γ) := by
      unfold softPartition
      apply Finset.sum_congr rfl
      intro γ _
      exact split_weight_mul ω β γ
    _ ≤ ∑ t : T, f t := hsum
    _ = ∑ p : SAW v a, splitWeight ω β p * softPartition ω (p.vertices (Fin.last a)) b β := hs
    _ ≤ ∑ p : SAW v a, splitWeight ω β p * Real.exp (softEndpointMax ω v a b β) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (split_endpoint_partition_le ω v a b β p) (Real.exp_pos _).le
    _ = softPartition ω v a β * Real.exp (softEndpointMax ω v a b β) := by
      change (∑ p : SAW v a, splitWeight ω β p * Real.exp (softEndpointMax ω v a b β)) =
        (∑ p : SAW v a, splitWeight ω β p) * Real.exp (softEndpointMax ω v a b β)
      rw [Finset.sum_mul]

/-- (5.7) after taking logarithms. Dropping cross-segment avoidance only
increases the positive sum; no independence claim enters this inequality. -/
theorem soft_split (ω : Environment) (v : Vertex) (a b : ℕ) (β : ℝ) :
    softLog ω v (a + b) β ≤
      softLog ω v a β + softEndpointMax ω v a b β := by
  have hp := split_partition_le ω v a b β
  have hl := Real.log_le_log (soft_partition_pos ω v (a+b) β) hp
  rw [Real.log_mul (ne_of_gt (soft_partition_pos ω v a β)) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp] at hl
  exact hl

end Q23
#print axioms Q23.soft_split
