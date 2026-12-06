import RepairData

namespace Q23.Repair

/-- Finish a partially repaired walk.  The budget invariant reserves `M` units
of length for each defect which is still present. -/
private theorem finish_singleEdge (ω : Environment) (A : ℝ) (n M : ℕ)
    (hstep : SingleEdgeRepair ω A n M) (v : Vertex)
    (hv : v ∈ box (0, 0) (n : ℝ)) (hInf : inInfiniteCluster ω v)
    (γ : SAW v n) :
    ∀ k : ℕ, ∀ P : RepairWalk v,
      (defectEdges ω P.2).card = k →
      defectEdges ω P.2 ⊆ defectEdges ω γ →
      (P.1 : ℝ) + (k : ℝ) * (M : ℝ) ≤
        (n : ℝ) + ((defectEdges ω γ).card : ℝ) * (M : ℝ) →
      ∃ Q : RepairWalk v, isOpenWalk ω Q.2 ∧
        (∀ f ∈ repairWalkDiff P.2 Q, f ∈ repairSupport A n (defectEdges ω γ)) ∧
        |(Q.1 : ℝ) - (P.1 : ℝ)| ≤ (k : ℝ) * (M : ℝ) ∧
        (k = 0 → Q = P) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P hk hsub hbudget
    by_cases hz : k = 0
    · subst k
      have hempty : defectEdges ω P.2 = ∅ := Finset.card_eq_zero.mp hz
      have hopen : isOpenWalk ω P.2 := by
        intro e he
        cases hω : ω e with
        | false =>
          have hd : e ∈ defectEdges ω P.2 := Finset.mem_filter.mpr ⟨he, hω⟩
          rw [hempty] at hd
          simp at hd
        | true => rfl
      refine ⟨P, hopen, ?_, ?_, fun _ => rfl⟩
      · intro f hf
        simp [repairWalkDiff] at hf
      · simp [hz]
    · have hpos : 0 < (defectEdges ω P.2).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      have hlen : P.1 ≤ n + (defectEdges ω γ).card * M := by
        have hnonneg : 0 ≤ (k : ℝ) * (M : ℝ) := by positivity
        have hr : (P.1 : ℝ) ≤ ((n + (defectEdges ω γ).card * M : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hr
      obtain ⟨P', hsub', hdiff, hdist⟩ := hstep v hv hInf γ P hlen hsub e he
      have hstrict : (defectEdges ω P'.2).card < k := by
        rw [← hk]
        exact lt_of_le_of_lt (Finset.card_le_card hsub') (Finset.card_erase_lt_of_mem he)
      have hsubnew : defectEdges ω P'.2 ⊆ defectEdges ω γ :=
        hsub'.trans ((Finset.erase_subset _ _).trans hsub)
      have hbudgetnew : (P'.1 : ℝ) + ((defectEdges ω P'.2).card : ℝ) * (M : ℝ) ≤
          (n : ℝ) + ((defectEdges ω γ).card : ℝ) * (M : ℝ) := by
        have hcard : ((defectEdges ω P'.2).card : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast hstrict
        have hP : (P'.1 : ℝ) ≤ (P.1 : ℝ) + (M : ℝ) := by
          have hh := (abs_le.mp hdist).2
          linarith
        have hm : (0 : ℝ) ≤ (M : ℝ) := by positivity
        nlinarith
      obtain ⟨Q, hopen, hdiff', hdist', _⟩ :=
        ih (defectEdges ω P'.2).card hstrict P' rfl hsubnew hbudgetnew
      refine ⟨Q, hopen, ?_, ?_, ?_⟩
      · intro f hf
        have hf' : f ∈ repairWalkDiff P.2 P' ∨ f ∈ repairWalkDiff P'.2 Q := by
          simp only [repairWalkDiff, Finset.mem_union, Finset.mem_sdiff] at hf ⊢
          tauto
        rcases hf' with hf' | hf'
        · exact ⟨e, hsub he, hdiff f hf'⟩
        · exact hdiff' f hf'
      · have htriangle : |(Q.1 : ℝ) - (P.1 : ℝ)| ≤
            |(Q.1 : ℝ) - (P'.1 : ℝ)| + |(P'.1 : ℝ) - (P.1 : ℝ)| := by
          calc
            |(Q.1 : ℝ) - (P.1 : ℝ)| =
                |((Q.1 : ℝ) - (P'.1 : ℝ)) + ((P'.1 : ℝ) - (P.1 : ℝ))| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        have hcard : ((defectEdges ω P'.2).card : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast hstrict
        have hm : (0 : ℝ) ≤ (M : ℝ) := by positivity
        nlinarith
      · intro hk0
        exact (hz hk0).elim

/-- §4.4: at most k single-edge operations give one same-root supported map.
No counting hypothesis or probability assumption is needed for this step. -/
theorem supportedMap_of_singleEdge (ω : Environment) (A : ℝ) (n M : ℕ)
    (hstep : SingleEdgeRepair ω A n M) (v : Vertex)
    (hv : v ∈ box (0, 0) (n : ℝ)) (hInf : inInfiniteCluster ω v) :
    ∃ Φ : SAW v n → RepairWalk v, SupportedMap ω A n M v Φ := by
  classical
  have hex (γ : SAW v n) : ∃ Q : RepairWalk v,
      isOpenWalk ω Q.2 ∧
      (∀ f ∈ repairWalkDiff γ Q, f ∈ repairSupport A n (defectEdges ω γ)) ∧
      |(Q.1 : ℝ) - (n : ℝ)| ≤ ((defectEdges ω γ).card * M : ℕ) ∧
      ((defectEdges ω γ).card = 0 → Q = ⟨n, γ⟩) := by
    have h := finish_singleEdge ω A n M hstep v hv hInf γ
      (defectEdges ω γ).card ⟨n, γ⟩ rfl (Finset.Subset.refl _) (by simp)
    simpa only [Nat.cast_mul] using h
  choose Φ hΦ using hex
  exact ⟨Φ, hΦ⟩

end Q23.Repair

#print axioms Q23.Repair.supportedMap_of_singleEdge
