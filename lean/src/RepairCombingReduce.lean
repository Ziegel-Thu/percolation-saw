import RepairCombingSwitchAssembly

namespace Q23.Repair

/-- Genuine finite iteration.  The one-step graph transformation is an explicit
input; the count decrease and exact cumulative clipping are proved here.
This conditional theorem has no geometric placeholder in its proof.
-/
theorem annular_reduce_of_three_rail_switch
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (T : Set G.Vertex) (hstep : ThreeRailSwitch R T) :
    ∀ (k b : ℕ) (hroom : 2 * (b + 3 * k) + 10 ≤ a),
      ∀ S : GraphCycle G, TerminalCycle G T S →
        ∀ selected : Finset (Fin s), selected.card ≤ 2 * k + 2 →
          StraightInBand R b (by omega) S selected →
          ∃ S' : GraphCycle G, TerminalCycle G T S' ∧
            ∃ selected' : Finset (Fin s), selected'.card ≤ 2 ∧
              StraightInBand R (b + 3 * k) (by omega) S' selected' := by
  intro k
  induction k with
  | zero =>
    intro b hroom S hS selected hcount hstraight
    refine ⟨S, hS, selected, by simpa using hcount, ?_⟩
    simpa using hstraight
  | succ k ih =>
    intro b hroom S hS selected hcount hstraight
    by_cases hsmall : selected.card ≤ 2
    · refine ⟨S, hS, selected, hsmall, ?_⟩
      exact combing_straight_deeper R b (b + 3 * (k + 1)) (by omega) (by omega)
        (by omega) S selected hstraight
    · have hthree : 3 ≤ selected.card := by omega
      have hroom_step : 2 * (b + 3) + 10 ≤ a := by omega
      obtain ⟨S₁, hS₁, selected₁, hcard₁, hstraight₁⟩ :=
        hstep b hroom_step S hS selected hthree hstraight
      have hcount₁ : selected₁.card ≤ 2 * k + 2 := by omega
      have hroom₁ : 2 * (b + 3 + 3 * k) + 10 ≤ a := by omega
      obtain ⟨S₂, hS₂, selected₂, hcard₂, hstraight₂⟩ :=
        ih (b + 3) hroom₁ S₁ hS₁ selected₁ hcount₁ hstraight₁
      refine ⟨S₂, hS₂, selected₂, hcard₂, ?_⟩
      have hdepth : b + 3 * (k + 1) = b + 3 + 3 * k := by omega
      simpa only [Nat.succ_eq_add_one, hdepth] using hstraight₂

/-- Manuscript §3, step 5: repeated genuine 4×3 switches remove two used rails
at a time, spending three clipping layers on each side.  The input may contain
2τ+2 rails, so this is a real graph transformation, not the parent conclusion
renamed as a premise.  No disk irrelevance, treewidth or vertex bound is input.
-/
theorem annular_reduce_straightened_rails
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (ha : 22 * tau N + 36 ≤ a)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (S₁ : GraphCycle G) (hS₁ : TerminalCycle G T S₁)
    (selected : Finset (Fin s)) (hcount : selected.card ≤ 2 * tau N + 2)
    (hstraight : StraightInBand R (8 * tau N + 10)
      (combing_route_fit N a ha) S₁ selected) :
    ∃ S₂ : GraphCycle G, TerminalCycle G T S₂ ∧
      ∃ selected₂ : Finset (Fin s), selected₂.card ≤ 2 ∧
        StraightInBand R (trimDepth N) (combing_final_fit N a ha) S₂ selected₂ := by
  have hroom : 2 * (8 * tau N + 10 + 3 * (tau N + 1)) + 10 ≤ a := by omega
  have hcount' : selected.card ≤ 2 * (tau N + 1) + 2 := by omega
  obtain ⟨S₂, hS₂, selected₂, hcard₂, hstraight₂⟩ :=
    annular_reduce_of_three_rail_switch R T (annular_three_rail_switch G A a s R T hTout)
      (tau N + 1) (8 * tau N + 10) hroom S₁ hS₁ selected hcount' hstraight
  refine ⟨S₂, hS₂, selected₂, hcard₂, ?_⟩
  have hdepth : 8 * tau N + 10 + 3 * (tau N + 1) = trimDepth N := by
    unfold trimDepth
    omega
  simpa only [hdepth] using hstraight₂

end Q23.Repair

#print axioms Q23.Repair.annular_reduce_straightened_rails
#print axioms Q23.Repair.annular_reduce_of_three_rail_switch
#print axioms Q23.Repair.annular_three_rail_switch
