import RepairCombingCut
import RepairCombingRoute
import RepairCombingReduce

namespace Q23.Repair

/-- Theorem 3.3, retaining equality of the ENTIRE point-set intersection in
the trimmed open band (no hidden isolated contact or tangency). -/
def LocalAnnulusCombing : Prop :=
  ∀ (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s),
    3 ≤ N → G.vertexCount ≤ N →
    22 * tau N + 36 ≤ a → 4 * tau N + 4 ≤ s → T.Nonempty →
    (∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion) →
    (∃ c : GraphCycle G, TerminalCycle G T c) →
    ∃ c : GraphCycle G, TerminalCycle G T c ∧
      ∃ (selected : Finset (Fin s)) (hfit : 2 * trimDepth N + 2 ≤ a),
        selected.card ≤ 2 ∧
        A.drawing.cycleImage c ∩ R.toWeakRailedAnnulus.trimOpen (trimDepth N) hfit =
          (⋃ j ∈ selected, A.drawing.pathImage (R.rail j)) ∩
            R.toWeakRailedAnnulus.trimOpen (trimDepth N) hfit ∧
        10 ≤ a - 2 * trimDepth N

/-- Actual §3 assembly from a bounded cut, ordered routing and rail reduction.
The three child proofs remain exposed obligations; compiling this combination
alone is not closure of the geometric proof. -/
theorem local_annulus_combing_of_disk (hdisk : LocalDiskIrrelevance) : LocalAnnulusCombing := by
  intro N a s G A T R hN hsize ha hs hT hTout hex
  obtain ⟨S, hS, cut, hcount, hTretained⟩ :=
    annular_bounded_river_cut_of_disk hdisk N a s G A T R hN hsize ha hT hTout hex
  obtain ⟨S₁, hS₁, _hretained, selected, hcard, hstraight⟩ :=
    annular_straighten_bounded_rivers N a s G A T R ha hs S hS cut hcount hTretained
  have hselected : selected.card ≤ 2 * tau N + 2 := by
    rw [hcard]
    exact hcount
  obtain ⟨S₂, hS₂, selected₂, hcard₂, hstraight₂⟩ :=
    annular_reduce_straightened_rails N a s G A T R ha hTout S₁ hS₁ selected
      hselected hstraight
  exact ⟨S₂, hS₂, selected₂, combing_final_fit N a ha, hcard₂,
    hstraight₂, combing_final_circle_count N a ha⟩

end Q23.Repair

#print axioms Q23.Repair.local_annulus_combing_of_disk
