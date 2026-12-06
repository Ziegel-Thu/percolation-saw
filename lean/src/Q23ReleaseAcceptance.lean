import ProjMain
import RepairHarrisAlternatingCounterexample
import Lean.Util.CollectAxioms

open Filter MeasureTheory
open scoped Topology

namespace Q23.ReleaseAcceptance

/-- Independently restate the original Theorem 1.1 target; the witness, bounds,
fixed parameter, almost-sure event and both limits retain their original scope. -/
theorem original_theorem_1_1 (p : ℝ) (h₀ : 1 / 2 < p) (h₁ : p < 1) :
    ∃ μ : ℝ, μ ∈ Set.Icc 1 3 ∧
      ∀ᵐ ω ∂percolationMeasure p, ∀ v : Vertex, inInfiniteCluster ω v →
        Tendsto (hardLogRate ω v) atTop (nhds (Real.log μ)) ∧
        Tendsto (hardRootRate ω v) atTop (nhds μ) :=
  quenched_connective_constant p h₀ h₁

end Q23.ReleaseAcceptance

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for target in #[``Q23.quenched_connective_constant, ``Q23.mainStatement,
      ``Q23.ReleaseAcceptance.original_theorem_1_1,
      ``Q23.RepairPercolation.Harris.three_exterior_finite_surgery,
      ``Q23.RepairPercolation.Harris.trifurcation_count_boundary_bound,
      ``Q23.RepairPercolation.dual_obstruction_of_finite_cover,
      ``Q23.Repair.CombingSwitch.annular_switch_frame,
      ``Q23.Repair.CombingSwitch.contract_frame,
      ``Q23.Repair.combedDiskData_of_combing,
      ``Q23.RepairPercolation.Harris.not_finite_alternating_crossing,
      ``Q23.RepairPercolation.square_half_no_infinite,
      ``Q23.Repair.normalization_same_class_parallel_eq,
      ``Q23.Repair.CombingSwitch.annular_switch_vertical_traces,
      ``Q23.Repair.CombingSwitch.annular_switch_exterior_trace,
      ``Q23.Repair.dry_well_ordinary_side_nonempty,
      ``Q23.Repair.dry_well_ordinary_sides_laminar,
      ``Q23.Repair.dry_well_side_level_strict,
      ``Q23.Repair.local_failure_bounds_of_dual_decay,
      ``Q23.Repair.local_zero_cost_reduction,
      ``Q23.Repair.convex_linkage,
      ``Q23.Repair.seven_layer_three_branches_of_rerouting,
      ``Q23.Repair.uniform_supply_of_commonLocalGood,
      ``Q23.Repair.dry_well_preparation_of_convex,
      ``Q23.Repair.annular_straighten_positive_rivers,
      ``Q23.Repair.annular_bounded_river_cut_of_disk] do
    let deps ← collectAxioms target
    let extra := deps.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      throwError m!"{target}: unexpected axioms {extra.toList}"
    logInfo m!"Accepted transitive axioms for {target}: {deps.toList}"
