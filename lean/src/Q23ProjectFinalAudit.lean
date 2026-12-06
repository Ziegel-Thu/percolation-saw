import ProjMain
import Q23HarrisOriginalPlugInGate
import Lean.Util.CollectAxioms
import Lean.Util.Sorry

/-!
Audit the declarations actually imported by ProjMain. The authoritative axiom
list is Lean.collectAxioms; the additional traversal identifies project proof
terms that directly contain sorry, including private generated declarations.
This is an audit tool, not an imported mathematical premise.
-/

open Lean Elab Command

namespace Q23ProofAudit

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

def isProjectModule (m : Name) : Bool :=
  let s := m.toString
  ["Repair", "Soft", "Hard", "Foundation", "MainAssembly", "ProjMain", "Defs", "Q23"].any
    (fun modulePrefix => s.startsWith modulePrefix)

structure AuditState where
  seen : NameSet := {}
  directSorry : Array Json := #[]
  missing : Array String := #[]

partial def visit (env : Environment) (n : Name) (path : Array String) :
    StateM AuditState Unit := do
  if (← get).seen.contains n then return
  if !isProjectModule (moduleOf env n) then return
  modify fun s => { s with seen := s.seen.insert n }
  let some c := env.checked.get.find? n | do
    modify fun s => { s with missing := s.missing.push n.toString }
    return
  let path := path.push n.toString
  let used := c.getUsedConstantsAsSet
  if used.contains ``sorryAx then
    modify fun s => { s with directSorry := s.directSorry.push (Json.mkObj [
      ("declaration", toJson n.toString),
      ("module", toJson (moduleOf env n).toString),
      ("one_dependency_path", toJson path)]) }
  for dep in used.toArray do
    visit env dep path

def targets : Array Name := #[
  ``Q23.IntegrationAudit.original_square_half_goal_from_uniqueness,
  ``Q23.RepairPercolation.Harris.unique_infinite_ae,
  ``Q23.RepairPercolation.square_half_no_infinite,
  ``Q23.Repair.annular_bounded_river_cut_of_disk,
  ``Q23.Repair.annular_straighten_positive_rivers,
  ``Q23.Repair.CombingSwitch.annular_switch_exterior_trace,
  ``Q23.Repair.CombingSwitch.annular_switch_vertical_traces,
  ``Q23.Repair.convex_linkage,
  ``Q23.Repair.dry_well_ordinary_side_nonempty,
  ``Q23.Repair.dry_well_ordinary_sides_laminar,
  ``Q23.Repair.dry_well_preparation_of_convex,
  ``Q23.Repair.dry_well_side_level_strict,
  ``Q23.Repair.seven_layer_three_branches_of_rerouting,
  ``Q23.Repair.local_zero_cost_reduction,
  ``Q23.Repair.normalization_same_class_parallel_eq,
  ``Q23.Repair.local_failure_bounds_of_dual_decay,
  ``Q23.Repair.uniform_supply_of_commonLocalGood,
  ``Q23.quenched_connective_constant,
  ``Q23.mainStatement]

def oldFalseCrossingNames : List String :=
  ["Q23.RepairPercolation.Harris.finite_alternating_crossing",
   "Q23.RepairPercolation.Harris.zhangEvent_excludes_two_unique",
   "Q23.RepairPercolation.Harris.half_no_coexistence_of_unique"]

end Q23ProofAudit

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  for target in Q23ProofAudit.targets do
    let axioms ← collectAxioms target
    let (_, state) := (Q23ProofAudit.visit env target #[]).run {}
    let record := Json.mkObj [
      ("target", toJson target.toString),
      ("axioms", toJson (axioms.map Name.toString)),
      ("project_declarations_visited", toJson state.seen.toArray.size),
      ("direct_sorry_declarations", toJson state.directSorry),
      ("reached_old_false_crossing_chain", toJson
        (state.seen.toArray.map Name.toString |>.filter
          (fun n => Q23ProofAudit.oldFalseCrossingNames.contains n))),
      ("missing_declarations", toJson state.missing)]
    logInfo m!"Q23_AUDIT_JSON {record.compress}"
