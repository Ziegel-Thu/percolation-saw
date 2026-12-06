import RepairCombedDiskIntegration
import RepairCombedProtectedGraph

namespace Q23.Repair

/-- Concrete realization of the source's protected finite graph and its
prescribed open lattice band. All recovery and trace guarantees are derived. -/
theorem actual_combed_protected_builder : CombedProtectedBuilder :=
  combed_protected_builder_of_graph @actual_combed_protected_graph

end Q23.Repair
#print axioms Q23.Repair.actual_combed_protected_builder
