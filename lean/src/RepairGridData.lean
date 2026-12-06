import RepairGridCore

/-! Frozen common grid interfaces for independent cut/order/physical-assembly
modules. RepairGridCore contains the actual subdivision/matching/route definitions
and already-closed finite matching/ABC lift proofs; neither module imports the
pending grid cut or rerouting theorem, so consumers cannot create an import cycle.
All existing Q23.Repair full names are re-exported unchanged. -/
