import RepairCombingAssembly
import RepairDisk

namespace Q23.Repair

/-- Actual call edge, not the desired combing conclusion added as an input. -/
theorem local_annulus_combing : LocalAnnulusCombing := by
  exact local_annulus_combing_of_disk local_disk_irrelevance

end Q23.Repair

#print axioms Q23.Repair.local_annulus_combing
