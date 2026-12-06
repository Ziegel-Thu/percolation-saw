import RepairBounds

namespace Q23

/-- Theorem 1.2, restricted to the same-root low-defect interface of §6.
The geometric proof must retain original-defect support and fiber counting. -/
theorem sparseRepair_ae (p : ℝ) (hp_lower : 1 / 2 < p) (hp_upper : p < 1) :
    Draft.SparseRepairStatement p := by
  exact Repair.sparse_of_geometric p
    (Repair.geometric_of_fine p (fineGeometricRepair_ae p hp_lower hp_upper))

end Q23

#print axioms Q23.sparseRepair_ae
