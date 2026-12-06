import RepairPlane

namespace Q23.Repair

theorem unitClosedDisk_isCompact : IsCompact unitClosedDisk := by
  have hc : IsClosed unitClosedDisk :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact ((Set.Icc (-1 : ℝ) 1).prod (Set.Icc (-1 : ℝ) 1))).of_isClosed_subset hc
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  change (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1)
  constructor <;> constructor <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 + 1),
      sq_nonneg (p.1 - 1), sq_nonneg (p.2 + 1), sq_nonneg (p.2 - 1)]

theorem JordanDisk.closedDisk_isCompact (D : JordanDisk) : IsCompact D.closedDisk := by
  letI : CompactSpace unitClosedDisk := isCompact_iff_compactSpace.mp unitClosedDisk_isCompact
  simpa only [Set.image_univ, JordanDisk.closedDisk] using
    (isCompact_univ.image D.continuous)

theorem JordanDisk.closedDisk_isClosed (D : JordanDisk) : IsClosed D.closedDisk :=
  D.closedDisk_isCompact.isClosed

end Q23.Repair

#print axioms Q23.Repair.JordanDisk.closedDisk_isCompact
#print axioms Q23.Repair.JordanDisk.closedDisk_isClosed
