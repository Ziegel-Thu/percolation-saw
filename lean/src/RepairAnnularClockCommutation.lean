import RepairAnnularClockAlignment

namespace Q23.Repair.AnnularSlit.PhysicalAnnulusFamily
noncomputable section

/-- The two label matchings observed against the same physical reference
family commute. The theorem uses only the actual shared end-edge clocks
and interior separation, allowing distinct connectors to share roots. -/
theorem EndAlignment.physical_commute {G : FiniteMultigraph} {d : LocalDrawing G}
    {O I : JordanDisk} {r : ℕ} (hr : 0 < r)
    {V W Z : PhysicalAnnulusFamily d O I (Fin r)}
    {π ρ : Fin r ≃ Fin r} (hW : EndAlignment V W π) (hZ : EndAlignment V Z ρ)
    (C : SignedAnnulusChart O I) : ∀ i, π (ρ i) = ρ (π i) := by
  obtain ⟨m,hm⟩ : ∃ m, r = m+1 := ⟨r-1,by omega⟩
  subst r
  obtain ⟨X⟩ := V.clock_exists
  obtain ⟨Y⟩ := W.clock_exists
  obtain ⟨U⟩ := Z.clock_exists
  exact CylinderPath.fin_terminal_permutations_commute
    (X.cylinders C) (Y.cylinders C) (U.cylinders C) π ρ
    (fun _ => bottomClockTime) (fun _ => topClockTime)
    (V.sourcePenalty C) (V.targetPenalty C)
    (V.sourcePenalty_nonneg C) (V.targetPenalty_nonneg C)
    (fun _ => by change (1/4 : ℝ) ≤ 1-1/8; norm_num)
    (clock_sourcePenalty_zero X C) (clock_targetPenalty_zero X C)
    (fun i t ht => clock_bottom_positive X C i t
      (lt_of_lt_of_le (by change (0:ℝ) < 1/4; norm_num) ht))
    (fun i t ht => clock_top_positive X C i t
      (lt_of_lt_of_le (by change (0:ℝ) < 1/8; norm_num) ht))
    (hW.cylinder_clock_pair C X Y) (hZ.cylinder_clock_pair C X U)
    (X.interior_separated C) (Y.interior_separated C) (U.interior_separated C)

end
end Q23.Repair.AnnularSlit.PhysicalAnnulusFamily
#print axioms Q23.Repair.AnnularSlit.PhysicalAnnulusFamily.EndAlignment.physical_commute
