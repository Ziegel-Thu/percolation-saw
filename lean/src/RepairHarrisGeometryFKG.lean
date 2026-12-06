import RepairHarrisGeometryArmLimit
import RepairHarrisGeometryMissLimit
import RepairHarrisFiniteCorrelation
import RepairHarrisSquareSupport

open Set MeasureTheory Topology Filter
open scoped BigOperators
namespace Q23.RepairPercolation.Harris

/-- The original finite-square FKG leaf, now a real combination of finite
coordinate support, the actual product marginal, and finite-product FKG. -/
theorem finite_square_complements_fkg (p : ℝ) (lo hi : ℤ) (m : ℕ) :
    (∏ s : Fin 4, (percolationMeasure p (SquareArmCutoff lo hi s m)ᶜ).toReal) ≤
      (percolationMeasure p (SquareMissCutoff lo hi m)).toReal := by
  obtain ⟨I, A, hA, hrep⟩ := square_cutoff_finite_lower_representation lo hi m
  have hjoint : SquareMissCutoff lo hi m = I.restrict ⁻¹' (⋂ s : Fin 4, A s) := by
    ext ω
    simp only [SquareMissCutoff, Set.mem_iInter, hrep, Set.mem_preimage]
  calc
    (∏ s : Fin 4, (percolationMeasure p (SquareArmCutoff lo hi s m)ᶜ).toReal) =
        ∏ s : Fin 4, cubeProbability p (A s) := by
      apply Finset.prod_congr rfl
      intro s _
      rw [hrep s]
      exact finite_restriction_probability p I (A s)
    _ ≤ cubeProbability p (⋂ s : Fin 4, A s) := cube_lower_family_fkg p A hA
    _ = (percolationMeasure p (SquareMissCutoff lo hi m)).toReal := by
      rw [hjoint]
      exact (finite_restriction_probability p I (⋂ s : Fin 4, A s)).symm

/-- Infinite exterior-arm FKG is an actual limit of the finite cylinder
inequalities, separate from the affine product-law symmetry argument. -/
theorem square_side_complements_fkg (p : ℝ) (lo hi : ℤ) :
    (∏ s : Fin 4, (percolationMeasure p (SquareArm lo hi s)ᶜ).toReal) ≤
      (percolationMeasure p (SquareMiss lo hi)).toReal := by
  have hprod := tendsto_finsetProd (Finset.univ : Finset (Fin 4))
    (fun s _ => square_arm_complement_limit p lo hi s)
  exact le_of_tendsto_of_tendsto' hprod (square_miss_cutoff_limit p lo hi)
    (fun m => finite_square_complements_fkg p lo hi m)

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.finite_square_complements_fkg
#print axioms Q23.RepairPercolation.Harris.square_side_complements_fkg
