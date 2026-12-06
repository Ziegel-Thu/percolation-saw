import RepairHarrisUniqueExteriorGeometry
import RepairHarrisUniqueMeasurable

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

/-- Deterministic diamond exhaustion of three actual old infinite components.
All boundary roots retain membership in their old components. -/
theorem count_top_exterior_exhaustion (ω : Environment) (hk : clusterCount ω = ⊤) :
    ∃ n : ℕ, 0 < n ∧ ω ∈ ThreeExterior n := by
  classical
  obtain ⟨a, ha, hdis⟩ := (clusterCount_ge_nat_iff_distinct_roots ω 3).mp
    (show (3 : ℕ∞) ≤ clusterCount ω by rw [hk]; exact le_top)
  obtain ⟨n, hn, had⟩ := three_roots_fit_diamond a
  have hboundary (i : Fin 3) :=
    infinite_root_has_diamond_exterior n ω (a i) (had i) (ha i)
  choose b hbdy hconn hinf using hboundary
  refine ⟨n, hn, b, fun i => ⟨hbdy i, hinf i⟩, ?_⟩
  intro i j hij
  exact different_old_clusters_keep_exterior_distinct
    n ω (a i) (a j) (b i) (b j) (hdis i j hij) (hconn i) (hconn j)

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.count_top_exterior_exhaustion
