import RepairHarrisUniqueExteriorCover

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

theorem exterior_diamond_finite (n : ℕ) : (diamond n).Finite := by
  apply (Set.finite_Icc ((-(n : ℤ), -(n : ℤ)) : Vertex) (n, n)).subset
  intro v hv
  change v.1.natAbs + v.2.natAbs ≤ n at hv
  have hx : (v.1.natAbs : ℤ) ≤ n := by
    exact_mod_cast (show v.1.natAbs ≤ n by omega)
  have hy : (v.2.natAbs : ℤ) ≤ n := by
    exact_mod_cast (show v.2.natAbs ≤ n by omega)
  have hx' : |v.1| ≤ (n : ℤ) := by simpa only [Int.natCast_natAbs] using hx
  have hy' : |v.2| ≤ (n : ℤ) := by simpa only [Int.natCast_natAbs] using hy
  exact ⟨⟨(abs_le.mp hx').1, (abs_le.mp hy').1⟩,
    ⟨(abs_le.mp hx').2, (abs_le.mp hy').2⟩⟩

/-- A lattice edge exiting a closed diamond starts at its exact boundary. -/
theorem diamond_exit_boundary (n : ℕ) (x y : Vertex)
    (hx : x ∈ diamond n) (hy : y ∉ diamond n) (hxy : latticeAdj x y) :
    x.1.natAbs + x.2.natAbs = n := by
  have hxstep : y.1.natAbs ≤ x.1.natAbs + (x.1 - y.1).natAbs := by
    have h := Int.natAbs_sub_le x.1 (x.1 - y.1)
    have heq : x.1 - (x.1 - y.1) = y.1 := by omega
    rwa [heq] at h
  have hystep : y.2.natAbs ≤ x.2.natAbs + (x.2 - y.2).natAbs := by
    have h := Int.natAbs_sub_le x.2 (x.2 - y.2)
    have heq : x.2 - (x.2 - y.2) = y.2 := by omega
    rwa [heq] at h
  change x.1.natAbs + x.2.natAbs ≤ n at hx
  change ¬ y.1.natAbs + y.2.natAbs ≤ n at hy
  change (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1 at hxy
  omega

/-- A finite family of old roots fits in one positive-radius diamond. -/
theorem three_roots_fit_diamond (a : Fin 3 → Vertex) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, a i ∈ diamond n := by
  let M : ℕ := Finset.univ.sup (fun i : Fin 3 => (a i).1.natAbs + (a i).2.natAbs)
  refine ⟨M + 1, Nat.succ_pos _, ?_⟩
  intro i
  have hi : (a i).1.natAbs + (a i).2.natAbs ≤ M :=
    Finset.le_sup (f := fun i : Fin 3 => (a i).1.natAbs + (a i).2.natAbs)
      (Finset.mem_univ i)
  change (a i).1.natAbs + (a i).2.natAbs ≤ M + 1
  omega

/-- Deleting edges internal to a finite diamond leaves an infinite exterior
component rooted on its boundary in the same old component as the given root. -/
theorem infinite_root_has_diamond_exterior (n : ℕ) (ω : Environment) (v : Vertex)
    (hv : v ∈ diamond n) (hinf : inInfiniteCluster ω v) :
    ∃ b : Vertex, b.1.natAbs + b.2.natAbs = n ∧
      b ∈ openCluster ω v ∧ (exteriorCluster n ω b).Infinite := by
  have hB : {b : Vertex | b.1.natAbs + b.2.natAbs = n}.Finite :=
    (exterior_diamond_finite n).subset fun b hb => le_of_eq hb
  exact finite_region_infinite_exterior_root (openAdj ω) (diamond n)
    {b : Vertex | b.1.natAbs + b.2.natAbs = n} (exterior_diamond_finite n) hB
    (fun x y hx hy hxy => by
      obtain ⟨hadj, _hopen⟩ := hxy
      exact diamond_exit_boundary n x y hx hy hadj) v hv hinf

/-- Exterior connectivity cannot join two different old open components. -/
theorem different_old_clusters_keep_exterior_distinct
    (n : ℕ) (ω : Environment) (v w a b : Vertex)
    (hvw : w ∉ openCluster ω v)
    (hva : a ∈ openCluster ω v) (hwb : b ∈ openCluster ω w) :
    b ∉ exteriorCluster n ω a := by
  intro hab
  have hab' : b ∈ openCluster ω a := Relation.ReflTransGen.mono
    (fun _ _ h => h.1) a b hab
  have hbw : w ∈ openCluster ω b := by
    rw [← cluster_eq_of_connected ω hwb]
    exact Relation.ReflTransGen.refl
  exact hvw ((hva.trans hab').trans hbw)

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.infinite_root_has_diamond_exterior
#print axioms Q23.RepairPercolation.Harris.three_roots_fit_diamond
#print axioms Q23.RepairPercolation.Harris.different_old_clusters_keep_exterior_distinct
