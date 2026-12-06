import RepairHarrisUniqueExteriorData

open Set
namespace Q23.RepairPercolation.Harris

/-- A finite path from inside a region is covered by the region and exterior
paths from boundary roots that remain connected to the original root. -/
theorem region_connected_exterior_cover {α : Type*}
    (r : α → α → Prop) (D B : Set α)
    (hboundary : ∀ x y, x ∈ D → y ∉ D → r x y → x ∈ B)
    (v : α) (hv : v ∈ D) :
    {w | Relation.ReflTransGen r v w} ⊆
      D ∪ ⋃ b ∈ B ∩ {b | Relation.ReflTransGen r v b},
        {w | Relation.ReflTransGen
          (fun x y => r x y ∧ ¬ (x ∈ D ∧ y ∈ D)) b w} := by
  intro w hw
  induction hw with
  | refl => exact Or.inl hv
  | @tail y z hprefix hstep ih =>
    by_cases hz : z ∈ D
    · exact Or.inl hz
    · right
      have hext : r y z ∧ ¬ (y ∈ D ∧ z ∈ D) :=
        ⟨hstep, fun hboth => hz hboth.2⟩
      by_cases hy : y ∈ D
      · exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr
          ⟨⟨hboundary y z hy hz hstep, hprefix⟩, Relation.ReflTransGen.single hext⟩⟩
      · rcases ih with hy' | hcovered
        · exact False.elim (hy hy')
        · obtain ⟨b, hcovered⟩ := Set.mem_iUnion.mp hcovered
          obtain ⟨hb, hreach⟩ := Set.mem_iUnion.mp hcovered
          exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hreach.tail hext⟩⟩

/-- An infinite reachable set cannot be covered by a finite region and
finitely many finite exterior components from its connected boundary roots. -/
theorem finite_region_infinite_exterior_root {α : Type*}
    (r : α → α → Prop) (D B : Set α) (hD : D.Finite) (hB : B.Finite)
    (hboundary : ∀ x y, x ∈ D → y ∉ D → r x y → x ∈ B)
    (v : α) (hv : v ∈ D) (hinf : {w | Relation.ReflTransGen r v w}.Infinite) :
    ∃ b, b ∈ B ∧ Relation.ReflTransGen r v b ∧
      {w | Relation.ReflTransGen
        (fun x y => r x y ∧ ¬ (x ∈ D ∧ y ∈ D)) b w}.Infinite := by
  classical
  by_contra hnone
  have hseeds : (B ∩ {b | Relation.ReflTransGen r v b}).Finite :=
    hB.subset Set.inter_subset_left
  have hcover : (D ∪ ⋃ b ∈ B ∩ {b | Relation.ReflTransGen r v b},
      {w | Relation.ReflTransGen
        (fun x y => r x y ∧ ¬ (x ∈ D ∧ y ∈ D)) b w}).Finite := by
    apply hD.union
    apply hseeds.biUnion
    intro b hb
    exact Set.not_infinite.mp (fun hi => hnone ⟨b, hb.1, hb.2, hi⟩)
  exact hinf.not_finite (hcover.subset
    (region_connected_exterior_cover r D B hboundary v hv))

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.region_connected_exterior_cover
#print axioms Q23.RepairPercolation.Harris.finite_region_infinite_exterior_root
