import RepairHarrisSurgeryPortSpec
import RepairExplorationRevelation

open Set
namespace Q23.RepairPercolation.Harris

theorem actual_diamond_surgery_force : DiamondSurgeryFanForce := by
  classical
  intro n a F ω
  let S := (exterior_diamond_finite n).toFinset
  have hS : (↑S : Set Vertex) = diamond n := (exterior_diamond_finite n).coe_toFinset
  let P : Set Edge := innerEdges (diamond n)
  have Pfin : P.Finite := by
    rw [show P = innerEdges (↑S : Set Vertex) from congrArg innerEdges hS.symm]
    exact Exploration.inner_edges_finset_finite S
  let I := Pfin.toFinset
  let J := I.filter (fun e => ∃ x y, ∃ h : latticeAdj x y, e = edgeOfAdjacent x y h ∧ F.adj x y)
  have iiff (x y : Vertex) (h : latticeAdj x y) :
      edgeOfAdjacent x y h ∈ I ↔ x ∈ diamond n ∧ y ∈ diamond n := by
    rw [Set.Finite.mem_toFinset]
    change (∀ z ∈ s(x,y), z ∈ diamond n) ↔ _
    exact Sym2.forall_mem_pair
  have jiff (x y : Vertex) (h : latticeAdj x y) :
      edgeOfAdjacent x y h ∈ J ↔ F.adj x y := by
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,u,v,hh,he,had⟩
      have eq : s(x,y) = s(u,v) := congrArg Subtype.val he
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact had
      · exact F.symm had
    · intro had
      exact ⟨(iiff x y h).mpr (F.internal had).2,x,y,h,rfl,had⟩
  refine ⟨I,J,?_⟩
  intro x y
  constructor
  · rintro ⟨h,hopen⟩
    by_cases he : edgeOfAdjacent x y h ∈ I
    · exact Or.inl ((jiff x y h).mp (by simpa [forceFinite, he] using hopen))
    · exact Or.inr ⟨⟨h, by simpa [forceFinite, he] using hopen⟩,
        fun hxy => he ((iiff x y h).mpr hxy)⟩
  · rintro (had|⟨⟨h,ho⟩,hn⟩)
    · let h := (F.internal had).1
      have he := (iiff x y h).mpr (F.internal had).2
      exact ⟨h,by simp [forceFinite, he, (jiff x y h).mpr had]⟩
    · have he : edgeOfAdjacent x y h ∉ I := fun hmem => hn ((iiff x y h).mp hmem)
      exact ⟨h,by simpa [forceFinite, he] using ho⟩

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_diamond_surgery_force
