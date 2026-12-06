import RepairUniformSupplyPieces

open Set
namespace Q23.Repair

private theorem supply_adj_symm {a b : Vertex} (h : latticeAdj a b) : latticeAdj b a := by
  simpa only [latticeAdj, ← neg_sub a.1 b.1, ← neg_sub a.2 b.2, Int.natAbs_neg] using h

private theorem supply_adj_flip_parity {a b : Vertex} (h : latticeAdj a b) :
    (a.1+a.2) % 2 ≠ (b.1+b.2) % 2 := by
  unfold latticeAdj at h
  have h₁ : Int.natAbs (a.1-b.1) ≤ 1 := by omega
  have h₂ : Int.natAbs (a.2-b.2) ≤ 1 := by omega
  have hz₁ : |a.1-b.1| ≤ 1 := by
    have h' : (Int.natAbs (a.1-b.1) : ℤ) ≤ 1 := by exact_mod_cast h₁
    simpa only [Int.natCast_natAbs] using h'
  have hz₂ : |a.2-b.2| ≤ 1 := by
    have h' : (Int.natAbs (a.2-b.2) : ℤ) ≤ 1 := by exact_mod_cast h₂
    simpa only [Int.natCast_natAbs] using h'
  rcases abs_le.mp hz₁ with ⟨h₁a,h₁b⟩
  rcases abs_le.mp hz₂ with ⟨h₂a,h₂b⟩
  have hs : Int.natAbs (a.1-b.1) = 0 ∨ Int.natAbs (a.2-b.2) = 0 := by omega
  rcases hs with hs|hs <;> rw [Int.natAbs_eq_zero, sub_eq_zero] at hs
  · rw [hs,sub_self,Int.natAbs_zero,zero_add] at h
    have hn : a.2 ≠ b.2 := by intro he; simp [he] at h
    omega
  · rw [hs,sub_self,Int.natAbs_zero,add_zero] at h
    have hn : a.1 ≠ b.1 := by intro he; simp [he] at h
    omega

theorem UniformSupplyLatticeGraph.cycle_adjacent (P : UniformSupplyLatticeGraph)
    (C : GraphCycle P.graph) (i : Fin C.length) :
    latticeAdj (P.vertex (C.vertex i))
      (P.vertex (C.vertex (cycleNext C.length (by have := C.length_ge_two; omega) i))) := by
  rcases C.incidence i with ⟨hs,ht⟩|⟨hs,ht⟩
  · rw [← hs,← ht]; exact P.adjacent _
  · rw [← hs,← ht]; exact supply_adj_symm (P.adjacent _)

theorem UniformSupplyLatticeGraph.cycle_length_ge_four (P : UniformSupplyLatticeGraph)
    (C : GraphCycle P.graph) : 4 ≤ C.length := by
  by_contra hN
  have h₂ := C.length_ge_two
  have hd : C.length = 2 ∨ C.length = 3 := by omega
  let i : Fin C.length := ⟨0,by omega⟩
  let j : Fin C.length := ⟨1,by omega⟩
  have hij : i ≠ j := by
    intro h
    have hq : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hs : cycleNext C.length (by omega) i = j := by
    apply Fin.ext
    change 1 % C.length = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hi := P.cycle_adjacent C i
  have hj := P.cycle_adjacent C j
  rw [hs] at hi
  rcases hd with h2 | h3
  · have ht : cycleNext C.length (by omega) j = i := by
      apply Fin.ext
      change 2 % C.length = 0
      simp [h2]
    rw [ht] at hj
    have e₁ := (P.bond_incident hi).mpr (by simpa only [hs] using C.incidence i)
    have e₂ := (P.bond_incident hj).mpr (by simpa only [ht] using C.incidence j)
    have hq : edgeOfAdjacent _ _ hi = edgeOfAdjacent _ _ hj := by
      apply Subtype.ext
      exact Sym2.eq_swap
    exact hij (C.edge_injective (P.edge_injective (e₁.trans (hq.trans e₂.symm))))
  · let k : Fin C.length := ⟨2,by omega⟩
    have ht : cycleNext C.length (by omega) j = k := by
      apply Fin.ext
      change 2 % C.length = 2
      simp [h3]
    have hu : cycleNext C.length (by omega) k = i := by
      apply Fin.ext
      change 3 % C.length = 0
      simp [h3]
    have hk := P.cycle_adjacent C k
    rw [ht] at hj
    rw [hu] at hk
    have A := supply_adj_flip_parity hi
    have B := supply_adj_flip_parity hj
    have D := supply_adj_flip_parity hk
    omega

/-- The exact physical simple cycle as the lattice circle used by the
ray-parity lemmas; including all its vertices adds no geometric point. -/
def UniformSupplyLatticeGraph.toLatticeCircle (P : UniformSupplyLatticeGraph)
    (C : EmbeddedJordanCycle P.drawing) : EndpointLatticeCircle where
  disk := C.disk
  length := C.cycle.length
  length_ge_four := P.cycle_length_ge_four C.cycle
  vertex := P.vertex ∘ C.cycle.vertex
  vertex_injective := P.vertex_injective.comp C.cycle.vertex_injective
  adjacent := P.cycle_adjacent C.cycle
  trace_eq_boundary := by
    rw [← C.image_eq_boundary]
    ext p
    constructor
    · rintro ⟨i,hi⟩
      apply Or.inr
      refine mem_iUnion₂.mpr ⟨C.cycle.edge i,⟨i,rfl⟩,?_⟩
      rw [P.drawing_edgeImage]
      rcases C.cycle.incidence i with ⟨hs,ht⟩|⟨hs,ht⟩
      · rwa [hs,ht]
      · rwa [hs,ht,segment_symm]
    · intro hp
      change p ∈ (latticePoint ∘ P.vertex) '' C.cycle.vertexSet ∪
        ⋃ e ∈ C.cycle.edgeSet, P.drawing.edgeImage e at hp
      rcases hp with ⟨_,⟨i,rfl⟩,rfl⟩ | hp
      · exact ⟨i,left_mem_segment _ _ _⟩
      · obtain ⟨e,⟨i,rfl⟩,hi⟩ := mem_iUnion₂.mp hp
        rw [P.drawing_edgeImage] at hi
        refine ⟨i,?_⟩
        rcases C.cycle.incidence i with ⟨hs,ht⟩|⟨hs,ht⟩
        · rwa [hs,ht] at hi
        · rwa [hs,ht,segment_symm] at hi

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyLatticeGraph.cycle_length_ge_four
#print axioms Q23.Repair.UniformSupplyLatticeGraph.toLatticeCircle
