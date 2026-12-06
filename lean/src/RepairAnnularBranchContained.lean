import RepairAnnularCompressRails

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph}

/-- A physical path carried in another simple path contains the original
edge between any two consecutive carrier vertices that it visits. -/
theorem graphPath_contained_adjacent_edge (P B : GraphPath G)
    (hE : B.edgeSet ⊆ P.edgeSet) (k : Fin P.length)
    (hs : P.vertex k.castSucc ∈ B.vertexSet) (ht : P.vertex k.succ ∈ B.vertexSet) :
    P.edge k ∈ B.edgeSet := by
  by_contra hn
  let L : Set G.Vertex := {x | ∃ i : Fin (P.length+1), i.val ≤ k.val ∧ P.vertex i = x}
  have lr (i : Fin (P.length+1)) : P.vertex i ∈ L ↔ i.val ≤ k.val := by
    constructor
    · rintro ⟨j,hj,hji⟩
      rwa [P.vertex_injective hji] at hj
    · exact fun hi => ⟨i,hi,rfl⟩
  have step (i : Fin B.length) : B.vertex i.castSucc ∈ L ↔ B.vertex i.succ ∈ L := by
    obtain ⟨j,hj⟩ := hE (show B.edge i ∈ B.edgeSet from ⟨i,rfl⟩)
    have hjk : j ≠ k := by
      rintro rfl
      exact hn ⟨i,hj.symm⟩
    have hjneq : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    have hh : P.vertex j.castSucc ∈ L ↔ P.vertex j.succ ∈ L := by
      rw [lr,lr]
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega
    have hP := P.incidence j
    have hB := B.incidence i
    rw [hj] at hP
    rcases hP with hp | hp <;> rcases hB with hb | hb
    · rw [← hp.1,← hp.2] at hh
      rwa [← hb.1,← hb.2]
    · rw [← hp.1,← hp.2] at hh
      rw [← hb.2,← hb.1]
      exact hh.symm
    · rw [← hp.2,← hp.1] at hh
      rw [← hb.1,← hb.2]
      exact hh.symm
    · rw [← hp.2,← hp.1] at hh
      rwa [← hb.2,← hb.1]
  have all (i : Fin (B.length+1)) : B.vertex i ∈ L ↔ B.start ∈ L := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (step i).symm.trans ih
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have hL : P.vertex k.succ ∈ L := hj ▸ (all j).mpr ((all i).mp (hi.symm ▸ (lr _).mpr le_rfl))
  have he := (lr _).mp hL
  simp at he

#print axioms graphPath_contained_adjacent_edge
end Q23.Repair
