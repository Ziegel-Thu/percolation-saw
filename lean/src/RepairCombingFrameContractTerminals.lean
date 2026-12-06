import RepairCombingFrameContractSpec

open Set
namespace Q23.Repair.CombingSwitch

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}

theorem frame_terminal_image (F : Frame R b hroom S selected)
    (Q : FramePhysicalQuotient F) (I : FrameGridImage F Q)
    (T : Set G.Vertex) (hS : TerminalCycle G T S)
    (hTframe : Disjoint T F.vertices) :
    Nonempty (FrameTerminalImage F Q I T) := by
  have hsingle (t : G.Vertex) (ht : t ∈ T) :
      (Q.model.branchPath (Q.q t)).vertexSet = {t} := by
    have hmem : t ∈ (Q.model.branchPath (Q.q t)).vertexSet := by
      rw [← Q.fiber_exact]
      rfl
    rcases Q.branch_cases (Q.q t) with hzero | ⟨n, hn⟩
    · ext v
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hmem
        have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        simpa only [hij, hj, Set.mem_singleton_iff]
      · rintro rfl
        exact hmem
    · rw [hn] at hmem
      exact (Set.disjoint_left.mp hTframe ht
        (Or.inl (Set.mem_iUnion.mpr ⟨n, hmem⟩))).elim
  exact ⟨{
    terminals := Q.q '' T
    source_terminal := by
      rintro x ⟨t, ht, rfl⟩
      exact (Q.source_vertex_iff t).mpr (hS ht)
    terminal_forward := fun t ht => ⟨Q.q t, ⟨t, ht, rfl⟩, hsingle t ht⟩
    terminal_backward := by
      rintro x ⟨t, ht, rfl⟩
      exact ⟨t, ht, hsingle t ht⟩
    grid_no_terminals := by
      apply Set.disjoint_left.mpr
      rintro x ⟨t, ht, rfl⟩ hx
      obtain ⟨v, hv, hvq⟩ := I.grid_representatives _ hx
      have hvt : v ∈ (Q.model.branchPath (Q.q t)).vertexSet := by
        rw [← Q.fiber_exact]
        exact hvq
      rw [hsingle t ht] at hvt
      exact Set.disjoint_left.mp hTframe ht ((Set.mem_singleton_iff.mp hvt) ▸ hv)
  }⟩

end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.frame_terminal_image
