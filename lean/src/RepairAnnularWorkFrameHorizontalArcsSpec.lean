import RepairAnnularWorkFrameVertical

open Set
namespace Q23.Repair.CombingSwitch
section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s) (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)

/-- Re-indexed genuine work circles and representatives of their contact paths. -/
structure WorkHorizontalOrder (selected : Finset (Fin s)) where
  chosen : Fin 3 ↪ Fin s
  used : ∀ c, chosen c ∈ selected
  row : Fin 4 → GraphCycle G
  row_v : ∀ r, (row r).vertexSet = (R.circle (rowIndex a b hroom r)).cycle.vertexSet
  row_e : ∀ r, (row r).edgeSet = (R.circle (rowIndex a b hroom r)).cycle.edgeSet
  pos : (r : Fin 4) → Fin s → Fin (row r).length
  pos_contact : ∀ r t, (row r).vertex (pos r t) ∈
    (R.gridContact (rowIndex a b hroom r,t)).arc.path.vertexSet
  pos_forward : ∀ r (c : Fin 2), pos r (chosen c.castSucc) < pos r (chosen c.succ)
  pos_no_other : ∀ r (c : Fin 2) t, t ∈ selected →
    t ≠ chosen c.castSucc → t ≠ chosen c.succ →
    ¬ (pos r (chosen c.castSucc) < pos r t ∧ pos r t < pos r (chosen c.succ))

variable {R b hroom} {selected : Finset (Fin s)}

structure SingleHorizontalGap (O : WorkHorizontalOrder R b hroom selected)
    (r : Fin 4) (c : Fin 2) where
  path : GraphPath G
  positive : 0 < path.length
  start : path.start ∈
    (workContact R b hroom O.chosen (Grid43Segment.horizontal r c).first).vertexSet
  finish : path.finish ∈
    (workContact R b hroom O.chosen (Grid43Segment.horizontal r c).last).vertexSet
  vertices_idx : ∀ v ∈ path.vertexSet, ∃ k, (O.row r).vertex k = v ∧
    O.pos r (O.chosen c.castSucc) ≤ k ∧ k ≤ O.pos r (O.chosen c.succ)
  interior_idx : ∀ v, frameInterior path v → ∃ k, (O.row r).vertex k = v ∧
    O.pos r (O.chosen c.castSucc) < k ∧ k < O.pos r (O.chosen c.succ)
  edges_idx : ∀ e ∈ path.edgeSet, ∃ k, (O.row r).edge k = e ∧
    O.pos r (O.chosen c.castSucc) ≤ k ∧ k < O.pos r (O.chosen c.succ)
  clear : ∀ v, frameInterior path v → ∀ t ∈ selected, v ∉ (R.rail t).vertexSet
  edge_clear : ∀ t ∈ selected, Disjoint path.edgeSet (R.rail t).edgeSet

theorem horizontal_gaps_from_single (O : WorkHorizontalOrder R b hroom selected)
    (F : ∀ r c, SingleHorizontalGap O r c) : Nonempty (WorkHorizontalGaps R b hroom selected) := by
  have hv (r c) : (F r c).path.vertexSet ⊆ (R.circle (rowIndex a b hroom r)).cycle.vertexSet := by
    rw [← O.row_v]
    intro v h
    obtain ⟨k, hk, _⟩ := (F r c).vertices_idx v h
    exact ⟨k,hk⟩
  have he (r c) : (F r c).path.edgeSet ⊆ (R.circle (rowIndex a b hroom r)).cycle.edgeSet := by
    rw [← O.row_e]
    intro e h
    obtain ⟨k, hk, _⟩ := (F r c).edges_idx e h
    exact ⟨k,hk⟩
  refine ⟨{
    chosen := O.chosen
    used := O.used
    path := fun r c => (F r c).path
    positive := fun r c => (F r c).positive
    start := fun r c => (F r c).start
    finish := fun r c => (F r c).finish
    vertices := hv
    edges := he
    clear := fun r c => (F r c).clear
    edge_clear := fun r c => (F r c).edge_clear
    other_v := ?_
    other_e := ?_ }⟩
  · intro r c u d hne v hi hv'
    by_cases h : r = u
    · subst u
      have hcd : c ≠ d := fun hcd => hne (by rw [hcd])
      obtain ⟨i,hi,hil,hih⟩ := (F r c).interior_idx _ hi
      obtain ⟨j,hj,hjl,hjh⟩ := (F r d).vertices_idx _ hv'
      have e := (O.row r).vertex_injective (hi.trans hj.symm)
      subst j
      fin_cases c <;> fin_cases d
      · exact hcd rfl
      · exact (not_lt_of_ge hjl) hih
      · exact (not_lt_of_ge hjh) hil
      · exact hcd rfl
    · obtain ⟨i,_,_,rfl⟩ := hi
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint _ _ ((workRow_strictMono b hroom).injective.ne h))
        (hv _ _ ⟨i,rfl⟩) (hv _ _ hv')
  · intro r c u d hne
    rw [Set.disjoint_left]
    intro e hE hE'
    by_cases h : r = u
    · subst u
      have hcd : c ≠ d := fun hcd => hne (by rw [hcd])
      obtain ⟨i,hi,hil,hih⟩ := (F r c).edges_idx _ hE
      obtain ⟨j,hj,hjl,hjh⟩ := (F r d).edges_idx _ hE'
      have eq := (O.row r).edge_injective (hi.trans hj.symm)
      subst j
      fin_cases c <;> fin_cases d
      · exact hcd rfl
      · exact (not_lt_of_ge hjl) hih
      · exact (not_lt_of_ge hil) hjh
      · exact hcd rfl
    · have src_mem (P : GraphPath G) (h : e ∈ P.edgeSet) : G.src e ∈ P.vertexSet := by
        obtain ⟨i,rfl⟩ := h
        rcases P.incidence i with h | h <;> exact ⟨_,h.1.symm⟩
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint _ _ ((workRow_strictMono b hroom).injective.ne h))
        (hv _ _ (src_mem _ hE)) (hv _ _ (src_mem _ hE'))

end
end Q23.Repair.CombingSwitch
#print axioms Q23.Repair.CombingSwitch.horizontal_gaps_from_single
