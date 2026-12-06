import RepairAnnularWorkFrameSpec

open Set
namespace Q23.Repair.CombingSwitch
section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s) (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)

theorem workRow_strictMono : StrictMono (rowIndex a b hroom) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [rowIndex] at h ⊢ <;> omega

private theorem frame_rail_edge_inj (P : GraphPath G) : Function.Injective P.edge := by
  intro i j h
  have hi := P.incidence i
  have hj := P.incidence j
  rw [← h] at hj
  rcases hi with ⟨a,b⟩|⟨a,b⟩ <;> rcases hj with ⟨c,d⟩|⟨c,d⟩
  · exact Fin.ext (congrArg (fun t : Fin (P.length+1) => t.val) (P.vertex_injective (a.symm.trans c)))
  · have h₁ := congrArg Fin.val (P.vertex_injective (a.symm.trans c))
    have h₂ := congrArg Fin.val (P.vertex_injective (b.symm.trans d))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have h₁ := congrArg Fin.val (P.vertex_injective (a.symm.trans c))
    have h₂ := congrArg Fin.val (P.vertex_injective (b.symm.trans d))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · exact Fin.ext (congrArg (fun t : Fin (P.length+1) => t.val) (P.vertex_injective (b.symm.trans d)))

private theorem frame_path_src_mem (P : GraphPath G) {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with h | h <;> exact ⟨_,h.1.symm⟩

private theorem interval_internal_index {P : GraphPath G} {l h : Fin (P.length+1)}
    (Q : AnnularRailInterval P l h) {x : G.Vertex} (hx : frameInterior Q.path x) :
    ∃ i : Fin (P.length+1), l.val < i.val ∧ i.val < h.val ∧ P.vertex i = x := by
  obtain ⟨j,hj0,hj1,rfl⟩ := hx
  have hV : Q.path.vertex j ∈ Q.path.vertexSet := ⟨j,rfl⟩
  rw [Q.vertices] at hV
  obtain ⟨i,hil,hih,eq⟩ := hV
  refine ⟨i,?_ ,?_,eq⟩
  · by_contra! hn
    have ei : i = l := Fin.ext (by omega)
    rw [ei,← Q.starts] at eq
    have jj := Q.path.vertex_injective (show Q.path.vertex 0 = Q.path.vertex j from eq)
    have v := congrArg Fin.val jj
    change 0 = j.val at v
    omega
  · by_contra! hn
    have ei : i = h := Fin.ext (by omega)
    rw [ei,← Q.finishes] at eq
    have jj := Q.path.vertex_injective (show Q.path.vertex (Fin.last _) = Q.path.vertex j from eq)
    have vv := congrArg Fin.val jj
    change Q.path.length = j.val at vv
    omega

/-- The original vertical pieces are exactly the subpaths from the far
port of a row contact to the near port of the next work-row contact. -/
theorem actual_work_vertical_gaps (chosen : Fin 3 ↪ Fin s) :
    Nonempty (WorkVerticalGaps R b hroom chosen) := by
  classical
  let P (c : Fin 3) := R.rail (chosen c)
  let C (r : Fin 4) (c : Fin 3) := R.gridContact (rowIndex a b hroom r,chosen c)
  have C_le (r : Fin 4) (c : Fin 3) : (C r c).lo.val ≤ (C r c).hi.val :=
    ((C r c).arc.index_of_vertex (C r c).lo ((C r c).arc.starts ▸ ⟨0,rfl⟩)).2
  have C_lt {r t : Fin 4} (hh : r < t) (c : Fin 3) : (C r c).hi.val < (C t c).lo.val :=
    R.toWeakRailedAnnulus.contact_indices_lt _ _ (workRow_strictMono b hroom hh)
      (chosen c) _ _ (C r c).hi_row (C t c).lo_row
  have C_between (r : Fin 4) (c : Fin 3) (i : Fin ((P c).length+1))
      (hrow : (P c).vertex i ∈ (R.circle (rowIndex a b hroom r)).cycle.vertexSet) :
      (C r c).lo.val ≤ i.val ∧ i.val ≤ (C r c).hi.val :=
    (C r c).arc.index_of_vertex i ((C r c).vertices.symm ▸ ⟨⟨i,rfl⟩,hrow⟩)
  have order (r : Fin 3) : r.castSucc < r.succ := by
    change r.val < r.val+1
    omega
  let Q (r c : Fin 3) : AnnularRailInterval (P c) (C r.castSucc c).hi (C r.succ c).lo :=
    Classical.choice (AnnularRailInterval.exists_of_le (C_lt (order r) c).le)
  have hpos (r c : Fin 3) : 0 < (Q r c).path.length := by
    by_contra! hn
    have hz : (0 : Fin ((Q r c).path.length+1)) = Fin.last (Q r c).path.length :=
      Fin.ext (by simpa using (show 0 = (Q r c).path.length by omega))
    have hp : (Q r c).path.start = (Q r c).path.finish := congrArg (Q r c).path.vertex hz
    rw [(Q r c).starts,(Q r c).finishes] at hp
    have hv := congrArg Fin.val ((P c).vertex_injective hp)
    exact (ne_of_lt (C_lt (order r) c)) hv
  have orderedGap {r t : Fin 3} (ht : r < t) (c : Fin 3) :
      (C r.succ c).lo.val ≤ (C t.castSucc c).hi.val := by
    have le : r.succ ≤ t.castSucc := by change r.val+1 ≤ t.val; exact ht
    rcases lt_or_eq_of_le le with h | h
    · exact (C_le _ _).trans ((C_lt h c).le.trans (C_le _ _))
    · rw [h]
      exact C_le _ _
  have sideRow (r : Fin 3) (z : Fin 4) : z ≤ r.castSucc ∨ r.succ ≤ z := by
    change z.val ≤ r.val ∨ r.val+1 ≤ z.val
    omega
  have below {z u : Fin 4} (h : z ≤ u) (c : Fin 3) :
      (C z c).hi.val ≤ (C u c).hi.val := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact (C_lt h c).le.trans (C_le _ _)
    · exact le_rfl
  have above {z u : Fin 4} (h : u ≤ z) (c : Fin 3) :
      (C u c).lo.val ≤ (C z c).lo.val := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact (C_le _ _).trans (C_lt h c).le
    · exact le_rfl
  refine ⟨{
    path := fun r c => (Q r c).path
    positive := hpos
    start := ?_
    finish := ?_
    vertices := fun r c => (Q r c).vertex_subset
    edges := fun r c => (Q r c).edge_subset
    clear := ?_
    edge_clear := ?_
    other_v := ?_
    other_e := ?_ }⟩
  · intro r c
    change (Q r c).path.start ∈ (C r.castSucc c).arc.path.vertexSet
    rw [(Q r c).starts,← (C r.castSucc c).arc.finishes]
    exact ⟨Fin.last _,rfl⟩
  · intro r c
    change (Q r c).path.finish ∈ (C r.succ c).arc.path.vertexSet
    rw [(Q r c).finishes,← (C r.succ c).arc.starts]
    exact ⟨0,rfl⟩
  · intro r c v hv z hz
    obtain ⟨i,hi,hj,eq⟩ := interval_internal_index (Q r c) hv
    have kk := C_between z c i (eq.symm ▸ hz)
    rcases sideRow r z with hh | hh
    · have hh' := below hh c
      omega
    · have hh' := above hh c
      omega
  · intro r c u z
    apply Set.disjoint_left.mpr
    intro e he hf
    by_cases h : c = u
    · subst u
      change e ∈ (C z c).arc.path.edgeSet at hf
      rw [(Q r c).edges] at he
      rw [(C z c).arc.edges] at hf
      obtain ⟨i,hil,hih,hei⟩ := he
      obtain ⟨j,hjl,hjh,hej⟩ := hf
      have eq := congrArg Fin.val (frame_rail_edge_inj (P c) (hei.trans hej.symm))
      rcases sideRow r z with h | h
      · have hh := below h c
        omega
      · have hh := above h c
        omega
    · exact Set.disjoint_left.mp (R.rails_disjoint _ _ (fun h' => h (chosen.injective h')))
        ((Q r c).vertex_subset (frame_path_src_mem _ he))
        ((C z u).arc.vertex_subset (frame_path_src_mem _ hf))
  · intro r c t d hne v hv hq
    by_cases h : c = d
    · subst d
      have hr : r ≠ t := fun h => hne (Prod.ext h rfl)
      obtain ⟨i,hi,hj,eq⟩ := interval_internal_index (Q r c) hv
      have kk := (Q t c).index_of_vertex i (eq.symm ▸ hq)
      rcases lt_or_gt_of_ne hr with hh|hh
      · have hh' := orderedGap hh c
        omega
      · have hh' := orderedGap hh c
        omega
    · have hv' : v ∈ (Q r c).path.vertexSet := by obtain ⟨j,_,_,he⟩ := hv; exact ⟨j,he⟩
      exact Set.disjoint_left.mp (R.rails_disjoint _ _ (fun h' => h (chosen.injective h')))
        ((Q r c).vertex_subset hv') ((Q t d).vertex_subset hq)
  · intro r c t d hne
    apply Set.disjoint_left.mpr
    intro e he hf
    by_cases h : c = d
    · subst d
      have hr : r ≠ t := fun h => hne (Prod.ext h rfl)
      rw [(Q r c).edges] at he
      rw [(Q t c).edges] at hf
      obtain ⟨i,hil,hih,hei⟩ := he
      obtain ⟨j,hjl,hjh,hej⟩ := hf
      have eq := congrArg Fin.val (frame_rail_edge_inj (P c) (hei.trans hej.symm))
      rcases lt_or_gt_of_ne hr with hh|hh
      · have hh' := orderedGap hh c
        omega
      · have hh' := orderedGap hh c
        omega
    · exact Set.disjoint_left.mp (R.rails_disjoint _ _ (fun h' => h (chosen.injective h')))
        ((Q r c).vertex_subset (frame_path_src_mem _ he))
        ((Q t d).vertex_subset (frame_path_src_mem _ hf))

end
end Q23.Repair.CombingSwitch
#print axioms Q23.Repair.CombingSwitch.actual_work_vertical_gaps
