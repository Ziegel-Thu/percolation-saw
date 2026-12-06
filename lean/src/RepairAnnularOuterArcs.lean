import RepairAnnularNonalternatingArcs
import RepairConvexPerChordContact

open Set
namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph}

private theorem cycle_dist_formula' (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b = if a.val ≤ b.val then b.val-a.val else b.val+L-a.val := by
  unfold cycleForwardDistance
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i h
    rw [show b.val+L-a.val = b.val-a.val+L by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

/-- Two original open cycle arcs separate the two interlaced labels on the
circle after its anchor and the prescribed partner are removed. -/
theorem outer_arcs_of_anchored_alternation (d : LocalDrawing G) (C : GraphCycle G)
    (hl : C.edgeSet ⊆ d.localEdges) (z b a c : Fin C.length) (hz : z.val = 0)
    (hzb : z < b) (hba : b < a) (hac : a < c) :
    ∃ U V : Set Plane, U ⊆ d.cycleImage C ∧ V ⊆ d.cycleImage C ∧
      IsPreconnected U ∧ IsPreconnected V ∧
      Disjoint U {d.vertexPoint (C.vertex z),d.vertexPoint (C.vertex a)} ∧
      Disjoint V {d.vertexPoint (C.vertex z),d.vertexPoint (C.vertex a)} ∧
      d.cycleImage C ⊆ (U ∪ V) ∪ {d.vertexPoint (C.vertex z),d.vertexPoint (C.vertex a)} ∧
      d.vertexPoint (C.vertex b) ∈ U ∧ d.vertexPoint (C.vertex c) ∈ V := by
  have hza := hzb.trans hba
  obtain ⟨P,_,hpl,hps,hpt,hpv,hpe⟩ := graphCycle_forward_arc C z a hza.ne
  obtain ⟨Q,_,hql,hqs,hqt,hqv,hqe⟩ := graphCycle_forward_arc C a z hza.ne.symm
  have subV (F : GraphPath G) (i j : Fin C.length) (hV : F.vertexSet =
      {v | ∃ k : Fin C.length, v = C.vertex k ∧
        cycleForwardDistance C.length i k ≤ cycleForwardDistance C.length i j}) :
      F.vertexSet ⊆ C.vertexSet := by
    rw [hV]
    rintro _ ⟨k,rfl,_⟩
    exact ⟨k,rfl⟩
  have subE (F : GraphPath G) (i j : Fin C.length) (hE : F.edgeSet =
      {e | ∃ k : Fin C.length, e = C.edge k ∧
        cycleForwardDistance C.length i k < cycleForwardDistance C.length i j}) :
      F.edgeSet ⊆ C.edgeSet := by
    rw [hE]
    rintro _ ⟨k,rfl,_⟩
    exact ⟨k,rfl⟩
  have mono {F : GraphPath G} (hF : F.vertexSet ⊆ C.vertexSet)
      (hE : F.edgeSet ⊆ C.edgeSet) : d.pathImage F ⊆ d.cycleImage C := by
    rintro x (⟨v,hv,rfl⟩ | hx)
    · exact Or.inl ⟨v,hF hv,rfl⟩
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hef,hx⟩ := Set.mem_iUnion.mp he
      exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hE hef,hx⟩⟩)
  have valP (j : Fin C.length) :
      cycleForwardDistance C.length z j = j.val := by
    rw [cycle_dist_formula',if_pos (by omega),hz,Nat.sub_zero]
  have valQ (j : Fin C.length) (hj : a ≤ j) :
      cycleForwardDistance C.length a j = j.val-a.val := by
    rw [cycle_dist_formula',if_pos (show a.val ≤ j.val from hj)]
  have valZ : cycleForwardDistance C.length a z = C.length-a.val := by
    rw [cycle_dist_formula',if_neg (show ¬ a.val ≤ z.val from not_le_of_gt hza),hz,Nat.zero_add]
  have cover : d.cycleImage C ⊆ d.pathImage P ∪ d.pathImage Q := by
    rintro x (⟨v,⟨j,rfl⟩,rfl⟩ | he)
    · by_cases hj : j ≤ a
      · exact Or.inl (Or.inl ⟨_,hpv.symm ▸ ⟨j,rfl,by simpa only [valP] using (show j.val ≤ a.val from hj)⟩,rfl⟩)
      · have h : C.vertex j ∈ Q.vertexSet := by
          rw [hqv]
          exact ⟨j,rfl,by rw [valQ j (le_of_lt (lt_of_not_ge hj)),valZ]; omega⟩
        exact Or.inr (Or.inl ⟨_,h,rfl⟩)
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp he
      obtain ⟨⟨j,rfl⟩,hx⟩ := Set.mem_iUnion.mp he
      by_cases hj : j < a
      · have h : C.edge j ∈ P.edgeSet := by rw [hpe]; exact ⟨j,rfl,by simpa only [valP] using (show j.val < a.val from hj)⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨h,hx⟩⟩))
      · have h : C.edge j ∈ Q.edgeSet := by
          rw [hqe]
          exact ⟨j,rfl,by rw [valQ j (le_of_not_gt hj),valZ]; have := j.isLt; omega⟩
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨h,hx⟩⟩))
  let Z : Set Plane := {d.vertexPoint (C.vertex z),d.vertexPoint (C.vertex a)}
  have eqP : d.pathInterior P = d.pathImage P \ Z := by simp [LocalDrawing.pathInterior,hps,hpt,Z]
  have eqQ : d.pathInterior Q = d.pathImage Q \ Z := by
    simp [LocalDrawing.pathInterior,hqs,hqt,Z,pair_comm]
  refine ⟨d.pathInterior P,d.pathInterior Q,?_,?_,
    d.isPreconnected_pathInterior P hpl ((subE P z a hpe).trans hl),
    d.isPreconnected_pathInterior Q hql ((subE Q a z hqe).trans hl),?_,?_,?_,?_,?_⟩
  · exact sdiff_subset.trans (mono (subV P z a hpv) (subE P z a hpe))
  · exact sdiff_subset.trans (mono (subV Q a z hqv) (subE Q a z hqe))
  · rw [eqP]
    exact Set.disjoint_left.mpr (fun _ h h' => h.2 h')
  · rw [eqQ]
    exact Set.disjoint_left.mpr (fun _ h h' => h.2 h')
  · intro x hx
    by_cases hh : x ∈ Z
    · exact Or.inr hh
    · rcases cover hx with h | h
      · exact Or.inl (Or.inl (eqP.symm ▸ ⟨h,hh⟩))
      · exact Or.inl (Or.inr (eqQ.symm ▸ ⟨h,hh⟩))
  · rw [eqP]
    constructor
    · refine Or.inl ⟨_,?_,rfl⟩
      rw [hpv]
      exact ⟨b,rfl,by simpa only [valP] using (show b.val ≤ a.val from hba.le)⟩
    · rintro (h | h)
      · exact hzb.ne ((C.vertex_injective (d.vertex_injective h)).symm)
      · exact hba.ne (C.vertex_injective (d.vertex_injective h))
  · rw [eqQ]
    constructor
    · refine Or.inl ⟨_,?_,rfl⟩
      rw [hqv]
      exact ⟨c,rfl,by rw [valQ c hac.le,valZ]; have := c.isLt; omega⟩
    · rintro (h | h)
      · exact (hza.trans hac).ne ((C.vertex_injective (d.vertex_injective h)).symm)
      · exact hac.ne ((C.vertex_injective (d.vertex_injective h)).symm)

#print axioms outer_arcs_of_anchored_alternation
end Q23.Repair.AnnularSlit
