import RepairDryWellPreparationCollapseModel
import RepairDryWellArmOrder
import RepairCombingCutCapShortcut

open Set
namespace Q23.Repair

private theorem contact_shortcut_onePath {F : FiniteMultigraph}
    (e : F.Edge) (v w : F.Vertex) (hvw : v ≠ w) (he : F.Incident e v w) :
    ∃ R : GraphPath F, R.start = v ∧ R.finish = w ∧
      R.vertexSet = {v,w} ∧ R.edgeSet = {e} := by
  let R : GraphPath F := {
    length := 1
    vertex := ![v,w]
    edge := fun _ => e
    vertex_injective := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    incidence := by
      intro i
      fin_cases i
      exact he }
  refine ⟨R,rfl,rfl,?_,?_⟩
  · ext z
    change (∃ j : Fin 2, ![v,w] j = z) ↔ z ∈ ({v,w} : Set F.Vertex)
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · intro hz
      rcases (show z = v ∨ z = w by simpa using hz) with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  · ext e'
    change (∃ _ : Fin 1, e = e') ↔ e' ∈ ({e} : Set F.Edge)
    simp [eq_comm]

/-- Shorten a path between two prescribed internal physical indices by a
single actual edge, preserving the old endpoints and keeping every new
vertex among the original path's vertices. -/
theorem GraphPath.exists_contactShortcut {G : FiniteMultigraph} (P : GraphPath G)
    (a b : Fin (P.length+1)) (hab : a < b) (e : G.Edge)
    (hE : G.Incident e (P.vertex a) (P.vertex b)) :
    ∃ R : GraphPath G, R.start = P.start ∧ R.finish = P.finish ∧
      R.vertexSet ⊆ P.vertexSet ∧ R.edgeSet ⊆ P.edgeSet ∪ {e} ∧ e ∈ R.edgeSet := by
  obtain ⟨L,_,hLs,hLf,hLv,hLe⟩ := P.interval_exact 0 a (by simp)
  obtain ⟨J,_,hJs,hJf,hJv,hJe⟩ := P.interval_exact b (Fin.last P.length)
    (by have := b.isLt; simpa using (Nat.le_of_lt_succ b.isLt))
  obtain ⟨E,hEs,hEf,hEv,hEe⟩ :=
    contact_shortcut_onePath e _ _ (P.vertex_injective.ne (ne_of_lt hab)) hE
  have hLvSub : L.vertexSet ⊆ P.vertexSet := by
    rw [hLv]
    rintro v ⟨i,_,_,hi⟩
    exact ⟨i,hi⟩
  have hJvSub : J.vertexSet ⊆ P.vertexSet := by
    rw [hJv]
    rintro v ⟨i,_,_,hi⟩
    exact ⟨i,hi⟩
  have hLvs : P.vertex a ∈ L.vertexSet := hLf ▸ ⟨Fin.last _,rfl⟩
  have hJvs : P.vertex b ∈ J.vertexSet := hJs ▸ ⟨0,rfl⟩
  have hLb : P.vertex b ∉ L.vertexSet := by
    rw [hLv]
    rintro ⟨i,_,hi,he⟩
    have hv := P.vertex_injective he
    subst i
    exact not_le_of_gt hab hi
  have hJa : P.vertex a ∉ J.vertexSet := by
    rw [hJv]
    rintro ⟨i,hi,_,he⟩
    have hv := P.vertex_injective he
    subst i
    exact not_le_of_gt hab hi
  have hLJ : Disjoint L.vertexSet J.vertexSet := by
    apply disjoint_left.mpr
    intro x hx hy
    rw [hLv] at hx
    rw [hJv] at hy
    obtain ⟨i,_,hi,hix⟩ := hx
    obtain ⟨j,hj,_,hjx⟩ := hy
    have h := P.vertex_injective (hix.trans hjx.symm)
    subst j
    exact not_le_of_gt hab (hj.trans hi)
  have hLE : L.vertexSet ∩ E.vertexSet = {L.finish} := by
    rw [hLf,hEv]
    ext v
    simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨hv,(h|h)⟩
      · exact h
      · exact (hLb (h ▸ hv)).elim
    · rintro rfl
      exact ⟨hLvs,Or.inl rfl⟩
  obtain ⟨M,_,hMs,hMf,hMv,hMe⟩ := graphPath_concat_exists L E (hLf.trans hEs.symm) hLE
  have hMJ : M.vertexSet ∩ J.vertexSet = {M.finish} := by
    rw [hMv,hEv,hMf,hEf]
    ext v
    simp only [mem_union,mem_inter_iff,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨(hv|(h|h)),hj⟩
      · exact (disjoint_left.mp hLJ hv hj).elim
      · exact (hJa (h ▸ hj)).elim
      · exact h
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl),hJvs⟩
  obtain ⟨R,_,hRs,hRf,hRv,hRe⟩ :=
    graphPath_concat_exists M J (hMf.trans (hEf.trans hJs.symm)) hMJ
  refine ⟨R,hRs.trans (hMs.trans hLs),hRf.trans hJf,?_,?_,?_⟩
  · rw [hRv,hMv,hEv]
    rintro v ((hv|(ha|hb))|hv)
    · exact hLvSub hv
    · exact ⟨a,ha.symm⟩
    · exact ⟨b,hb.symm⟩
    · exact hJvSub hv
  · rw [hRe,hMe,hEe,hLe,hJe]
    rintro f ((⟨i,_,_,hi⟩|hf)|⟨i,_,_,hi⟩)
    · exact Or.inl ⟨i,hi⟩
    · exact Or.inr hf
    · exact Or.inl ⟨i,hi⟩
  · rw [hRe,hMe,hEe]
    exact Or.inl (Or.inr (mem_singleton _))

#print axioms GraphPath.exists_contactShortcut
end Q23.Repair
