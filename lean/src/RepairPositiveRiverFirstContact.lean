import RepairRailCircleSides
import RepairCombingData

open Set

namespace Q23.Repair

/-- A path between opposite sides has a first contact at a graph vertex.
The proof uses the local-edge status, not a claim that a prefix lies
inside the narrower routing layers. -/
theorem positiveRiver_first_contact_index {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) (P : GraphPath G)
    (hl : P.edgeSet ⊆ d.localEdges)
    (hstart : d.vertexPoint P.start ∉ J.disk.closedDisk)
    (hfinish : d.vertexPoint P.finish ∈ J.disk.openDisk) :
    ∃ j : Fin (P.length + 1), P.vertex j ∈ J.cycle.vertexSet ∧
      ∀ i : Fin (P.length + 1), i.val < j.val → P.vertex i ∉ J.cycle.vertexSet := by
  classical
  let S := Finset.univ.filter (fun j : Fin (P.length + 1) => P.vertex j ∈ J.cycle.vertexSet)
  have hS : S.Nonempty := by
    by_contra h
    have hP (i : Fin (P.length + 1)) : P.vertex i ∉ J.cycle.vertexSet := by
      intro hi
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hs := J.circle_inside_iff_path_interval P 0 (Fin.last P.length)
      (fun i _ _ => hP i) (fun i _ _ => hl ⟨i,rfl⟩) (Fin.last P.length)
      (Nat.zero_le _) le_rfl
    exact hstart (combing_openDisk_subset_closedDisk _ (hs.mpr hfinish))
  let j := S.min' hS
  have hj := S.min'_mem hS
  refine ⟨j,(Finset.mem_filter.mp hj).2,?_⟩
  intro i hij hi
  exact Nat.not_le_of_lt hij (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))

/-- Every outer circle enclosing the first-hit target circle has a contact
strictly before that hit, provided the river started outside it. -/
theorem positiveRiver_enclosing_circle_before_contact {G : FiniteMultigraph}
    {d : LocalDrawing G} (J K : EmbeddedJordanCycle d) (P : GraphPath G)
    (hl : P.edgeSet ⊆ d.localEdges) (hsub : J.disk.closedDisk ⊆ K.disk.openDisk)
    (hstart : d.vertexPoint P.start ∉ K.disk.closedDisk)
    (j : Fin (P.length + 1)) (hj : P.vertex j ∈ J.cycle.vertexSet) :
    ∃ k : Fin (P.length + 1), k.val < j.val ∧ P.vertex k ∈ K.cycle.vertexSet := by
  classical
  have hjinside : d.vertexPoint (P.vertex j) ∈ K.disk.openDisk := hsub (by
    have h := (J.mem_boundary_iff_vertex _).mpr hj
    rw [J.disk.boundary_eq_closed_sdiff_open] at h
    exact h.1)
  by_contra! hn
  have hP (k : Fin (P.length + 1)) (_ : (0 : Fin (P.length+1)).val ≤ k.val)
      (hkj : k.val ≤ j.val) : P.vertex k ∉ K.cycle.vertexSet := by
    by_cases hlt : k.val < j.val
    · exact hn k hlt
    · have he : k = j := Fin.ext (by omega)
      subst k
      intro hk
      have hm := (K.mem_boundary_iff_vertex _).mpr hk
      rw [K.disk.boundary_eq_closed_sdiff_open] at hm
      exact hm.2 hjinside
  have hs := K.circle_inside_iff_path_interval P 0 j
    hP (fun i _ _ => hl ⟨i,rfl⟩) j (Nat.zero_le _) le_rfl
  exact hstart (combing_openDisk_subset_closedDisk _ (hs.mpr hjinside))

/-- A concrete prefix, retaining the actual edge identities of the input path. -/
def positiveRiver_prefix {G : FiniteMultigraph} (P : GraphPath G)
    (j : Fin (P.length + 1)) : GraphPath G :=
  { length := j.val
    vertex := fun i => P.vertex ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩
    edge := fun i => P.edge ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩
    vertex_injective := by
      intro i k h
      exact Fin.ext (congrArg (fun t : Fin (P.length + 1) => t.val) (P.vertex_injective h))
    incidence := by
      intro i
      exact P.incidence ⟨i.val,by have := i.isLt; have := j.isLt; omega⟩ }

theorem positiveRiver_prefix_support {G : FiniteMultigraph} (P : GraphPath G)
    (j : Fin (P.length + 1)) :
    (positiveRiver_prefix P j).start = P.start ∧
      (positiveRiver_prefix P j).finish = P.vertex j ∧
      (positiveRiver_prefix P j).vertexSet =
        {v | ∃ i : Fin (P.length + 1), i.val ≤ j.val ∧ P.vertex i = v} ∧
      (positiveRiver_prefix P j).edgeSet =
        {e | ∃ i : Fin P.length, i.val < j.val ∧ P.edge i = e} := by
  refine ⟨rfl,rfl,?_,?_⟩
  · ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i.val, by have hi := i.isLt; change i.val < j.val + 1 at hi; have := j.isLt; omega⟩,
        (by change i.val ≤ j.val; have := i.isLt; change i.val < j.val + 1 at this; omega), rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i.val, by change i.val < j.val + 1; omega⟩, rfl⟩
  · ext e
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i.val, by have hi := i.isLt; change i.val < j.val at hi; have := j.isLt; omega⟩, i.isLt, rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i.val, hi⟩, rfl⟩

/-- Applied to the actual cut used by Step 4, the prefix to any strictly
intermediate target circle retains precisely its own root from the cut's
retained vertex set, and meets every intervening routing circle. -/
theorem positiveRiver_cut_prefix {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2 * b + 2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (i : Fin cut.count) (target : Fin a)
    (houter : (R.toWeakRailedAnnulus.trimOuterIndex 1 cut.work_fit).val < target.val)
    (hinner : target.val < (R.toWeakRailedAnnulus.trimInnerIndex 1 cut.work_fit).val) :
    ∃ j : Fin ((cut.river i).length + 1),
      let P := positiveRiver_prefix (cut.river i) j
      (cut.river i).vertex j ∈ (R.circle target).cycle.vertexSet ∧
      (∀ k : Fin ((cut.river i).length + 1), k.val < j.val →
        (cut.river i).vertex k ∉ (R.circle target).cycle.vertexSet) ∧
      P.vertexSet ∩ riverRetainedVertices S cut.river = {(cut.river i).start} ∧
      (∀ c : Fin a, (R.toWeakRailedAnnulus.trimOuterIndex 1 cut.work_fit).val < c.val →
        c.val ≤ target.val → (P.vertexSet ∩ (R.circle c).cycle.vertexSet).Nonempty) := by
  classical
  let o := R.toWeakRailedAnnulus.trimOuterIndex 1 cut.work_fit
  let z := R.toWeakRailedAnnulus.trimInnerIndex 1 cut.work_fit
  let P := cut.river i
  have ho := ((R.circle o).mem_boundary_iff_vertex P.start).mpr (cut.river_start_on_outer i)
  have hz := ((R.circle z).mem_boundary_iff_vertex P.finish).mpr (cut.river_finish_on_inner i)
  rw [(R.circle o).disk.boundary_eq_closed_sdiff_open] at ho
  rw [(R.circle z).disk.boundary_eq_closed_sdiff_open] at hz
  have hstart (c : Fin a) (hoc : o.val < c.val) :
      A.drawing.vertexPoint P.start ∉ (R.circle c).disk.closedDisk :=
    fun h => ho.2 (R.nested o c hoc h)
  have hf : A.drawing.vertexPoint P.finish ∈ (R.circle target).disk.openDisk :=
    R.nested target z hinner hz.1
  obtain ⟨j, hj, hjfirst⟩ := positiveRiver_first_contact_index (R.circle target) P
    (cut.river_edges_local i) (hstart target houter) hf
  have hjlt : j.val < P.length := by
    by_contra! hn
    have he : j = Fin.last P.length := Fin.ext (by have := j.isLt; simp; omega)
    have hh : A.drawing.vertexPoint P.finish ∈ (R.circle target).disk.boundary :=
      ((R.circle target).mem_boundary_iff_vertex P.finish).mpr (by unfold GraphPath.finish; rwa [← he])
    rw [(R.circle target).disk.boundary_eq_closed_sdiff_open] at hh
    exact hh.2 hf
  have hvs := (positiveRiver_prefix_support P j).2.2.1
  refine ⟨j, hj, hjfirst, ?_, ?_⟩
  · change (positiveRiver_prefix P j).vertexSet ∩ riverRetainedVertices S cut.river = {P.start}
    rw [hvs]
    ext v
    constructor
    · rintro ⟨⟨k,hkj,rfl⟩, _, hret⟩
      by_cases hz : k = 0
      · subst k; rfl
      · exfalso
        apply hret
        refine Set.mem_iUnion.mpr ⟨i,⟨⟨k,rfl⟩,?_⟩⟩
        rintro (h | h)
        · exact hz (P.vertex_injective h)
        · have hn := congrArg Fin.val (P.vertex_injective h)
          change k.val = P.length at hn
          omega
    · intro hv
      have he : v = P.start := hv
      subst v
      refine ⟨⟨0,Nat.zero_le _,rfl⟩, cut.river_vertices_in_cycle i ⟨0,rfl⟩,?_⟩
      intro h
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h
      by_cases he : l = i
      · subst l
        exact hl.2 (Or.inl rfl)
      · exact Set.disjoint_left.mp (cut.rivers_meet_only_at_ends l i he) hl ⟨0,rfl⟩
  · intro c hoc hct
    change ((positiveRiver_prefix P j).vertexSet ∩ (R.circle c).cycle.vertexSet).Nonempty
    rw [hvs]
    rcases lt_or_eq_of_le hct with hlt | he
    · obtain ⟨k,hkj,hkc⟩ := positiveRiver_enclosing_circle_before_contact
        (R.circle target) (R.circle c) P (cut.river_edges_local i)
        (R.nested c target hlt) (hstart c hoc) j hj
      exact ⟨_,⟨k,hkj.le,rfl⟩,hkc⟩
    · have heq : c = target := Fin.ext he
      subst c
      exact ⟨_,⟨j,le_rfl,rfl⟩,hj⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_first_contact_index
#print axioms Q23.Repair.positiveRiver_enclosing_circle_before_contact
#print axioms Q23.Repair.positiveRiver_prefix_support
#print axioms Q23.Repair.positiveRiver_cut_prefix
