import RepairPositiveRiverWholeSpliceLinear
import RepairPathIndexInterval

open Set
namespace Q23.Repair

private theorem path_edge_inj_for_interval {G : FiniteMultigraph} (P : GraphPath G) :
    Function.Injective P.edge := by
  intro a b hab
  have ha := P.incidence a
  have hb := P.incidence b
  rw [← hab] at hb
  rcases ha with ⟨ha₁,ha₂⟩|⟨ha₁,ha₂⟩ <;>
    rcases hb with ⟨hb₁,hb₂⟩|⟨hb₁,hb₂⟩
  · exact Fin.castSucc_injective _ (P.vertex_injective (ha₁.symm.trans hb₁))
  · have h₁ := congrArg Fin.val (P.vertex_injective (ha₁.symm.trans hb₁))
    have h₂ := congrArg Fin.val (P.vertex_injective (ha₂.symm.trans hb₂))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have h₁ := congrArg Fin.val (P.vertex_injective (ha₁.symm.trans hb₁))
    have h₂ := congrArg Fin.val (P.vertex_injective (ha₂.symm.trans hb₂))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have h := congrArg Fin.val (P.vertex_injective (ha₁.symm.trans hb₁))
    simp only [Fin.val_succ] at h
    exact Fin.ext (by omega)

private def edgeAsPath {G : FiniteMultigraph} (B : GraphPath G) (i : Fin B.length) : GraphPath G where
  length := 1
  vertex := ![B.vertex i.castSucc,B.vertex i.succ]
  edge := fun _ => B.edge i
  vertex_injective := by
    intro a b hab
    have hne : B.vertex i.castSucc ≠ B.vertex i.succ := by
      intro h
      have hh := congrArg Fin.val (B.vertex_injective h)
      simp at hh
    fin_cases a <;> fin_cases b <;> simp_all
  incidence := fun j => by fin_cases j; exact B.incidence i

private theorem edgeAsPath_vertices {G : FiniteMultigraph} (B : GraphPath G) (i : Fin B.length) :
    (edgeAsPath B i).vertexSet = {B.vertex i.castSucc,B.vertex i.succ} := by
  ext z
  change (∃ j : Fin 2, ![B.vertex i.castSucc,B.vertex i.succ] j = z) ↔
    z ∈ ({B.vertex i.castSucc,B.vertex i.succ} : Set G.Vertex)
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private theorem edgeAsPath_edges {G : FiniteMultigraph} (B : GraphPath G) (i : Fin B.length) :
    (edgeAsPath B i).edgeSet = {B.edge i} := by
  ext z
  change (∃ _ : Fin 1, B.edge i = z) ↔ z = B.edge i
  simp [eq_comm]

private structure OrientedLinearReplacement {G : FiniteMultigraph} (B old new : GraphPath G) where
  lo : Fin (B.length+1)
  hi : Fin (B.length+1)
  lt : lo < hi
  path : GraphPath G
  start_eq : path.start = B.vertex lo
  finish_eq : path.finish = B.vertex hi
  old_ends : ({B.vertex lo,B.vertex hi} : Set G.Vertex) = {old.start,old.finish}
  new_ends : ({path.start,path.finish} : Set G.Vertex) = {new.start,new.finish}
  vertices : path.vertexSet = new.vertexSet
  edges : path.edgeSet = new.edgeSet
  oldVertex : old.vertexSet = {v | ∃ j : Fin (B.length+1), v = B.vertex j ∧ lo.val ≤ j.val ∧ j.val ≤ hi.val}
  oldEdge : old.edgeSet = {e | ∃ j : Fin B.length, e = B.edge j ∧ lo.val ≤ j.val ∧ j.val < hi.val}

private theorem exists_orientedLinearReplacement {G : FiniteMultigraph} (B old new : GraphPath G)
    (hpos : 0 < old.length) (hV : old.vertexSet ⊆ B.vertexSet) (hE : old.edgeSet ⊆ B.edgeSet)
    (hs : new.start = old.start) (hf : new.finish = old.finish) :
    Nonempty (OrientedLinearReplacement B old new) := by
  obtain ⟨a,b,ha,hb,hv,he⟩ := graphPath_subpath_index_interval old B hV hE
  have hne : a ≠ b := by
    intro hab
    have h := congrArg Fin.val (old.vertex_injective (ha.symm.trans (hab ▸ hb)))
    change 0 = old.length at h
    omega
  rcases lt_or_gt_of_ne hne with hab|hab
  · have habN : a.val ≤ b.val := hab.le
    refine ⟨⟨a,b,hab,new,hs.trans ha.symm,hf.trans hb.symm,?_,rfl,rfl,rfl,?_,?_⟩⟩
    · rw [ha,hb]
    · simpa only [min_eq_left habN,max_eq_right habN] using hv
    · simpa only [min_eq_left habN,max_eq_right habN] using he
  · have habN : b.val ≤ a.val := hab.le
    obtain ⟨p,_,hps,hpf,hpv,hpe⟩ := graphPath_reverse_exists new
    refine ⟨⟨b,a,hab,p,hps.trans (hf.trans hb.symm),hpf.trans (hs.trans ha.symm),
      ?_,?_,hpv,hpe,?_,?_⟩⟩
    · rw [ha,hb,pair_comm]
    · rw [hps,hpf,pair_comm]
    · simpa only [min_eq_right habN,max_eq_left habN] using hv
    · simpa only [min_eq_right habN,max_eq_left habN] using he

/-- Replace the positive subpaths of one linear old path simultaneously. -/
theorem graphPath_simultaneous_replacement {G : FiniteMultigraph} {I : Type} (B : GraphPath G)
    (old new : I → GraphPath G)
    (oldPos : ∀ i, 0 < (old i).length)
    (oldV : ∀ i, (old i).vertexSet ⊆ B.vertexSet)
    (oldE : ∀ i, (old i).edgeSet ⊆ B.edgeSet)
    (oldD : ∀ i j, i ≠ j → Disjoint (old i).edgeSet (old j).edgeSet)
    (newS : ∀ i, (new i).start = (old i).start)
    (newF : ∀ i, (new i).finish = (old i).finish)
    (newD : ∀ i j, i ≠ j → Disjoint
      ((new i).vertexSet \ {(new i).start,(new i).finish}) (new j).vertexSet)
    (newR : ∀ i, Disjoint ((new i).vertexSet \ {(new i).start,(new i).finish})
      (B.vertexSet \ ⋃ j, (old j).vertexSet \ {(old j).start,(old j).finish})) :
    ∃ P : GraphPath G, P.start = B.start ∧ P.finish = B.finish ∧
      P.vertexSet = (B.vertexSet \ ⋃ i, (old i).vertexSet \ {(old i).start,(old i).finish}) ∪
        ⋃ i, (new i).vertexSet ∧
      P.edgeSet = (B.edgeSet \ ⋃ i, (old i).edgeSet) ∪ ⋃ i, (new i).edgeSet := by
  classical
  let F := fun i => Classical.choice (exists_orientedLinearReplacement B (old i) (new i)
    (oldPos i) (oldV i) (oldE i) (newS i) (newF i))
  let T := {t : Fin B.length // ∀ i, B.edge t ∉ (old i).edgeSet}
  let Z := B.vertexSet \ ⋃ i, (old i).vertexSet \ {(old i).start,(old i).finish}
  let lo : I ⊕ T → Fin (B.length+1) := Sum.elim (fun i => (F i).lo) (fun t => t.val.castSucc)
  let hi : I ⊕ T → Fin (B.length+1) := Sum.elim (fun i => (F i).hi) (fun t => t.val.succ)
  let path : I ⊕ T → GraphPath G := Sum.elim (fun i => (F i).path) (fun t => edgeAsPath B t.val)
  have hInc (i : I ⊕ T) : (lo i).val < (hi i).val := by
    cases i with
    | inl i => exact (F i).lt
    | inr i => change i.val.val < i.val.val+1; omega
  have not_owns_outside (i : I) (t : Fin B.length) :
      B.edge t ∈ (old i).edgeSet ↔ (F i).lo.val ≤ t.val ∧ t.val < (F i).hi.val := by
    rw [(F i).oldEdge]
    constructor
    · rintro ⟨j,h,h₁,h₂⟩
      obtain rfl := path_edge_inj_for_interval B h
      exact ⟨h₁,h₂⟩
    · exact fun h => ⟨t,rfl,h.1,h.2⟩
  have strict_mem (i : I) (t : Fin (B.length+1)) :
      B.vertex t ∈ (old i).vertexSet \ {(old i).start,(old i).finish} ↔
        (F i).lo.val < t.val ∧ t.val < (F i).hi.val := by
    rw [(F i).oldVertex,← (F i).old_ends]
    constructor
    · rintro ⟨⟨u,hu,hu₁,hu₂⟩,hn⟩
      obtain rfl := B.vertex_injective hu
      refine ⟨lt_of_le_of_ne hu₁ ?_,lt_of_le_of_ne hu₂ ?_⟩
      · exact fun h => hn (Or.inl (congrArg B.vertex (Fin.ext h.symm)))
      · exact fun h => hn (Or.inr (congrArg B.vertex (Fin.ext h)))
    · rintro ⟨h₁,h₂⟩
      refine ⟨⟨t,rfl,h₁.le,h₂.le⟩,?_⟩
      rintro (h|h)
      · exact h₁.ne (congrArg Fin.val (B.vertex_injective h.symm))
      · exact h₂.ne (congrArg Fin.val (B.vertex_injective h))
  have keep (t : Fin (B.length+1)) :
      B.vertex t ∈ Z ↔ ∀ i, ¬ ((F i).lo.val < t.val ∧ t.val < (F i).hi.val) := by
    change (B.vertex t ∈ B.vertexSet ∧ _) ↔ _
    simp only [show B.vertex t ∈ B.vertexSet from ⟨t,rfl⟩,true_and,mem_iUnion,not_exists,strict_mem]
  have atomCover (t : ℕ) (ht : t < B.length) :
      ∃ i, (lo i).val ≤ t ∧ t < (hi i).val := by
    let e : Fin B.length := ⟨t,ht⟩
    by_cases h : ∃ i, B.edge e ∈ (old i).edgeSet
    · obtain ⟨i,hi'⟩ := h
      exact ⟨Sum.inl i,(not_owns_outside i e).mp hi'⟩
    · exact ⟨Sum.inr ⟨e,not_exists.mp h⟩,le_rfl,Nat.lt_succ_self _⟩
  have sep (i j : I ⊕ T) (hn : i ≠ j) : (hi i).val ≤ (lo j).val ∨ (hi j).val ≤ (lo i).val := by
    by_contra! h
    let t := max (lo i).val (lo j).val
    have hti : (lo i).val ≤ t := le_max_left _ _
    have htj : (lo j).val ≤ t := le_max_right _ _
    have htt : t < (hi i).val := max_lt (hInc i) h.1
    have htt' : t < (hi j).val := max_lt h.2 (hInc j)
    let e : Fin B.length := ⟨t,by have := (hi i).isLt; omega⟩
    cases i with
    | inl i =>
      have hI := (not_owns_outside i e).2 ⟨hti,htt⟩
      cases j with
      | inl j =>
        exact disjoint_left.mp (oldD i j (fun h => hn (congrArg Sum.inl h))) hI
          ((not_owns_outside j e).2 ⟨htj,htt'⟩)
      | inr j =>
        have he : e = j.val := Fin.ext (by
          change j.val.val ≤ t at htj
          change t < j.val.val+1 at htt'
          change t = j.val.val
          omega)
        exact j.property i (he ▸ hI)
    | inr i =>
      have hei : e = i.val := Fin.ext (by
        change i.val.val ≤ t at hti
        change t < i.val.val+1 at htt
        change t = i.val.val
        omega)
      cases j with
      | inl j =>
        exact i.property j (hei ▸ (not_owns_outside j e).2 ⟨htj,htt'⟩)
      | inr j =>
        have hej : e = j.val := Fin.ext (by
          change j.val.val ≤ t at htj
          change t < j.val.val+1 at htt'
          change t = j.val.val
          omega)
        exact hn (congrArg Sum.inr (Subtype.ext (hei.symm.trans hej)))
  have st (i : I ⊕ T) : (path i).start = B.vertex (lo i) := by
    cases i with
    | inl i => exact (F i).start_eq
    | inr i => rfl
  have fi (i : I ⊕ T) : (path i).finish = B.vertex (hi i) := by
    cases i with
    | inl i => exact (F i).finish_eq
    | inr i => rfl
  have end_keep_lo (i : I ⊕ T) : B.vertex (lo i) ∈ Z := by
    apply (keep _).2
    intro j h
    by_cases hEq : i = Sum.inl j
    · subst i
      exact lt_irrefl _ h.1
    · rcases sep i (Sum.inl j) hEq with h'|h'
      · have hp := hInc i
        exact (not_lt_of_ge (hp.le.trans h')) h.1
      · exact (not_lt_of_ge h') h.2
  have end_keep_hi (i : I ⊕ T) : B.vertex (hi i) ∈ Z := by
    apply (keep _).2
    intro j h
    by_cases hEq : i = Sum.inl j
    · subst i
      exact lt_irrefl _ h.2
    · rcases sep i (Sum.inl j) hEq with h'|h'
      · exact (not_lt_of_ge h') h.1
      · have hp := hInc i
        exact (not_lt_of_ge (h'.trans hp.le)) h.2
  have last_keep : B.finish ∈ Z := by
    apply (keep (Fin.last _)).2
    intro j h
    have := (F j).hi.isLt
    simp at h
    omega
  have mr {i : I} (x : G.Vertex) (hx : x ∈ (path (Sum.inl i)).vertexSet) (hz : x ∈ Z) :
      x ∈ ({(path (Sum.inl i)).start,(path (Sum.inl i)).finish} : Set G.Vertex) := by
    change x ∈ (F i).path.vertexSet at hx
    change x ∈ ({(F i).path.start,(F i).path.finish} : Set G.Vertex)
    rw [(F i).new_ends]
    by_contra hh
    exact disjoint_left.mp (newR i) ⟨(F i).vertices ▸ hx,hh⟩ hz
  have singleEnd (i : T) : (path (Sum.inr i)).vertexSet =
      {(path (Sum.inr i)).start,(path (Sum.inr i)).finish} := edgeAsPath_vertices B i.val
  have singleKeep (i : T) : (path (Sum.inr i)).vertexSet ⊆ Z := by
    rw [singleEnd,st,fi]
    rintro x (h|h)
    · exact h.symm ▸ end_keep_lo (Sum.inr i)
    · exact h.symm ▸ end_keep_hi (Sum.inr i)
  let L : LinearReplacementPieces B (I ⊕ T) := {
    lo := lo, hi := hi, path := path, increasing := hInc, separated := sep,
    covers := atomCover, start_eq := st, finish_eq := fi
    contacts := by
      intro i j hn x hx
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          have hne : i ≠ j := fun h => hn (congrArg Sum.inl h)
          change x ∈ (F i).path.vertexSet ∩ (F j).path.vertexSet at hx
          change x ∈ ({(F i).path.start,(F i).path.finish} : Set G.Vertex) ∩
            {(F j).path.start,(F j).path.finish}
          rw [(F i).new_ends,(F j).new_ends]
          have hi := (F i).vertices ▸ hx.1
          have hj := (F j).vertices ▸ hx.2
          exact ⟨by_contra fun h => disjoint_left.mp (newD i j hne) ⟨hi,h⟩ hj,
            by_contra fun h => disjoint_left.mp (newD j i hne.symm) ⟨hj,h⟩ hi⟩
        | inr j => exact ⟨mr x hx.1 (singleKeep j hx.2),singleEnd j ▸ hx.2⟩
      | inr i =>
        cases j with
        | inr j => exact ⟨singleEnd i ▸ hx.1,singleEnd j ▸ hx.2⟩
        | inl j => exact ⟨singleEnd i ▸ hx.1,mr x hx.2 (singleKeep i hx.1)⟩
    last_contact := by
      intro i h
      have he : B.finish ∈ ({(path i).start,(path i).finish} : Set G.Vertex) := by
        cases i with
        | inl i => exact mr _ h last_keep
        | inr i => exact singleEnd i ▸ h
      rcases he with hs|hf
      · have hv := congrArg Fin.val (B.vertex_injective (hs.trans (st i)))
        change B.length = (lo i).val at hv
        have hi' := (hi i).isLt
        have := hInc i
        omega
      · exact hf }
  obtain ⟨P,hs,hf,hV,hE⟩ := L.assemble
  change P.vertexSet = {B.finish} ∪ {x | ∃ i, x ∈ (path i).vertexSet} at hV
  change P.edgeSet = {e | ∃ i, e ∈ (path i).edgeSet} at hE
  refine ⟨P,hs,hf,?_,?_⟩
  · rw [hV]
    ext x
    constructor
    · rintro (hx|⟨i,hx⟩)
      · exact Or.inl ((mem_singleton_iff.mp hx).symm ▸ last_keep)
      · cases i with
        | inl i => exact Or.inr (mem_iUnion.mpr ⟨i,(F i).vertices ▸ hx⟩)
        | inr i => exact Or.inl (singleKeep i hx)
    · rintro (hz|hw)
      · obtain ⟨j,hj⟩ := hz.1
        subst x
        by_cases hj' : j = Fin.last B.length
        · subst j
          exact Or.inl rfl
        · have hjL : j.val < B.length := by
            have hneq : j.val ≠ B.length := fun h => hj' (Fin.ext h)
            have := j.isLt
            omega
          obtain ⟨i,hi₁,hi₂⟩ := atomCover j.val hjL
          have hlo : (lo i).val = j.val := by
            by_contra hn
            cases i with
            | inl i =>
              change (F i).lo.val ≤ j.val at hi₁
              change (F i).lo.val ≠ j.val at hn
              exact (keep j).mp hz i ⟨by omega,hi₂⟩
            | inr i =>
              change i.val.val ≤ j.val at hi₁
              change j.val < i.val.val+1 at hi₂
              change i.val.val ≠ j.val at hn
              omega
          exact Or.inr ⟨i,0,(st i).trans (congrArg B.vertex (Fin.ext hlo))⟩
      · obtain ⟨i,hx⟩ := mem_iUnion.mp hw
        exact Or.inr ⟨Sum.inl i,(F i).vertices.symm ▸ hx⟩
  · rw [hE]
    ext e
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | inl i => exact Or.inr (mem_iUnion.mpr ⟨i,(F i).edges ▸ hi⟩)
      | inr i =>
        have he : e = B.edge i.val := mem_singleton_iff.mp (edgeAsPath_edges B i.val ▸ hi)
        exact Or.inl ⟨⟨i.val,he.symm⟩,fun h => (mem_iUnion.mp h).elim fun j hj => i.property j (he ▸ hj)⟩
    · rintro (he|he)
      · obtain ⟨t,rfl⟩ := he.1
        let i : T := ⟨t,fun j hj => he.2 (mem_iUnion.mpr ⟨j,hj⟩)⟩
        exact ⟨Sum.inr i,(edgeAsPath_edges B t).symm ▸ mem_singleton _⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp he
        exact ⟨Sum.inl i,(F i).edges.symm ▸ hi⟩

#print axioms graphPath_simultaneous_replacement
end Q23.Repair
