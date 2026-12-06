import RepairCombingCutContactBounds

open Set
namespace Q23.Repair

/-- The open arc of a local edge not on either work boundary stays in the
work band as soon as it contains one work point or has an endpoint there. -/
theorem annular_work_edge_open_of_hit {G : FiniteMultigraph} {d : LocalDrawing G}
    (O I : EmbeddedJordanCycle d) (e : G.Edge) (hl : e ∈ d.localEdges)
    (ho : e ∉ O.cycle.edgeSet) (hi : e ∉ I.cycle.edgeSet)
    {x : Plane} (hx : x ∈ range (d.edgeArc e hl)) (hW : x ∈ openAnnulus O.disk I.disk) :
    d.edgeArc e hl '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne} ⊆
      openAnnulus O.disk I.disk := by
  have ho' := (O.edge_open_side e hl ho).resolve_right (fun h =>
    (d.edge_range_subset_of_open_subset_closed e hl O.disk.openDisk_isOpen.isClosed_compl
      (h.trans (fun _ hz hp => hz (combing_openDisk_subset_closedDisk _ hp))) hx) hW.1)
  have hi' := (I.edge_open_side e hl hi).resolve_left (fun h =>
    hW.2 (d.edge_range_subset_of_open_subset_closed e hl I.disk.closedDisk_isClosed
      (h.trans (combing_openDisk_subset_closedDisk _)) hx))
  exact fun z hz => ⟨ho' hz,hi' hz⟩

private theorem annular_work_trim_subset_open {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (hw : 4 ≤ a) :
    R.toWeakRailedAnnulus.trimOpen 1 hw ⊆ A.openRegion := by
  let i := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let j := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  let first : Fin a := ⟨0,by omega⟩
  let last : Fin a := ⟨a-1,by omega⟩
  have hfo : first.val < i.val := by dsimp [first,i,WeakRailedAnnulus.trimOuterIndex]; omega
  have hjl : j.val < last.val := by dsimp [last,j,WeakRailedAnnulus.trimInnerIndex]; omega
  have hout : (R.circle i).disk.openDisk ⊆ A.outer.openDisk := by
    apply JordanDisk.openDisk_subset_of_closedDisk_subset
    rw [← R.outer_boundary first rfl]
    exact (R.nested first i hfo).trans (combing_openDisk_subset_closedDisk _)
  have hin : A.inner.closedDisk ⊆ (R.circle j).disk.closedDisk := by
    rw [← R.inner_boundary last (by dsimp [last]; omega)]
    exact (R.nested j last hjl).trans (combing_openDisk_subset_closedDisk _)
  exact fun _ hz => ⟨hout hz.1,fun hh => hz.2 (hin hh)⟩

/-- A consecutive-contact path with an actual point of its drawing in the
open work band is fully a physical path there (except for the endpoints).
No claims about the rest of its source cycle or the hole drawing are used. -/
theorem annular_consecutive_contact_path_in_work {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : RailedAnnulus A a s) (hw : 4 ≤ a)
    (P : GraphPath G)
    (havoid : ∀ j : Fin (P.length+1), 0 < j.val → j.val < P.length →
      P.vertex j ∉ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet ∧
      P.vertex j ∉ (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).cycle.vertexSet)
    (hseed : (A.drawing.pathInterior P ∩ R.toWeakRailedAnnulus.trimOpen 1 hw).Nonempty) :
    P.edgeSet ⊆ A.drawing.localEdges ∧
      A.drawing.pathInterior P ⊆ R.toWeakRailedAnnulus.trimOpen 1 hw := by
  let O := R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
  let I := R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)
  let W := R.toWeakRailedAnnulus.trimOpen 1 hw
  let D := A.drawing
  have hWA := annular_work_trim_subset_open R hw
  have hClosed : IsClosed (closedAnnulus O.disk I.disk) :=
    O.disk.closedDisk_isClosed.sdiff I.disk.openDisk_isOpen
  have hopenClosed : W ⊆ closedAnnulus O.disk I.disk := fun _ h =>
    ⟨combing_openDisk_subset_closedDisk _ h.1,
      fun hx => h.2 (combing_openDisk_subset_closedDisk _ hx)⟩
  have endsMem (J : EmbeddedJordanCycle D) (e : G.Edge) (he : e ∈ J.cycle.edgeSet)
      {u v : G.Vertex} (h : G.Incident e u v) :
      u ∈ J.cycle.vertexSet ∧ v ∈ J.cycle.vertexSet := by
    obtain ⟨j,rfl⟩ := he
    rcases J.cycle.incidence j with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases h with ⟨c,d⟩ | ⟨c,d⟩
    · exact ⟨⟨_,a.symm.trans c⟩,⟨_,b.symm.trans d⟩⟩
    · exact ⟨⟨_,b.symm.trans d⟩,⟨_,a.symm.trans c⟩⟩
    · exact ⟨⟨_,a.symm.trans c⟩,⟨_,b.symm.trans d⟩⟩
    · exact ⟨⟨_,b.symm.trans d⟩,⟨_,a.symm.trans c⟩⟩
  have hV (v : G.Vertex) (ho : v ∉ O.cycle.vertexSet) (hi : v ∉ I.cycle.vertexSet)
      (h : D.vertexPoint v ∈ closedAnnulus O.disk I.disk) : D.vertexPoint v ∈ W := by
    have hOb : D.vertexPoint v ∉ O.disk.boundary := fun h => ho ((O.mem_boundary_iff_vertex v).mp h)
    have hIb : D.vertexPoint v ∉ I.disk.boundary := fun h => hi ((I.mem_boundary_iff_vertex v).mp h)
    rw [O.disk.boundary_eq_closed_sdiff_open] at hOb
    rw [I.disk.boundary_eq_closed_sdiff_open] at hIb
    exact ⟨by by_contra hn; exact hOb ⟨h.1,hn⟩,fun hn => hIb ⟨hn,h.2⟩⟩
  let Popen (e : Fin P.length) := ∃ hl : P.edge e ∈ D.localEdges,
    D.edgeArc (P.edge e) hl '' {t : UnitInterval | t ≠ intervalZero ∧ t ≠ intervalOne} ⊆ W
  have hStep (e : Fin P.length) :
      (D.vertexPoint (P.vertex e.castSucc) ∈ W ∨ D.vertexPoint (P.vertex e.succ) ∈ W) →
      Popen e := by
    intro h
    have hbound (v : G.Vertex) (hv : D.vertexPoint v ∈ W) :
        v ∉ O.cycle.vertexSet ∧ v ∉ I.cycle.vertexSet := by
      constructor
      · intro h
        have hb := (O.mem_boundary_iff_vertex _).mpr h
        rw [O.disk.boundary_eq_closed_sdiff_open] at hb
        exact hb.2 hv.1
      · intro h
        have hb := (I.mem_boundary_iff_vertex _).mpr h
        rw [I.disk.boundary_eq_closed_sdiff_open] at hb
        exact hv.2 hb.1
    let q := P.incidence e
    rcases h with hv | hv
    · have hl := A.interior_complete _ (hWA hv) _ (q.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
      exact ⟨hl,annular_work_edge_open_of_hit O I _ hl
        (fun h => (hbound _ hv).1 (endsMem O _ h q).1)
        (fun h => (hbound _ hv).2 (endsMem I _ h q).1)
        (D.incident_ends_in_edge_range hl q).1 hv⟩
    · have hl := A.interior_complete _ (hWA hv) _ (q.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
      exact ⟨hl,annular_work_edge_open_of_hit O I _ hl
        (fun h => (hbound _ hv).1 (endsMem O _ h q).2)
        (fun h => (hbound _ hv).2 (endsMem I _ h q).2)
        (D.incident_ends_in_edge_range hl q).2 hv⟩
  have hClosedEnds (e : Fin P.length) (h : Popen e) :
      D.vertexPoint (P.vertex e.castSucc) ∈ closedAnnulus O.disk I.disk ∧
      D.vertexPoint (P.vertex e.succ) ∈ closedAnnulus O.disk I.disk := by
    obtain ⟨hl,ho⟩ := h
    have hs := D.edge_range_subset_of_open_subset_closed _ hl hClosed (ho.trans hopenClosed)
    have hs' := D.incident_ends_in_edge_range hl (P.incidence e)
    exact ⟨hs hs'.1,hs hs'.2⟩
  obtain ⟨x,hx,hxW⟩ := hseed
  have hseedE : ∃ e : Fin P.length, Popen e := by
    rcases hx.1 with ⟨v,⟨j,rfl⟩,rfl⟩ | hx'
    · have hj : j.val < P.length := by
        by_contra! hn
        have hj' : j = Fin.last P.length := Fin.ext (by have := j.isLt; simp; omega)
        exact hx.2 (Or.inr (congrArg (D.vertexPoint ∘ P.vertex) hj'))
      exact ⟨⟨j.val,hj⟩,hStep ⟨j.val,hj⟩ (Or.inl hxW)⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx'
      have hh : ∃ (_ : e ∈ P.edgeSet), x ∈ A.drawing.edgeImage e := mem_iUnion.mp he
      obtain ⟨heP,h⟩ := hh
      obtain ⟨hl,⟨t,ht⟩⟩ := mem_iUnion.mp h
      obtain ⟨j,rfl⟩ := heP
      have hno (J : EmbeddedJordanCycle D) (hJW : x ∈ W → x ∉ J.disk.boundary) :
          P.edge j ∉ J.cycle.edgeSet := by
        intro hj
        apply hJW hxW
        rw [← J.image_eq_boundary]
        exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hj,mem_iUnion.mpr ⟨hl,t,ht⟩⟩⟩)
      exact ⟨j,hl,annular_work_edge_open_of_hit O I _ hl
        (hno O (fun hx hb => (O.disk.boundary_eq_closed_sdiff_open ▸ hb).2 hx.1))
        (hno I (fun hx hb => hx.2 (I.disk.boundary_eq_closed_sdiff_open ▸ hb).1))
        ⟨t,ht⟩ hxW⟩
  obtain ⟨j,hj⟩ := hseedE
  have hedge (i : Fin P.length) : Popen i := by
    have hsucc (k : ℕ) (hk : k+1 < P.length) :
        Popen ⟨k,by omega⟩ ↔ Popen ⟨k+1,hk⟩ := by
      let v : Fin (P.length+1) := ⟨k+1,by omega⟩
      have hvo := havoid v (by change 0 < k+1; omega) (by exact hk)
      constructor
      · intro hl
        exact hStep _ (Or.inl (hV _ hvo.1 hvo.2 (hClosedEnds _ hl).2))
      · intro hl
        exact hStep _ (Or.inr (hV _ hvo.1 hvo.2 (hClosedEnds _ hl).1))
    have right (n : ℕ) (hn : j.val+n < P.length) : Popen ⟨j.val+n,hn⟩ := by
      induction n with
      | zero => simpa using hj
      | succ n ih => exact (hsucc (j.val+n) hn).mp (ih (by omega))
    have left (n : ℕ) (hn : n ≤ j.val) : Popen ⟨j.val-n,by have := j.isLt; omega⟩ := by
      induction n with
      | zero => simpa using hj
      | succ n ih =>
        have hh : j.val-(n+1)+1 = j.val-n := by omega
        have hs := hsucc (j.val-(n+1)) (by have := j.isLt; omega)
        apply hs.mpr
        have heq : (⟨j.val-(n+1)+1,by have := j.isLt; omega⟩ : Fin P.length) =
            ⟨j.val-n,by have := j.isLt; omega⟩ := Fin.ext hh
        rw [heq]
        exact ih (by omega)
    by_cases hi : j.val ≤ i.val
    · have hr := right (i.val-j.val) (by have := i.isLt; omega)
      have heq : (⟨j.val+(i.val-j.val),by have := i.isLt; omega⟩ : Fin P.length) = i :=
        Fin.ext (by change j.val+(i.val-j.val)=i.val; omega)
      rwa [heq] at hr
    · have hl := left (j.val-i.val) (by omega)
      have heq : (⟨j.val-(j.val-i.val),by have := j.isLt; omega⟩ : Fin P.length) = i :=
        Fin.ext (by change j.val-(j.val-i.val)=i.val; omega)
      rwa [heq] at hl
  refine ⟨?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (hedge i).1
  · intro z hz
    have hv (v : G.Vertex) (hv : v ∈ P.vertexSet) (heq : D.vertexPoint v = z) :
        z ∈ W := by
      obtain ⟨i,rfl⟩ := hv
      have hn₀ : 0 < i.val := by
        by_contra! hn
        have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
        exact hz.2 (Or.inl (heq.symm.trans (congrArg (D.vertexPoint ∘ P.vertex) hi)))
      have hn₁ : i.val < P.length := by
        by_contra! hn
        have hi : i = Fin.last P.length := Fin.ext (by have := i.isLt; simp; omega)
        exact hz.2 (Or.inr (heq.symm.trans (congrArg (D.vertexPoint ∘ P.vertex) hi)))
      have ho := havoid i hn₀ hn₁
      exact heq ▸ hV _ ho.1 ho.2 (hClosedEnds ⟨i.val,hn₁⟩ (hedge ⟨i.val,hn₁⟩)).1
    rcases hz.1 with ⟨v,hv',he⟩ | hz'
    · exact hv v hv' he
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz'
      have hh : ∃ (_ : e ∈ P.edgeSet), z ∈ A.drawing.edgeImage e := mem_iUnion.mp he
      obtain ⟨heP,h⟩ := hh
      obtain ⟨hl,⟨t,ht⟩⟩ := mem_iUnion.mp h
      obtain ⟨i,rfl⟩ := heP
      by_cases h0 : t = intervalZero
      · subst t
        apply hv (G.src (P.edge i)) _ ((D.arc_start _ hl).symm.trans ht)
        rcases P.incidence i with h | h
        · exact ⟨i.castSucc,h.1.symm⟩
        · exact ⟨i.succ,h.1.symm⟩
      by_cases h1 : t = intervalOne
      · subst t
        apply hv (G.dst (P.edge i)) _ ((D.arc_end _ hl).symm.trans ht)
        rcases P.incidence i with h | h
        · exact ⟨i.succ,h.2.symm⟩
        · exact ⟨i.castSucc,h.2.symm⟩
      obtain ⟨hl',hh⟩ := hedge i
      exact hh ⟨t,⟨h0,h1⟩,ht⟩

#print axioms annular_consecutive_contact_path_in_work
end Q23.Repair
