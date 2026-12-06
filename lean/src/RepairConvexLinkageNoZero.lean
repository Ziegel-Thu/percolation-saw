import RepairConvexLinkageEdges
import RepairConvexLinkageAssembly

open Set
namespace Q23.Repair

private theorem contains_ends_of_contact_interval {n : ℕ}
    (P : ℕ → Prop) (h0 : ¬ P 0) (hn : ¬ P n) (k : Fin n) :
    ∃ a b : ℕ, a ≤ k.val ∧ k.val < b ∧ b ≤ n ∧ ¬ P a ∧ ¬ P b ∧
      ∀ j : ℕ, a < j → j < b → P j := by
  classical
  let A := (Finset.range (k.val + 1)).filter (fun i => ¬ P i)
  let B := (Finset.range (n + 1)).filter (fun i => k.val < i ∧ ¬ P i)
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  have hB : B.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), k.isLt, hn⟩⟩
  let a := A.max' hA
  let b := B.min' hB
  obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp (A.max'_mem hA)
  obtain ⟨hb,hbk,hb'⟩ := Finset.mem_filter.mp (B.min'_mem hB)
  simp only [Finset.mem_range] at ha hb
  refine ⟨a,b,by omega,hbk,by omega,ha',hb',?_⟩
  intro j haj hjb
  by_contra hj
  by_cases hjk : j ≤ k.val
  · have hm : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj⟩
    exact (not_le_of_gt haj) (A.le_max' j hm)
  · have hm : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hj⟩
    exact (not_le_of_gt hjb) (B.min'_le j hm)

/-- Any strictly inner occurrence along a drawn path with both endpoints
outside yields a genuine inner subpath whose only boundary points are its
two endpoint vertices. -/
theorem EmbeddedJordanCycle.inner_subchord_of_inner_edge {G : FiniteMultigraph}
    {d : LocalDrawing G} (J : EmbeddedJordanCycle d) (p : GraphPath G)
    (hlocal : p.edgeSet ⊆ d.localEdges)
    (hstart : d.vertexPoint p.start ∉ J.disk.closedDisk)
    (hfinish : d.vertexPoint p.finish ∉ J.disk.closedDisk)
    (k : Fin p.length) (hk : J.InnerEdge (p.edge k)) :
    ∃ q : GraphPath G, 0 < q.length ∧ q.start ≠ q.finish ∧
      q.edgeSet ⊆ d.localEdges ∧ q.start ∈ J.cycle.vertexSet ∧
      q.finish ∈ J.cycle.vertexSet ∧ d.pathInterior q ⊆ J.disk.openDisk ∧
      d.pathImage q ⊆ d.pathImage p ∧ p.edge k ∈ q.edgeSet := by
  let P := fun i : ℕ => ∃ hi : i < p.length + 1,
    d.vertexPoint (p.vertex ⟨i,hi⟩) ∈ J.disk.openDisk
  have hsub : J.disk.openDisk ⊆ J.disk.closedDisk := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have h0 : ¬ P 0 := fun ⟨_, hp⟩ => hstart (hsub hp)
  have hn : ¬ P p.length := fun ⟨_, hp⟩ => hfinish (hsub hp)
  obtain ⟨a,b,hak,hkb,hbn,ha,hb,hmid⟩ := contains_ends_of_contact_interval P h0 hn k
  let n := b-a
  have hnpos : 0 < n := by omega
  let vi : Fin (n+1) → Fin (p.length+1) := fun j => ⟨a+j.val,by have := j.isLt; omega⟩
  let ei : Fin n → Fin p.length := fun j => ⟨a+j.val, by have := j.isLt; omega⟩
  have heinner (j : Fin n) : J.InnerEdge (p.edge (ei j)) := by
    let l := ei j
    have hl₁ : a ≤ l.val := by change a ≤ a+j.val; omega
    have hl₂ : l.val < b := by change a+j.val < b; have := j.isLt; omega
    by_cases hel : l = k
    · simpa only [← hel] using hk
    have hh : a < l.val ∨ l.val+1 < b := by
      have hn' : l.val ≠ k.val := fun h => hel (Fin.ext h)
      omega
    have hloc := hlocal ⟨l,rfl⟩
    rcases hh with hl | hl
    · obtain ⟨_,hp⟩ := hmid l.val hl hl₂
      exact J.innerEdge_of_incident_inner hloc (p.incidence l) hp
    · obtain ⟨_,hp⟩ := hmid (l.val+1) (by omega) hl
      exact J.innerEdge_of_incident_inner hloc
        ((p.incidence l).elim Or.inr Or.inl) hp
  have vinc (j : Fin n) :
      G.Incident (p.edge (ei j)) (p.vertex (vi j.castSucc)) (p.vertex (vi j.succ)) := by
    have h0' : vi j.castSucc = (ei j).castSucc := Fin.ext rfl
    have h1' : vi j.succ = (ei j).succ := Fin.ext (by simp [vi,ei]; omega)
    rw [h0', h1']
    exact p.incidence (ei j)
  let q : GraphPath G :=
    ⟨n, fun j => p.vertex (vi j), fun j => p.edge (ei j),
      p.vertex_injective.comp (by
        intro i j h
        apply Fin.ext
        have h' := congrArg Fin.val h
        change a+i.val = a+j.val at h'
        omega), vinc⟩
  have hbegin : q.start = p.vertex ⟨a,by omega⟩ := by
    change p.vertex (vi 0) = _
    congr 1
  have hend : q.finish = p.vertex ⟨b,by omega⟩ := by
    change p.vertex (vi (Fin.last n)) = _
    congr 1
    exact Fin.ext (by simp [vi]; omega)
  have hs : d.vertexPoint q.start ∈ J.disk.closedDisk := by
    exact ((heinner ⟨0,hnpos⟩).ends_closed (q.incidence ⟨0,hnpos⟩)).1
  have hf : d.vertexPoint q.finish ∈ J.disk.closedDisk := by
    let l : Fin n := ⟨n-1,by omega⟩
    have hl : l.succ = Fin.last n := Fin.ext (by change (n-1)+1 = n; omega)
    have h := ((heinner l).ends_closed (q.incidence l)).2
    change d.vertexPoint (q.vertex (Fin.last n)) ∈ J.disk.closedDisk
    rw [← hl]
    exact h
  have vertex_inner (j : Fin (q.length+1))
      (hj : d.vertexPoint (q.vertex j) ∉ ({d.vertexPoint q.start, d.vertexPoint q.finish} : Set Plane)) :
      d.vertexPoint (q.vertex j) ∈ J.disk.openDisk := by
    have hjlt := j.isLt
    change j.val < n+1 at hjlt
    have h0' : 0 < j.val := by
      by_contra! hh
      have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega)
      exact hj (Or.inl (congrArg (d.vertexPoint ∘ q.vertex) hj0))
    have h1' : j.val < n := by
      by_contra! hh
      have hj1 : j = Fin.last q.length := Fin.ext (by change j.val = n; omega)
      exact hj (Or.inr (congrArg (d.vertexPoint ∘ q.vertex) hj1))
    obtain ⟨_,hh⟩ := hmid (a+j.val) (by omega) (by omega)
    exact hh
  refine ⟨q, hnpos, ?_, ?_, J.mem_boundary_iff_vertex _ |>.mp ?_,
    J.mem_boundary_iff_vertex _ |>.mp ?_, ?_, ?_, ?_⟩
  · intro h
    have hh := q.vertex_injective h
    have hv := congrArg Fin.val hh
    change 0 = n at hv
    omega
  · rintro _ ⟨j,rfl⟩
    exact hlocal ⟨ei j,rfl⟩
  · rw [J.disk.boundary_eq_closed_sdiff_open]
    exact ⟨hs, fun ho => ha ⟨_, hbegin ▸ ho⟩⟩
  · rw [J.disk.boundary_eq_closed_sdiff_open]
    exact ⟨hf, fun ho => hb ⟨_, hend ▸ ho⟩⟩
  · rintro x ⟨⟨v,⟨j,rfl⟩,rfl⟩ | hx,hxne⟩
    · exact vertex_inner j hxne
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx
      obtain ⟨⟨j,rfl⟩,he⟩ := mem_iUnion.mp he
      obtain ⟨hd,t,ht⟩ := mem_iUnion.mp he
      obtain ⟨hd',hi⟩ := heinner j
      subst x
      have h_of_src : d.vertexPoint (G.src (q.edge j)) ∉
          ({d.vertexPoint q.start,d.vertexPoint q.finish} : Set Plane) →
          d.vertexPoint (G.src (q.edge j)) ∈ J.disk.openDisk := by
        intro hh
        rcases q.incidence j with ⟨h,_⟩ | ⟨h,_⟩
        · exact (congrArg d.vertexPoint h) ▸ vertex_inner j.castSucc ((congrArg d.vertexPoint h) ▸ hh)
        · exact (congrArg d.vertexPoint h) ▸ vertex_inner j.succ ((congrArg d.vertexPoint h) ▸ hh)
      have h_of_dst : d.vertexPoint (G.dst (q.edge j)) ∉
          ({d.vertexPoint q.start,d.vertexPoint q.finish} : Set Plane) →
          d.vertexPoint (G.dst (q.edge j)) ∈ J.disk.openDisk := by
        intro hh
        rcases q.incidence j with ⟨_,h⟩ | ⟨_,h⟩
        · exact (congrArg d.vertexPoint h) ▸ vertex_inner j.succ ((congrArg d.vertexPoint h) ▸ hh)
        · exact (congrArg d.vertexPoint h) ▸ vertex_inner j.castSucc ((congrArg d.vertexPoint h) ▸ hh)
      by_cases h0' : t = intervalZero
      · subst t
        rw [d.arc_start] at hxne ⊢
        exact h_of_src hxne
      · by_cases h1' : t = intervalOne
        · subst t
          rw [d.arc_end] at hxne ⊢
          exact h_of_dst hxne
        · exact hi ⟨t,⟨h0',h1'⟩,rfl⟩

  · rintro x (⟨v,⟨j,rfl⟩,rfl⟩|hx)
    · exact Or.inl ⟨q.vertex j,⟨vi j,rfl⟩,rfl⟩
    · obtain ⟨_,⟨⟨j,rfl⟩,hx⟩⟩ := mem_iUnion.mp hx |>.imp fun _ h => mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨⟨ei j,rfl⟩,hx⟩⟩)
  · let j : Fin n := ⟨k.val - a,by omega⟩
    have hj : ei j = k := Fin.ext (by change a+(k.val-a)=k.val; omega)
    exact ⟨j, congrArg p.edge hj⟩

theorem EmbeddedJordanCycle.inner_chord_of_inner_edge {G : FiniteMultigraph}
    {d : LocalDrawing G} (J : EmbeddedJordanCycle d) (p : GraphPath G)
    (hlocal : p.edgeSet ⊆ d.localEdges)
    (hstart : d.vertexPoint p.start ∉ J.disk.closedDisk)
    (hfinish : d.vertexPoint p.finish ∉ J.disk.closedDisk)
    (k : Fin p.length) (hk : J.InnerEdge (p.edge k)) :
    ∃ q : GraphPath G, 0 < q.length ∧ q.start ≠ q.finish ∧
      q.edgeSet ⊆ d.localEdges ∧ q.start ∈ J.cycle.vertexSet ∧
      q.finish ∈ J.cycle.vertexSet ∧ d.pathInterior q ⊆ J.disk.openDisk := by
  obtain ⟨q,hp,hn,hl,hs,hf,hi,_,_⟩ := J.inner_subchord_of_inner_edge p hlocal hstart hfinish k hk
  exact ⟨q,hp,hn,hl,hs,hf,hi⟩

theorem EmbeddedJordanCycle.innerEdge_of_image_point {G : FiniteMultigraph}
    {d : LocalDrawing G} (J : EmbeddedJordanCycle d) (e : G.Edge) (he : e ∈ d.localEdges)
    (t : UnitInterval) (ht : d.edgeArc e he t ∈ J.disk.openDisk) : J.InnerEdge e := by
  have hi : G.Incident e (G.src e) (G.dst e) := Or.inl ⟨rfl,rfl⟩
  by_cases hz : t = intervalZero
  · subst t
    rw [d.arc_start] at ht
    exact J.innerEdge_of_incident_inner he hi ht
  by_cases ho : t = intervalOne
  · subst t
    rw [d.arc_end] at ht
    exact J.innerEdge_of_incident_inner he (hi.elim Or.inr Or.inl) ht
  have hnot : e ∉ J.cycle.edgeSet := by
    intro h
    have hc : d.edgeArc e he t ∈ J.disk.boundary := by
      rw [← J.image_eq_boundary]
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨he,t,rfl⟩⟩⟩)
    rw [J.disk.boundary_eq_closed_sdiff_open] at hc
    exact hc.2 ht
  rcases J.edge_open_side e he hnot with hin | hout
  · exact ⟨he,hin⟩
  · obtain ⟨y,_,hy⟩ := ht
    exact False.elim (hout ⟨t, ⟨hz,ho⟩, rfl⟩ ⟨y,hy⟩)

/-- An actual point of a drawn path inside a disk lies on a drawn
inner edge; the terminal point is excluded by its external location. -/
theorem EmbeddedJordanCycle.inner_edge_at_path_point {G : FiniteMultigraph}
    {d : LocalDrawing G} (J : EmbeddedJordanCycle d) (p : GraphPath G)
    (hlocal : ∀ e : G.Edge, e ∈ d.localEdges)
    (hfinish : d.vertexPoint p.finish ∉ J.disk.closedDisk) {x : Plane}
    (hx : x ∈ d.pathImage p) (hxi : x ∈ J.disk.openDisk) :
    ∃ k : Fin p.length, J.InnerEdge (p.edge k) ∧ x ∈ d.edgeImage (p.edge k) := by
  rcases hx with ⟨v,⟨j,rfl⟩,rfl⟩|hx
  · have hj : j.val < p.length := by
      by_contra! hh
      have he : j = Fin.last p.length := Fin.ext (by have := j.isLt; change j.val = p.length; omega)
      rw [he] at hxi
      obtain ⟨v,_,hv⟩ := hxi
      exact hfinish ⟨v,hv⟩
    let k : Fin p.length := ⟨j.val,hj⟩
    have hk := J.innerEdge_of_incident_inner (hlocal _) (p.incidence k) hxi
    refine ⟨k,hk,?_⟩
    rcases p.incidence k with ⟨hs,hf⟩|⟨hs,hf⟩
    · exact mem_iUnion.mpr ⟨hlocal _,intervalZero,(d.arc_start _ _).trans (congrArg d.vertexPoint hs)⟩
    · exact mem_iUnion.mpr ⟨hlocal _,intervalOne,(d.arc_end _ _).trans (congrArg d.vertexPoint hf)⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp hx
    obtain ⟨⟨k,rfl⟩,he⟩ := mem_iUnion.mp he
    obtain ⟨hl,t,rfl⟩ := mem_iUnion.mp he
    exact ⟨k, J.innerEdge_of_image_point _ hl t hxi, mem_iUnion.mpr ⟨hl,t,rfl⟩⟩

/-- Actual Adler convexity clause (i): all linkage paths avoid the strict
interior of the tight innermost disk, before taking outer-disk segments. -/
theorem convex_no_zero_chords {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (inner outer : Fin n) (hi : inner.val = 0)
    (hends : ∀ i,
      D.drawing.vertexPoint (L.path i).start ∉ (C.circle outer).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle outer).disk.closedDisk) :
    Disjoint (L.image D.drawing) (C.circle inner).disk.openDisk := by
  have hsub : (C.circle inner).disk.closedDisk ⊆ (C.circle outer).disk.closedDisk := by
    by_cases h : inner = outer
    · subst outer
      exact Subset.rfl
    · have hlt : inner.val < outer.val := by
        have hn : inner.val ≠ outer.val := fun heq => h (Fin.ext heq)
        omega
      exact (C.nesting inner outer hlt).trans (by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩)
  apply Set.disjoint_left.mpr
  intro x hx hxinn
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  let p := L.path i
  have hp₀ : D.drawing.vertexPoint p.start ∉ (C.circle inner).disk.closedDisk :=
    fun he => (hends i).1 (hsub he)
  have hp₁ : D.drawing.vertexPoint p.finish ∉ (C.circle inner).disk.closedDisk :=
    fun he => (hends i).2 (hsub he)
  have hk : ∃ k : Fin p.length, (C.circle inner).InnerEdge (p.edge k) := by
    rcases hx with ⟨v,⟨j,rfl⟩,rfl⟩ | hx
    · have hj : j.val < p.length := by
        by_contra! hn
        have heq : j = Fin.last p.length := Fin.ext (by have hjlt := j.isLt; change j.val < p.length+1 at hjlt; change j.val=p.length; omega)
        rw [heq] at hxinn
        obtain ⟨u,_,hu⟩ := hxinn
        exact hp₁ ⟨u,hu⟩
      let k : Fin p.length := ⟨j.val,hj⟩
      exact ⟨k,(C.circle inner).innerEdge_of_incident_inner (hlocal _) (p.incidence k) hxinn⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx
      obtain ⟨⟨k,rfl⟩,he⟩ := mem_iUnion.mp he
      obtain ⟨hl,t,rfl⟩ := mem_iUnion.mp he
      exact ⟨k,(C.circle inner).innerEdge_of_image_point _ hl t hxinn⟩
  obtain ⟨k,hk⟩ := hk
  obtain ⟨q,hq,hne,hl,hq₀,hq₁,hinside⟩ :=
    (C.circle inner).inner_chord_of_inner_edge p (fun e _ => hlocal e) hp₀ hp₁ k hk
  exact htight.1 inner hi q hl hq hne hq₀ hq₁ hinside

/-- Clause (i) in exactly the segment-by-segment form used by `ConvexLinkage`. -/
theorem convex_no_zero_chords_on_segments {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G) (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (inner outer : Fin n) (hi : inner.val = 0)
    (hends : ∀ i,
      D.drawing.vertexPoint (L.path i).start ∉ (C.circle outer).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle outer).disk.closedDisk) :
    ∀ W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk,
      W ∩ (C.circle inner).disk.openDisk = ∅ := by
  intro W hW
  obtain ⟨x,_,rfl⟩ := hW
  exact Set.disjoint_iff_inter_eq_empty.mp ((convex_no_zero_chords C L htight hlocal
    inner outer hi hends).mono_left
      ((connectedComponentIn_subset _ x).trans inter_subset_left))

/-- Exact parent after discharging Adler (i), retaining only the three
unproved geometric/rerouting stages as ordinary hypotheses. -/
theorem convex_linkage_of_preceding_contact_shape_successor {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G)
    (htight : TightCycles C) (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ (outer : Fin n), outer.val + 1 = n → ∀ i,
      D.drawing.vertexPoint (L.path i).start ∉ (C.circle outer).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle outer).disk.closedDisk)
    (hc : ConvexPrecedingContact C L) (hs : ConvexChordShape C L) (hu : ConvexSuccessor C L) :
    ConvexLinkage C L := by
  refine convexLinkage_of_stages C L ?_ hs hu
  intro inner outer hi ho W hW
  exact ⟨convex_no_zero_chords_on_segments C L htight hlocal inner outer hi (hends outer ho) W hW,
    hc outer ho W hW⟩

/-- Complete original convexity predicate at depth zero. There are no
positive chord levels or successor levels, not an omitted premise. -/
theorem convex_linkage_single_circle {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    (C : NestedJordanCycles D 1) (L : PathLinkage G) (htight : TightCycles C)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (hends : ∀ i,
      D.drawing.vertexPoint (L.path i).start ∉ (C.circle 0).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle 0).disk.closedDisk) :
    ConvexLinkage C L := by
  intro inner outer hi _ W hW
  have ho : outer = 0 := Subsingleton.elim _ _
  subst outer
  refine ⟨convex_no_zero_chords_on_segments C L htight hlocal inner 0 hi hends W hW, ?_, ?_⟩
  · intro i hip
    exact False.elim (by have h := i.isLt; omega)
  · intro i hip
    exact False.elim (by change i.val < 0 at hip; omega)

#print axioms EmbeddedJordanCycle.inner_subchord_of_inner_edge
#print axioms EmbeddedJordanCycle.inner_edge_at_path_point
#print axioms EmbeddedJordanCycle.inner_chord_of_inner_edge
#print axioms convex_no_zero_chords
#print axioms convex_no_zero_chords_on_segments
#print axioms convex_linkage_of_preceding_contact_shape_successor
#print axioms convex_linkage_single_circle
end Q23.Repair
