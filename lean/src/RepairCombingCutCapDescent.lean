import RepairCombingCutCapTouch
import RepairConvexPerChordContact
import RepairGraphCrosscutSide
import RepairDrawingPathInclusion
import RepairDryWellCircleRows

open Set
namespace Q23.Repair

/-- A Jordan row which separates two points of a cap's closed disk must
penetrate its *open* disk. In particular, a preceding work row meeting
a mountain in the interior cannot only touch the mountain's boundary.
The two witnesses may be non-vertex points. -/
theorem JordanDisk.boundary_penetrates_of_closedDisk_straddles
    (C B : JordanDisk) {u v : Plane}
    (huB : u ∈ B.closedDisk) (huC : u ∈ C.openDisk)
    (hvB : v ∈ B.closedDisk) (hvC : v ∉ C.closedDisk) :
    (C.boundary ∩ B.openDisk).Nonempty := by
  have hi : (B.openDisk ∩ C.openDisk).Nonempty := by
    rw [← B.closure_openDisk,mem_closure_iff_nhds] at huB
    obtain ⟨x,hx,hy⟩ := huB C.openDisk (C.openDisk_isOpen.mem_nhds huC)
    exact ⟨x,hy,hx⟩
  have ho : (B.openDisk ∩ C.closedDiskᶜ).Nonempty := by
    rw [← B.closure_openDisk,mem_closure_iff_nhds] at hvB
    obtain ⟨x,hx,hy⟩ := hvB C.closedDiskᶜ (C.closedDisk_isClosed.isOpen_compl.mem_nhds hvC)
    exact ⟨x,hy,hx⟩
  by_contra hn
  have havoid : Disjoint B.openDisk C.boundary :=
    disjoint_left.mpr fun x hx hy => hn ⟨x,hy,hx⟩
  have hout := C.connected_avoids_boundary_outside B.openDisk
    B.openDisk_isConnected.isPreconnected havoid ho
  obtain ⟨x,hx,hy⟩ := hi
  exact hout hx (combing_openDisk_subset_closedDisk _ hy)

/-- If a hole marker lies in the row's disk but outside the ordinary cap,
the row also has a boundary point strictly outside that cap. Together
with penetration this supplies the genuine enter/leave configuration used
to extract a row arc inside the cap. -/
theorem JordanDisk.boundary_straddles_cap_of_excluded_inner_marker
    (C B : JordanDisk) {u v z : Plane}
    (huB : u ∈ B.closedDisk) (huC : u ∈ C.openDisk)
    (hvB : v ∈ B.closedDisk) (hvC : v ∉ C.closedDisk)
    (hzC : z ∈ C.closedDisk) (hzB : z ∉ B.closedDisk) :
    (C.boundary ∩ B.openDisk).Nonempty ∧
      (C.boundary ∩ B.closedDiskᶜ).Nonempty := by
  refine ⟨C.boundary_penetrates_of_closedDisk_straddles B huB huC hvB hvC,?_⟩
  by_contra hn
  have hb : C.boundary ⊆ B.closedDisk := by
    intro x hx
    by_contra h'
    exact hn ⟨x,hx,h'⟩
  exact hzB (C.closedDisk_subset_of_boundary_subset B hb hzC)

/-- A physically observed deep hit of an outer mountain, plus its ordinary
cap disk, supplies the exact preceding-row straddling required in Step 3.
The cap disk must contain the entire mountain, and the hole marker must
be outside it. -/
theorem AnnularActivePiece.preceding_row_straddles_ordinary_cap
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G)
    (P : AnnularActivePiece R hw S)
    (hstart : (P.val.path S).start ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (B : JordanDisk) (hcap : A.drawing.pathImage (P.val.path S) ⊆ B.closedDisk)
    (b : ℕ) (hb : 2*b+2 ≤ a) (j : Fin a) (hj : 1 < j.val) (hjb : j.val < b)
    (hit : (A.drawing.pathInterior (P.val.path S) ∩ R.toWeakRailedAnnulus.trimClosed b hb).Nonempty)
    (z : Plane) (hz : z ∈ (R.circle j).disk.closedDisk) (hzB : z ∉ B.closedDisk) :
    ((R.circle j).disk.boundary ∩ B.openDisk).Nonempty ∧
      ((R.circle j).disk.boundary ∩ B.closedDiskᶜ).Nonempty := by
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  obtain ⟨u,hu,huB⟩ := hit
  let v := A.drawing.vertexPoint (P.val.path S).start
  have hvB : v ∈ B.closedDisk := hcap (Or.inl ⟨_,⟨0,rfl⟩,rfl⟩)
  have hvO := ((R.circle O).mem_boundary_iff_vertex _).mpr hstart
  rw [(R.circle O).disk.boundary_eq_closed_sdiff_open] at hvO
  have hv : v ∉ (R.circle j).disk.closedDisk := fun h => hvO.2 (R.nested O j hj h)
  have hu' : u ∈ (R.circle j).disk.openDisk :=
    R.nested j (R.toWeakRailedAnnulus.trimOuterIndex b hb) hjb huB.1
  exact (R.circle j).disk.boundary_straddles_cap_of_excluded_inner_marker
    B (hcap hu.1) hu' hvB hv hz hzB

/-- A finite original row interval between consecutive contacts with a
cap boundary, once it has an interior point in the cap, is a genuine
interior arc. The statement keeps endpoint and edge labels. -/
theorem EmbeddedJordanCycle.exists_row_arc_inside_of_contact_count
    {G : FiniteMultigraph} {d : LocalDrawing G}
    (C B : EmbeddedJordanCycle d)
    (hcount : ∃ i : Fin C.cycle.length, C.cycle.vertex i ∈ B.cycle.vertexSet ∧
      ∃ j : Fin C.cycle.length, C.cycle.vertex j ∈ B.cycle.vertexSet ∧ i ≠ j)
    (hinside : (C.disk.boundary ∩ B.disk.openDisk).Nonempty) :
    ∃ P : GraphPath G, 0 < P.length ∧ P.edgeSet ⊆ C.cycle.edgeSet ∧
      P.vertexSet ⊆ C.cycle.vertexSet ∧
      P.start ∈ B.cycle.vertexSet ∧ P.finish ∈ B.cycle.vertexSet ∧
      d.pathInterior P ⊆ B.disk.openDisk := by
  let S := C.cycle
  let mark : Set (Fin S.length) := {i | S.vertex i ∈ B.cycle.vertexSet}
  have hnum : ∃ i ∈ mark, ∃ j ∈ mark, i ≠ j := hcount
  obtain ⟨x,hx,hxB⟩ := hinside
  rw [← C.image_eq_boundary] at hx
  have existsP : ∃ J : AnnularContactInterval mark, x ∈ d.pathImage (J.path S) := by
    rcases hx with ⟨v,⟨i,rfl⟩,rfl⟩ | h
    · obtain ⟨J,hJ⟩ := AnnularContactInterval.exists_interval_of_edge hnum i
      refine ⟨J,Or.inl ⟨S.vertex i,?_ ,rfl⟩⟩
      rw [(J.path_spec S).2.2.2.2.1]
      exact ⟨i,rfl,hJ.le⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      have hh : ∃ (_ : e ∈ S.edgeSet), x ∈ d.edgeImage e := mem_iUnion.mp he
      obtain ⟨⟨i,rfl⟩,hh⟩ := hh
      obtain ⟨J,hJ⟩ := AnnularContactInterval.exists_interval_of_edge hnum i
      have he : S.edge i ∈ (J.path S).edgeSet := by
        rw [(J.path_spec S).2.2.2.2.2]
        exact ⟨i,rfl,hJ⟩
      exact ⟨J,Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨he,hh⟩⟩)⟩
  obtain ⟨J,hxP⟩ := existsP
  let P := J.path S
  have hs := (J.path_spec S).2.2.1
  have hf := (J.path_spec S).2.2.2.1
  have hps : P.start ∈ B.cycle.vertexSet := hs.symm ▸ J.property.1
  have hpf : P.finish ∈ B.cycle.vertexSet := hf.symm ▸ J.property.2.1
  have hlocal := (J.path_edgeSet_subset S).trans C.edges_local
  have hp := (J.path_spec S).2.1
  have hinter (v : G.Vertex) (h : v ∈ P.vertexSet \ {P.start,P.finish}) :
      v ∉ B.cycle.vertexSet := by
    obtain ⟨j,rfl,hj⟩ := J.path_inner_vertex S h
    exact J.inner_vertex_is_not_marker hj
  have hnoEdge : Disjoint P.edgeSet B.cycle.edgeSet := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ he
    have hbe (e : G.Edge) (h : e ∈ B.cycle.edgeSet) : G.src e ∈ B.cycle.vertexSet ∧
        G.dst e ∈ B.cycle.vertexSet := by
      obtain ⟨q,rfl⟩ := h
      rcases B.cycle.incidence q with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
      · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
    have hbe' := hbe _ he
    have hEnds : P.vertex i.castSucc ∈ B.cycle.vertexSet ∧ P.vertex i.succ ∈ B.cycle.vertexSet := by
      rcases P.incidence i with h | h
      · exact ⟨h.1 ▸ hbe'.1,h.2 ▸ hbe'.2⟩
      · exact ⟨h.2 ▸ hbe'.2,h.1 ▸ hbe'.1⟩
    have hend (j : Fin (P.length+1)) (hj : P.vertex j ∈ B.cycle.vertexSet) :
        j.val = 0 ∨ j.val = P.length := by
      by_contra! hn
      apply hinter _ ⟨⟨j,rfl⟩,?_⟩ hj
      rintro (h | h)
      · exact hn.1 (congrArg Fin.val (P.vertex_injective h))
      · exact hn.2 (congrArg Fin.val (P.vertex_injective h))
    have hb := hend i.castSucc hEnds.1
    have he' := hend i.succ hEnds.2
    simp only [Fin.val_castSucc,Fin.val_succ] at hb he'
    have hlen : P.length = 1 := by have := i.isLt; omega
    have hOne : d.pathImage P ⊆ B.disk.boundary := by
      rw [← B.image_eq_boundary]
      intro y hy
      rcases hy with ⟨v,⟨j,rfl⟩,rfl⟩ | hy
      · have hj : j = i.castSucc ∨ j = i.succ := by
          have := j.isLt
          have := i.isLt
          by_cases hz : j.val = 0
          · exact Or.inl (Fin.ext (by change j.val = i.val; omega))
          · exact Or.inr (Fin.ext (by change j.val = i.val+1; omega))
        rcases hj with rfl | rfl
        · exact Or.inl ⟨_,hEnds.1,rfl⟩
        · exact Or.inl ⟨_,hEnds.2,rfl⟩
      · obtain ⟨e,h⟩ := mem_iUnion.mp hy
        have hh : ∃ (_ : e ∈ P.edgeSet), y ∈ d.edgeImage e := mem_iUnion.mp h
        obtain ⟨⟨j,rfl⟩,hh⟩ := hh
        have hj : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
        subst j
        exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨he,hh⟩⟩)
    have hx' := hOne hxP
    rw [B.disk.boundary_eq_closed_sdiff_open] at hx'
    exact hx'.2 hxB
  have hd : Disjoint (d.pathInterior P) B.disk.boundary := by
    apply Set.disjoint_left.mpr
    intro z hz h
    rw [← B.image_eq_boundary] at h
    have H : z ∈ d.pathImage P ∩ d.cycleImage B.cycle := ⟨hz.1,h⟩
    rw [drawing_path_cycle_inter_of_edge_disjoint d P B.cycle hnoEdge] at H
    obtain ⟨v,hv,rfl⟩ := H
    exact hinter v ⟨hv.1, by
      rintro (rfl | rfl)
      · exact hz.2 (Or.inl rfl)
      · exact hz.2 (Or.inr rfl)⟩ hv.2
  have hxInt : x ∈ d.pathInterior P := by
    refine ⟨hxP,?_⟩
    intro h
    have hh : x ∈ B.disk.boundary := by
      rcases h with h | h
      · rw [show x = d.vertexPoint P.start from h]
        exact (B.mem_boundary_iff_vertex _).mpr hps
      · rw [mem_singleton_iff.mp h]
        exact (B.mem_boundary_iff_vertex _).mpr hpf
    rw [B.disk.boundary_eq_closed_sdiff_open] at hh
    exact hh.2 hxB
  have hsub : d.pathInterior P ⊆ B.disk.openDisk ∪ B.disk.closedDiskᶜ := by
    intro y hy
    by_cases hyB : y ∈ B.disk.openDisk
    · exact Or.inl hyB
    · right
      intro hz
      apply Set.disjoint_left.mp hd hy
      rw [B.disk.boundary_eq_closed_sdiff_open]
      exact ⟨hz,hyB⟩
  refine ⟨P,hp,J.path_edgeSet_subset S,J.path_vertexSet_subset S,hps,hpf,?_⟩
  exact (d.isPreconnected_pathInterior P hp hlocal).subset_left_of_subset_union
    B.disk.openDisk_isOpen B.disk.closedDisk_isClosed.isOpen_compl
    (Set.disjoint_left.mpr fun _ h h' => h' (combing_openDisk_subset_closedDisk _ h))
    hsub ⟨x,hxInt,hxB⟩

/-- An actual fully drawn cycle straddling a drawn Jordan disk has at least
two graph vertex contacts. Witnesses in the middle of an edge either
produce a vertex of the same side, or yield both distinct contact endpoints
at once. -/
theorem EmbeddedJordanCycle.two_contact_indices_of_boundary_straddles
    {G : FiniteMultigraph} {d : LocalDrawing G} (C B : EmbeddedJordanCycle d)
    (hin : (C.disk.boundary ∩ B.disk.openDisk).Nonempty)
    (hout : (C.disk.boundary ∩ B.disk.closedDiskᶜ).Nonempty) :
    ∃ i : Fin C.cycle.length, C.cycle.vertex i ∈ B.cycle.vertexSet ∧
      ∃ j : Fin C.cycle.length, C.cycle.vertex j ∈ B.cycle.vertexSet ∧ i ≠ j := by
  let S := C.cycle
  let Two := ∃ i : Fin S.length, S.vertex i ∈ B.cycle.vertexSet ∧
    ∃ j : Fin S.length, S.vertex j ∈ B.cycle.vertexSet ∧ i ≠ j
  have transfer (U K : Set Plane) {x : Plane} (hx : x ∈ d.cycleImage S) (hxU : x ∈ U)
      (hclosed : ∀ (e : G.Edge) (hl : e ∈ d.localEdges),
        x ∈ range (d.edgeArc e hl) → range (d.edgeArc e hl) ⊆ K)
      (hcase : ∀ y ∈ K, y ∈ U ∨ y ∈ B.disk.boundary) :
      Two ∨ ∃ i : Fin S.length, d.vertexPoint (S.vertex i) ∈ U := by
    rcases hx with ⟨_,⟨i,rfl⟩,rfl⟩ | hx
    · exact Or.inr ⟨i,hxU⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx
      have hh : ∃ (_ : e ∈ S.edgeSet), x ∈ d.edgeImage e := mem_iUnion.mp he
      obtain ⟨⟨i,rfl⟩,hh⟩ := hh
      obtain ⟨hl,hh⟩ := mem_iUnion.mp hh
      let j := cycleNext S.length (by have := S.length_ge_two; omega) i
      have hs : G.Incident (S.edge i) (S.vertex i) (S.vertex j) := S.incidence i
      have hr := hclosed _ hl hh
      obtain ⟨hi,hj⟩ := d.incident_ends_in_edge_range hl hs
      rcases hcase _ (hr hi) with hi | hi
      · exact Or.inr ⟨i,hi⟩
      rcases hcase _ (hr hj) with hj | hj
      · exact Or.inr ⟨j,hj⟩
      exact Or.inl ⟨i,(B.mem_boundary_iff_vertex _).mp hi,j,(B.mem_boundary_iff_vertex _).mp hj,
        fun h => by
          have hh := congrArg Fin.val h
          change i.val = (i.val+1)%S.length at hh
          have := S.length_ge_two
          have := i.isLt
          by_cases hhsmall : i.val+1 < S.length
          · rw [Nat.mod_eq_of_lt hhsmall] at hh
            omega
          · have he : i.val+1 = S.length := by omega
            rw [he,Nat.mod_self] at hh
            omega⟩
  have hnot (e : G.Edge) (hl : e ∈ d.localEdges) (x : Plane) (hx : x ∈ range (d.edgeArc e hl))
      (hxB : x ∉ B.disk.boundary) : e ∉ B.cycle.edgeSet := by
    intro he
    apply hxB
    rw [← B.image_eq_boundary]
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,mem_iUnion.mpr ⟨hl,hx⟩⟩⟩)
  obtain ⟨x,hx,hxB⟩ := hin
  obtain ⟨y,hy,hyB⟩ := hout
  rw [← C.image_eq_boundary] at hx hy
  have hx' := transfer B.disk.openDisk B.disk.closedDisk hx hxB (fun e hl hr => by
    have he := hnot e hl x hr (fun h => (B.disk.boundary_eq_closed_sdiff_open ▸ h).2 hxB)
    rcases B.edge_open_side e hl he with ho | ho
    · exact d.edge_range_subset_of_open_subset_closed e hl B.disk.closedDisk_isClosed
        (ho.trans (combing_openDisk_subset_closedDisk _))
    · have h := d.edge_range_subset_of_open_subset_closed e hl B.disk.openDisk_isOpen.isClosed_compl
        (ho.trans (fun _ hz h => hz (combing_openDisk_subset_closedDisk _ h)))
      exact (h hr hxB).elim)
    (fun z hz => by
      by_cases h : z ∈ B.disk.openDisk
      · exact Or.inl h
      · exact Or.inr (B.disk.boundary_eq_closed_sdiff_open.symm ▸ ⟨hz,h⟩))
  have hy' := transfer B.disk.closedDiskᶜ B.disk.openDiskᶜ hy hyB (fun e hl hr => by
    have he := hnot e hl y hr (fun h => hyB (B.disk.boundary_eq_closed_sdiff_open ▸ h).1)
    rcases B.edge_open_side e hl he with ho | ho
    · have h := d.edge_range_subset_of_open_subset_closed e hl B.disk.closedDisk_isClosed
        (ho.trans (combing_openDisk_subset_closedDisk _))
      exact (hyB (h hr)).elim
    · exact d.edge_range_subset_of_open_subset_closed e hl B.disk.openDisk_isOpen.isClosed_compl
        (ho.trans (fun _ hz h => hz (combing_openDisk_subset_closedDisk _ h))))
    (fun z hz => by
      by_cases h : z ∈ B.disk.closedDisk
      · exact Or.inr (B.disk.boundary_eq_closed_sdiff_open.symm ▸ ⟨h,hz⟩)
      · exact Or.inl h)
  rcases hx' with h | ⟨i,hi⟩
  · exact h
  rcases hy' with h | ⟨j,hj⟩
  · exact h
  have hij : i ≠ j := fun h => hj (combing_openDisk_subset_closedDisk _ (h ▸ hi))
  have hi' : S.vertex i ∉ B.cycle.vertexSet := fun h =>
    ((B.disk.boundary_eq_closed_sdiff_open ▸ ((B.mem_boundary_iff_vertex _).mpr h))).2 hi
  have hj' : S.vertex j ∉ B.cycle.vertexSet := fun h =>
    hj ((B.disk.boundary_eq_closed_sdiff_open ▸ ((B.mem_boundary_iff_vertex _).mpr h))).1
  obtain ⟨P,Q,_,_,hPs,hPf,hQs,hQf,hE,_,hV,hVd⟩ := graphCycle_arc_partition S i j hij
  have hp (v : G.Vertex) (h : v ∈ P.vertexSet) : v ∈ S.vertexSet := hV ▸ Or.inl h
  have hq (v : G.Vertex) (h : v ∈ Q.vertexSet) : v ∈ S.vertexSet := hV ▸ Or.inr h
  have hMeet (L : GraphPath G) (hl : L.edgeSet ⊆ S.edgeSet)
      {s t : G.Vertex} (hs : s ∈ L.vertexSet) (ht : t ∈ L.vertexSet)
      (hsi : d.vertexPoint s ∈ B.disk.openDisk) (hto : d.vertexPoint t ∉ B.disk.closedDisk) :
      (L.vertexSet ∩ B.cycle.vertexSet).Nonempty :=
    B.path_has_contact_of_points_opposite L (hl.trans C.edges_local)
      (Or.inl ⟨s,hs,rfl⟩) (Or.inl ⟨t,ht,rfl⟩) hsi hto
  obtain ⟨p,hpP,hpB⟩ := hMeet P (fun _ h => hE ▸ Or.inl h) ⟨0,hPs⟩ ⟨Fin.last _,hPf⟩ hi hj
  obtain ⟨q,hqQ,hqB⟩ := hMeet Q (fun _ h => hE ▸ Or.inr h) ⟨Fin.last _,hQf⟩ ⟨0,hQs⟩ hi hj
  have hpq : p ≠ q := by
    intro h
    subst q
    rcases hVd ⟨hpP,hqQ⟩ with h | h
    · exact hi' (h ▸ hpB)
    · exact hj' (h ▸ hpB)
  obtain ⟨ip,rfl⟩ := hp p hpP
  obtain ⟨iq,rfl⟩ := hq q hqQ
  exact ⟨ip,hpB,iq,hqB,fun h => hpq (congrArg S.vertex h)⟩

/-- The actual previous-row path inside an ordinary cap: the two-point
straddling itself suffices, with no extra contact-count assumption. -/
theorem EmbeddedJordanCycle.exists_row_arc_inside_of_straddles
    {G : FiniteMultigraph} {d : LocalDrawing G}
    (C B : EmbeddedJordanCycle d)
    (hin : (C.disk.boundary ∩ B.disk.openDisk).Nonempty)
    (hout : (C.disk.boundary ∩ B.disk.closedDiskᶜ).Nonempty) :
    ∃ P : GraphPath G, 0 < P.length ∧ P.edgeSet ⊆ C.cycle.edgeSet ∧
      P.vertexSet ⊆ C.cycle.vertexSet ∧
      P.start ∈ B.cycle.vertexSet ∧ P.finish ∈ B.cycle.vertexSet ∧
      d.pathInterior P ⊆ B.disk.openDisk :=
  C.exists_row_arc_inside_of_contact_count B
    (C.two_contact_indices_of_boundary_straddles B hin hout) hin

/-- A physical outer cap realizes an ordinary side with the whole closed
inner work disk excluded. The contour uses only the true outer row and the
given original cap path. -/
theorem AnnularActivePiece.exists_ordinary_outer_cap
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G)
    (p : AnnularActivePiece R hw S)
    (hstart : (p.val.path S).start ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hfinish : (p.val.path S).finish ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet) :
    ∃ B : EmbeddedJordanCycle A.drawing,
      A.drawing.pathImage (p.val.path S) ⊆ B.disk.boundary ∧
      B.disk.boundary ⊆ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).disk.boundary ∪
        A.drawing.pathImage (p.val.path S) ∧
      B.cycle.edgeSet ⊆ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.edgeSet ∪
        (p.val.path S).edgeSet ∧
      Disjoint B.disk.closedDisk (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).disk.closedDisk := by
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let I := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  let P := p.val.path S
  let D := A.drawing
  let J := R.circle O
  have hgeom := p.geometry R hw S
  have hnest : O.val < I.val := by
    dsimp [O,I,WeakRailedAnnulus.trimOuterIndex,WeakRailedAnnulus.trimInnerIndex]
    omega
  have hInner := R.nested O I hnest
  obtain ⟨B⟩ := exists_graphCrosscutSides J P (p.val.path_spec S).2.1 hgeom.1
    ((J.mem_boundary_iff_vertex _).mpr hstart) ((J.mem_boundary_iff_vertex _).mpr hfinish)
    (fun _ hx => (hgeom.2 hx).1)
  let K := (R.circle I).disk
  have hP : Disjoint K.closedDisk (D.pathImage P) := by
    apply Set.disjoint_left.mpr
    intro x hx h
    by_cases he : x ∈ D.pathInterior P
    · exact (hgeom.2 he).2 hx
    · have he' : x ∈ ({D.vertexPoint P.start,D.vertexPoint P.finish} : Set Plane) := by
        by_contra hn
        exact he ⟨h,hn⟩
      have hb : x ∈ J.disk.boundary := by
        rcases he' with h | h
        · exact h.symm ▸ (J.mem_boundary_iff_vertex _).mpr hstart
        · exact (mem_singleton_iff.mp h).symm ▸ (J.mem_boundary_iff_vertex _).mpr hfinish
      rw [J.disk.boundary_eq_closed_sdiff_open] at hb
      exact hb.2 (hInner hx)
  have hK : K.closedDisk ⊆ B.sides.first.openDisk ∪ B.sides.second.openDisk := by
    rw [← B.sides.open_union]
    exact fun _ hx => ⟨hInner hx,fun hy => Set.disjoint_left.mp hP hx hy⟩
  have hconn : IsPreconnected K.closedDisk := by
    rw [← K.closure_openDisk]
    exact K.openDisk_isConnected.isPreconnected.closure
  have hArc₁ : B.sides.firstArc ⊆ J.disk.boundary := by
    rw [← B.sides.boundary_union]
    exact subset_union_left
  have hArc₂ : B.sides.secondArc ⊆ J.disk.boundary := by
    rw [← B.sides.boundary_union]
    exact subset_union_right
  rcases hconn.subset_or_subset B.sides.first.openDisk_isOpen B.sides.second.openDisk_isOpen
      B.sides.open_disjoint hK with h | h
  · refine ⟨B.second,?_,?_,B.second_edges,?_⟩
    · rw [B.second_boundary,B.sides.second_boundary]
      exact subset_union_right
    · rw [B.second_boundary,B.sides.second_boundary]
      exact union_subset_union hArc₂ Subset.rfl
    · rw [B.second_closed]
      apply Set.disjoint_left.mpr
      intro x hx hxK
      have hx' := B.sides.first_open_subset J.disk (D.pathImage P) (h hxK)
      exact hx'.2 (B.sides.closed_inter ▸ ⟨hx'.1,hx⟩)
  · refine ⟨B.first,?_,?_,B.first_edges,?_⟩
    · rw [B.first_boundary,B.sides.first_boundary]
      exact subset_union_right
    · rw [B.first_boundary,B.sides.first_boundary]
      exact union_subset_union hArc₁ Subset.rfl
    · rw [B.first_closed]
      apply Set.disjoint_left.mpr
      intro x hx hxK
      have hx' := B.sides.second_open_subset J.disk (D.pathImage P) (h hxK)
      exact hx'.2 (B.sides.closed_inter ▸ ⟨hx,hx'.1⟩)

/-- First geometric half of one genuine mountain descent: a deep outer cap
produces an actual preceding-row path whose two endpoints are on that
mountain and whose whole open arc lies in its ordinary side. -/
theorem AnnularActivePiece.actual_preceding_row_arc_inside_ordinary_outer_cap
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G)
    (p : AnnularActivePiece R hw S)
    (hstart : (p.val.path S).start ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hfinish : (p.val.path S).finish ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (b : ℕ) (hb : 2*b+2 ≤ a) (j : Fin a) (hj : 1 < j.val) (hjb : j.val < b)
    (hit : (A.drawing.pathInterior (p.val.path S) ∩ R.toWeakRailedAnnulus.trimClosed b hb).Nonempty) :
    ∃ B : EmbeddedJordanCycle A.drawing, ∃ Q : GraphPath G,
      0 < Q.length ∧ Q.edgeSet ⊆ (R.circle j).cycle.edgeSet ∧
      Q.vertexSet ⊆ (R.circle j).cycle.vertexSet ∧
      Q.start ∈ (p.val.path S).vertexSet ∧ Q.finish ∈ (p.val.path S).vertexSet ∧
      A.drawing.pathInterior Q ⊆ B.disk.openDisk ∧
      A.drawing.pathImage (p.val.path S) ⊆ B.disk.boundary ∧
      Disjoint B.disk.closedDisk (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).disk.closedDisk := by
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let I := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  obtain ⟨B,hBp,hBo,_,hBd⟩ := p.exists_ordinary_outer_cap R hw S hstart hfinish
  have hjI : j.val < I.val := by
    dsimp [I,WeakRailedAnnulus.trimInnerIndex]
    omega
  let z := (R.circle I).disk.map ⟨(0,0),by norm_num [unitClosedDisk]⟩
  have hz : z ∈ (R.circle I).disk.closedDisk := ⟨_,rfl⟩
  have hzj := combing_openDisk_subset_closedDisk _ (R.nested j I hjI hz)
  have hzB := fun h => Set.disjoint_left.mp hBd h hz
  have hBclosed : A.drawing.pathImage (p.val.path S) ⊆ B.disk.closedDisk := fun _ h =>
    (B.disk.boundary_eq_closed_sdiff_open ▸ hBp h).1
  obtain ⟨hin,hout⟩ := p.preceding_row_straddles_ordinary_cap R hw S hstart B.disk hBclosed b hb j hj hjb hit z hzj hzB
  obtain ⟨Q,hpos,hE,hV,hs,hf,hQ⟩ := (R.circle j).exists_row_arc_inside_of_straddles B hin hout
  have back (v : G.Vertex) (hv : v ∈ Q.vertexSet) (hb : v ∈ B.cycle.vertexSet) :
      v ∈ (p.val.path S).vertexSet := by
    have h := hBo ((B.mem_boundary_iff_vertex v).mpr hb)
    apply (A.drawing.vertex_mem_pathImage_iff _ _).mp
    refine h.resolve_left ?_
    intro ho
    rw [(R.circle O).disk.boundary_eq_closed_sdiff_open] at ho
    have hrow := ((R.circle j).mem_boundary_iff_vertex v).mpr (hV hv)
    rw [(R.circle j).disk.boundary_eq_closed_sdiff_open] at hrow
    exact ho.2 (R.nested O j hj hrow.1)
  exact ⟨B,Q,hpos,hE,hV,back _ ⟨0,rfl⟩ hs,back _ ⟨Fin.last _,rfl⟩ hf,hQ,hBp,hBd⟩

/-- A closed set containing the strict interior of a fully drawn nontrivial
path also contains both endpoints, with no assumption on local vertices. -/
private theorem closed_contains_path_of_interior {G : FiniteMultigraph}
    (d : LocalDrawing G) (P : GraphPath G) (hp : 0 < P.length)
    (hl : P.edgeSet ⊆ d.localEdges) {K : Set Plane} (hK : IsClosed K)
    (h : d.pathInterior P ⊆ K) : d.pathImage P ⊆ K := by
  obtain ⟨f,hfinj,hf⟩ := d.drawn_path_arc P hp hl
  have hs : Ioo (0 : UnitInterval) 1 ⊆ f ⁻¹' K := by
    intro t ht
    apply h
    refine ⟨hf ▸ ⟨t,rfl⟩,?_⟩
    rintro (h₀ | h₁)
    · have hh : t = 0 := hfinj (h₀.trans f.source.symm)
      exact ht.1.ne hh.symm
    · have hh : t = 1 := hfinj ((mem_singleton_iff.mp h₁).trans f.target.symm)
      exact ht.2.ne hh
  have hc := (hK.preimage f.continuous).closure_subset_iff.mpr hs
  have hd : closure (Ioo (0 : UnitInterval) 1) = univ := by
    ext t
    rw [closure_subtype]
    have hh : Subtype.val '' Ioo (0 : UnitInterval) 1 = Ioo (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu
      · intro hx
        exact ⟨⟨x,Ioo_subset_Icc_self hx⟩,hx,rfl⟩
    rw [hh,closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact iff_of_true t.property trivial
  rw [hd] at hc
  rw [← hf]
  rintro x ⟨t,rfl⟩
  exact hc trivial

/-- If another original source vertex lies in the ordinary side and inside
the open work band, its consecutive-contact piece is a different outer cap
lying in that side. This is the second geometric half of cap descent;
ensuring that such a source vertex lies on the preceding row shortcut is
the separate minimum-cost step. -/
theorem AnnularActivePiece.exists_outer_cap_from_source_point_in_side
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G)
    (p : AnnularActivePiece R hw S) (B : EmbeddedJordanCycle A.drawing)
    (hBp : A.drawing.pathImage (p.val.path S) ⊆ B.disk.boundary)
    (hBo : B.disk.boundary ⊆ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).disk.boundary ∪
      A.drawing.pathImage (p.val.path S))
    (hBE : B.cycle.edgeSet ⊆ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.edgeSet ∪
      (p.val.path S).edgeSet)
    (hBd : Disjoint B.disk.closedDisk (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).disk.closedDisk)
    (hm : ∃ i ∈ annularWorkMarkers R hw S, ∃ j ∈ annularWorkMarkers R hw S, i ≠ j)
    {v : G.Vertex} (hv : v ∈ S.vertexSet)
    (hW : A.drawing.vertexPoint v ∈ R.toWeakRailedAnnulus.trimOpen 1 hw)
    (hB : A.drawing.vertexPoint v ∈ B.disk.openDisk) :
    ∃ q : AnnularActivePiece R hw S, q ≠ p ∧
      A.drawing.vertexPoint v ∈ A.drawing.pathInterior (q.val.path S) ∧
      (q.val.path S).start ∈ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet ∧
      (q.val.path S).finish ∈ (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet ∧
      A.drawing.pathInterior (q.val.path S) ⊆ B.disk.openDisk := by
  let O := R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
  let I := R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)
  let d := A.drawing
  obtain ⟨q,hq⟩ := mem_iUnion.mp
    (annular_cycle_work_covered_by_active_pieces R hw S hm ⟨Or.inl ⟨v,hv,rfl⟩,hW⟩)
  let Q := q.val.path S
  have hne : q ≠ p := by
    intro h
    subst q
    have hh := hBp hq.1
    rw [B.disk.boundary_eq_closed_sdiff_open] at hh
    exact hh.2 hB
  have hqE : Disjoint Q.edgeSet (p.val.path S).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he₁ he₂
    rw [(q.val.path_spec S).2.2.2.2.2] at he₁
    rw [(p.val.path_spec S).2.2.2.2.2] at he₂
    obtain ⟨i,rfl,hi⟩ := he₁
    obtain ⟨j,hij,hj⟩ := he₂
    have he := S.edge_injective hij
    subst j
    exact hne (Subtype.ext (q.val.edge_unique p.val hi hj))
  have hGeom := q.geometry R hw S
  have hqO : Disjoint Q.edgeSet O.cycle.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he hO
    let t : UnitInterval := ⟨1/2,by norm_num⟩
    have ht₀ : t ≠ intervalZero := fun h => by
      have hh := congrArg Subtype.val h
      norm_num [t,intervalZero] at hh
    have ht₁ : t ≠ intervalOne := fun h => by
      have hh := congrArg Subtype.val h
      norm_num [t,intervalOne] at hh
    let x := d.edgeArc e (hGeom.1 he) t
    have hx : x ∈ d.pathInterior Q := by
      refine ⟨Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,mem_iUnion.mpr ⟨hGeom.1 he,t,rfl⟩⟩⟩),?_⟩
      rintro (h | h)
      · exact d.arc_avoids_vertices e _ t ht₀ ht₁ _ h
      · exact d.arc_avoids_vertices e _ t ht₀ ht₁ _ (mem_singleton_iff.mp h)
    have hxb : x ∈ O.disk.boundary := O.image_eq_boundary ▸
      Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hO,mem_iUnion.mpr ⟨hGeom.1 he,t,rfl⟩⟩⟩)
    rw [O.disk.boundary_eq_closed_sdiff_open] at hxb
    exact hxb.2 (hGeom.2 hx).1
  have hqB : Disjoint Q.edgeSet B.cycle.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he hB
    exact (hBE hB).elim (Set.disjoint_left.mp hqO he) (Set.disjoint_left.mp hqE he)
  have hAvoid : Disjoint (d.pathInterior Q) B.disk.boundary := by
    apply Set.disjoint_left.mpr
    intro x hx h
    have H : x ∈ d.pathImage Q ∩ d.cycleImage B.cycle := ⟨hx.1,B.image_eq_boundary.symm ▸ h⟩
    rw [drawing_path_cycle_inter_of_edge_disjoint d Q B.cycle hqB] at H
    obtain ⟨u,hu,rfl⟩ := H
    have huI : u ∈ Q.vertexSet \ {Q.start,Q.finish} := by
      refine ⟨hu.1,?_⟩
      rintro (rfl | rfl)
      · exact hx.2 (Or.inl rfl)
      · exact hx.2 (Or.inr rfl)
    rcases hBo h with h | h
    · rw [O.disk.boundary_eq_closed_sdiff_open] at h
      exact h.2 (hGeom.2 hx).1
    · have hp' := (d.vertex_mem_pathImage_iff _ _).mp h
      have hne' : q.val ≠ p.val := fun h => hne (Subtype.ext h)
      exact Set.disjoint_left.mp (q.val.interiors_disjoint S p.val hne') huI hp'
  have hCov : d.pathInterior Q ⊆ B.disk.openDisk ∪ B.disk.closedDiskᶜ := by
    intro x hx
    by_cases hi : x ∈ B.disk.openDisk
    · exact Or.inl hi
    · right
      intro ho
      exact Set.disjoint_left.mp hAvoid hx (B.disk.boundary_eq_closed_sdiff_open.symm ▸ ⟨ho,hi⟩)
  have hqIn := (d.isPreconnected_pathInterior Q (q.val.path_spec S).2.1 hGeom.1).subset_left_of_subset_union
    B.disk.openDisk_isOpen B.disk.closedDisk_isClosed.isOpen_compl
    (Set.disjoint_left.mpr fun _ h h' => h' (combing_openDisk_subset_closedDisk _ h))
    hCov ⟨d.vertexPoint v,hq,hB⟩
  have hcl := closed_contains_path_of_interior d Q (q.val.path_spec S).2.1 hGeom.1 B.disk.closedDisk_isClosed
    (hqIn.trans (combing_openDisk_subset_closedDisk _))
  have hend (u : G.Vertex) (hu : u ∈ Q.vertexSet)
      (hmark : u ∈ O.cycle.vertexSet ∨ u ∈ I.cycle.vertexSet) : u ∈ O.cycle.vertexSet := by
    refine hmark.resolve_right ?_
    intro hI
    have h := (I.mem_boundary_iff_vertex _).mpr hI
    rw [I.disk.boundary_eq_closed_sdiff_open] at h
    exact Set.disjoint_left.mp hBd (hcl (Or.inl ⟨u,hu,rfl⟩)) h.1
  refine ⟨q,hne,hq,hend _ ⟨0,rfl⟩ ?_,hend _ ⟨Fin.last _,rfl⟩ ?_,hqIn⟩
  · rw [(q.val.path_spec S).2.2.1]
    exact q.val.property.1
  · rw [(q.val.path_spec S).2.2.2.1]
    exact q.val.property.2.1

#print axioms JordanDisk.boundary_penetrates_of_closedDisk_straddles
#print axioms JordanDisk.boundary_straddles_cap_of_excluded_inner_marker
#print axioms AnnularActivePiece.preceding_row_straddles_ordinary_cap
#print axioms EmbeddedJordanCycle.exists_row_arc_inside_of_contact_count
#print axioms EmbeddedJordanCycle.exists_row_arc_inside_of_straddles
#print axioms AnnularActivePiece.actual_preceding_row_arc_inside_ordinary_outer_cap
#print axioms AnnularActivePiece.exists_outer_cap_from_source_point_in_side
end Q23.Repair
