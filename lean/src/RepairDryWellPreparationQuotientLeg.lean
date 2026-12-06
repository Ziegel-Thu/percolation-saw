import RepairDryWellPreparationQuotientLegArc

open Set
namespace Q23.Repair.Normalization
noncomputable section
open Q23.Repair.PendantGraphInput

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
variable {r s : ℕ} {C : NestedJordanCycles D r} {F : NestedJordanCycles D s} {S : GraphCycle G}
variable {P : PhysicalPiecePartition F S} {T : Set G.Vertex} {hT : TerminalCycle G T S}
variable {A : SpanningSeams P} {K : ∀ i, CircleOrderCertificate P i}

private theorem ActualConvexInputs.branch_vertices_on_cycle
    (Y : ActualConvexInputs C S) (i : Fin Y.branches.count) :
    (Y.branches.path i).vertexSet ⊆ S.vertexSet := by
  intro v hv
  have hh : D.drawing.vertexPoint v ∈ Y.branches.image D.drawing :=
    mem_iUnion.mpr ⟨i,Or.inl ⟨v,hv,rfl⟩⟩
  rw [Y.branches_image] at hh
  rcases hh.1 with ⟨w,hw,he⟩|he
  · exact D.drawing.vertex_injective he ▸ hw
  · obtain ⟨e,he⟩ := mem_iUnion.mp he
    obtain ⟨hS,he⟩ := mem_iUnion.mp he
    obtain ⟨hl,t,he⟩ := mem_iUnion.mp he
    have ht : t = intervalZero ∨ t = intervalOne := by
      by_contra! hn
      exact D.drawing.arc_avoids_vertices e hl t hn.1 hn.2 v he
    obtain ⟨k,rfl⟩ := hS
    rcases S.incidence k with ⟨hs,hf⟩|⟨hs,hf⟩ <;> rcases ht with rfl|rfl
    · exact ⟨k,hs.symm.trans (D.drawing.vertex_injective
        ((D.drawing.arc_start _ hl).symm.trans he))⟩
    · exact ⟨_,hf.symm.trans (D.drawing.vertex_injective
        ((D.drawing.arc_end _ hl).symm.trans he))⟩
    · exact ⟨_,hs.symm.trans (D.drawing.vertex_injective
        ((D.drawing.arc_start _ hl).symm.trans he))⟩
    · exact ⟨k,hf.symm.trans (D.drawing.vertex_injective
        ((D.drawing.arc_end _ hl).symm.trans he))⟩

private theorem collapse_leg_into_spanning_cycle
    (X : InternalContactCollapse P T hT A K) (Q : GraphPath G)
    (hV : Q.vertexSet ⊆ S.vertexSet) (hE : Q.edgeSet ⊆ S.edgeSet)
    (hl : Q.edgeSet ⊆ D.drawing.localEdges) :
    X.collapse.map '' D.drawing.pathImage Q ⊆
      X.disk.drawing.cycleImage A.toCycleOrder.toGraphCycle := by
  rintro _ ⟨z,hz,rfl⟩
  rcases hz with ⟨v,hv,rfl⟩|hz
  · let u := P.branchAt v (hV hv)
    exact Or.inl ⟨u,A.toCycleOrder_spans.symm ▸ mem_univ u,
      X.collapse.vertexPoint_at_branch_vertex u (P.branchAt_mem v (hV hv))⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp hz
    obtain ⟨hQ,hz⟩ := mem_iUnion.mp he
    by_cases hc : e ∈ circleEdges F
    · obtain ⟨u,hu,_⟩ := P.edge_owner e (Or.inl (hE hQ))
      cases u with
      | inl u =>
        have hz' : z ∈ P.physicalBranchImage u :=
          Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hu,hz⟩⟩)
        exact Or.inl ⟨u,A.toCycleOrder_spans.symm ▸ mem_univ u,
          (X.collapse.map_of_branch_mem u hz').symm⟩
      | inr f => exact (P.route_contains_no_contact_edge f e hu ⟨hE hQ,hc⟩).elim
    · obtain ⟨f,hf,_⟩ := P.exists_unique_route_for_off_circle_S_edge e (hE hQ) hc
      have hfc : f ∈ A.toCycleOrder.toGraphCycle.edgeSet :=
        (A.toCycleOrder_exact_image _).2 ⟨e,hE hQ,hc,hf.1,hf.2⟩
      have hfl : f ∈ collapsedLocalEdges P := by
        change (P.route f).edgeSet ⊆ D.drawing.localEdges
        rw [hf.2]
        exact singleton_subset_iff.mpr (hl hQ)
      have hzi : z ∈ D.drawing.pathImage (P.route f) :=
        Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hf.2.symm ▸ mem_singleton e,hz⟩⟩)
      right
      refine mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hfc,?_⟩⟩
      change X.collapse.map z ∈ X.collapse.localDrawing.edgeImage f
      rw [X.collapse.edgeImage_eq _ hfl]
      exact ⟨z,hzi,rfl⟩

/-- A proper old leg has a genuine positive graph path in the physical
quotient. Its endpoints retain their positions on the working boundary,
and its entire trace and strict interior are the actual images under the
audited contraction. No synthetic paths or selected cycle contacts. -/
theorem InternalContactCollapse.exists_quotient_preparedLeg
    (X : InternalContactCollapse P T hT A K) (Y : ActualConvexInputs C S)
    (i : Fin Y.branches.count) (L : PreparedLeg (Y.branches.path i) D)
    (hExt : ∃ v ∈ A.toCycleOrder.toGraphCycle.vertexSet,
      X.disk.drawing.vertexPoint v ∉ X.disk.disk.closedDisk) :
    ∃ Q : GraphPath P.quotientGraph,
      0 < Q.length ∧ Q.edgeSet ⊆ A.toCycleOrder.toGraphCycle.edgeSet ∩ X.disk.drawing.localEdges ∧
      Q.start = P.branchAt L.path.start
        (ActualConvexInputs.branch_vertices_on_cycle Y i (L.vertices_subset ⟨0,rfl⟩)) ∧
      Q.finish = P.branchAt L.path.finish
        (ActualConvexInputs.branch_vertices_on_cycle Y i (L.vertices_subset ⟨Fin.last _,rfl⟩)) ∧
      X.disk.drawing.vertexPoint Q.start = D.drawing.vertexPoint L.path.start ∧
      X.disk.drawing.vertexPoint Q.finish = D.drawing.vertexPoint L.path.finish ∧
      X.disk.drawing.pathImage Q = X.collapse.map '' D.drawing.pathImage L.path ∧
      X.disk.drawing.pathInterior Q = X.collapse.map '' D.drawing.pathInterior L.path := by
  let V := X.disk.drawing
  let C₀ := A.toCycleOrder.toGraphCycle
  let hLS : L.path.vertexSet ⊆ S.vertexSet := L.vertices_subset.trans (ActualConvexInputs.branch_vertices_on_cycle Y i)
  let a := P.branchAt L.path.start (hLS ⟨0,rfl⟩)
  let b := P.branchAt L.path.finish (hLS ⟨Fin.last _,rfl⟩)
  let p := D.drawing.vertexPoint L.path.start
  let q := D.drawing.vertexPoint L.path.finish
  let Z := X.collapse.map '' D.drawing.pathImage L.path
  have hpd : p ∈ D.disk.closedDisk \ D.disk.openDisk := D.disk.boundary_eq_closed_sdiff_open ▸ L.start_boundary
  have hqd : q ∈ D.disk.closedDisk \ D.disk.openDisk := D.disk.boundary_eq_closed_sdiff_open ▸ L.finish_boundary
  have hA : V.vertexPoint a = p :=
    (X.collapse.vertexPoint_at_branch_vertex a (P.branchAt_mem L.path.start _)).trans
      (X.fixed_outside_open p hpd.2)
  have hB : V.vertexPoint b = q :=
    (X.collapse.vertexPoint_at_branch_vertex b (P.branchAt_mem L.path.finish _)).trans
      (X.fixed_outside_open q hqd.2)
  have hpq : p ≠ q := by
    intro hpq
    have h := congrArg Fin.val (L.path.vertex_injective (D.drawing.vertex_injective hpq))
    change 0 = L.path.length at h
    have ha := L.positive
    omega
  have hab : a ≠ b := fun h => hpq (hA.symm.trans ((congrArg V.vertexPoint h).trans hB))
  have hZ : Z ⊆ V.cycleImage C₀ ∩ X.disk.disk.closedDisk := by
    refine fun z hz => ⟨collapse_leg_into_spanning_cycle X L.path hLS
      (L.edges_subset.trans ((Y.branch_on_cycle i).trans inter_subset_left)) L.edges_local hz,?_⟩
    obtain ⟨w,hw,rfl⟩ := hz
    exact X.preserves_closed (Y.branch_closed i (L.image_subset hw))
  obtain ⟨f,hf,hfI⟩ := D.drawing.drawn_path_arc L.path L.positive L.edges_local
  let g : Path p q :=
    ⟨⟨X.collapse.map ∘ f,X.collapse.continuous.comp f.continuous⟩,
      (congrArg X.collapse.map f.source).trans (X.fixed_outside_open p hpd.2),
      (congrArg X.collapse.map f.target).trans (X.fixed_outside_open q hqd.2)⟩
  have hg : range g = Z := by
    change range (X.collapse.map ∘ f) = Z
    rw [range_comp,hfI]
  have gInside (t : UnitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
      g t ∈ D.disk.openDisk := by
    apply (X.preserves_open _).2
    have ht : f t ∈ D.drawing.pathInterior L.path := by
      refine ⟨hfI ▸ ⟨t,rfl⟩,?_⟩
      rintro (h|h)
      · exact ht0 (hf (h.trans f.source.symm))
      · exact ht1 (hf (h.trans f.target.symm))
    exact (L.interior_exact ▸ ht).2
  have hg₀ (t : UnitInterval) (ht : g t = p) : t = 0 := by
    by_contra hn
    have hn' : t ≠ 1 := fun he => hpq ((he ▸ ht).symm.trans g.target)
    exact hpd.2 (ht ▸ gInside t hn hn')
  have hg₁ (t : UnitInterval) (ht : g t = q) : t = 1 := by
    by_contra hn
    have hn' : t ≠ 0 := fun he => hpq (g.source.symm.trans (he ▸ ht))
    exact hqd.2 (ht ▸ gInside t hn' hn)
  have hpZ : p ∈ Z := hg ▸ ⟨0,g.source⟩
  have hqZ : q ∈ Z := hg ▸ ⟨1,g.target⟩
  have hcomp : connectedComponentIn (V.cycleImage C₀ ∩ X.disk.disk.closedDisk) p ∈
      diskSegments (V.cycleImage C₀) X.disk.disk := ⟨p,hZ hpZ,rfl⟩
  have hcon : IsPreconnected Z := hg ▸ isPreconnected_range g.continuous
  have hsub := hcon.subset_connectedComponentIn hpZ hZ
  obtain ⟨J,hJE,_,_,_,_,hJC⟩ := croppedCycleBranches_full C₀ hExt
  rw [hJC] at hcomp
  obtain ⟨j,hj⟩ := hcomp
  change V.pathImage (J.path j) = _ at hj
  rw [← hj] at hsub
  let B := J.path j
  have ha : a ∈ B.vertexSet := (V.vertex_mem_pathImage_iff B a).mp (hA.symm ▸ hsub hpZ)
  have hb : b ∈ B.vertexSet := (V.vertex_mem_pathImage_iff B b).mp (hB.symm ▸ hsub hqZ)
  obtain ⟨Q,hQa,hQb,hQV,hQE⟩ := branch_subpath_exists B a b ha hb
  have hQpos : 0 < Q.length := by
    by_contra! hn
    have e : (Fin.last Q.length) = 0 := Fin.ext (by simp; omega)
    exact hab (hQa.symm.trans ((congrArg Q.vertex e).symm.trans hQb))
  have hBpos : 0 < B.length := by
    by_contra! hn
    have h0 (j : Fin (B.length+1)) : j = 0 := Fin.ext (by have := j.isLt; simp; omega)
    obtain ⟨j,hj⟩ := ha
    obtain ⟨k,hk⟩ := hb
    rw [h0 j] at hj
    rw [h0 k] at hk
    exact hab (hj.symm.trans hk)
  have hQl : Q.edgeSet ⊆ V.localEdges := hQE.trans ((hJE j).trans inter_subset_right)
  obtain ⟨m,hm,hmI⟩ := V.drawn_path_arc B hBpos ((hJE j).trans inter_subset_right)
  obtain ⟨u,hu,huI⟩ := V.drawn_path_arc Q hQpos hQl
  have hQp : V.vertexPoint Q.start = p := (congrArg V.vertexPoint hQa).trans hA
  have hQq : V.vertexPoint Q.finish = q := (congrArg V.vertexPoint hQb).trans hB
  let u' := u.cast hQp.symm hQq.symm
  have hu'I : range u' = V.pathImage Q := huI
  have hu' : Function.Injective u' := hu
  have hQBI : V.pathImage Q ⊆ V.pathImage B := by
    rintro z (⟨w,hw,he⟩|hz)
    · exact Or.inl ⟨w,hQV hw,he⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨hQ,hz⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hQE hQ,hz⟩⟩)
  have he := range_eq_of_simple_ends_in_ambient_arc m hm g u'
    (hg.symm ▸ hmI.symm ▸ hsub) (hu'I.symm ▸ hmI.symm ▸ hQBI)
    hg₀ hg₁ (fun t ht => hu' (ht.trans u'.source.symm)) (fun t ht => hu' (ht.trans u'.target.symm))
  rw [hg,hu'I] at he
  refine ⟨Q,hQpos,hQE.trans (hJE j),hQa,hQb,hQp,hQq,he.symm,?_⟩
  change V.pathImage Q \ {V.vertexPoint Q.start,V.vertexPoint Q.finish} =
    X.collapse.map '' (D.drawing.pathImage L.path \ {p,q})
  rw [← he,hQp,hQq]
  apply Subset.antisymm
  · rintro z ⟨⟨w,hw,rfl⟩,hn⟩
    refine ⟨w,⟨hw,?_⟩,rfl⟩
    rintro (rfl|rfl)
    · exact hn (Or.inl (X.fixed_outside_open p hpd.2))
    · exact hn (Or.inr (X.fixed_outside_open q hqd.2))
  · rintro _ ⟨w,hw,rfl⟩
    refine ⟨⟨w,hw.1,rfl⟩,?_⟩
    have h : w ∈ D.disk.openDisk := (L.interior_exact ▸ (show w ∈ D.drawing.pathInterior L.path from hw)).2
    have hz : X.collapse.map w ∈ D.disk.openDisk := (X.preserves_open w).2 h
    rintro (h|h)
    · exact hpd.2 (h ▸ hz)
    · exact hqd.2 (h ▸ hz)

#print axioms InternalContactCollapse.exists_quotient_preparedLeg

/-- An exterior original terminal supplies the quotient exterior witness
required by clipping the actual quotient spanning cycle. -/
theorem InternalContactCollapse.quotient_has_exterior
    (X : InternalContactCollapse P T hT A K) (hn : T.Nonempty) :
    ∃ v ∈ A.toCycleOrder.toGraphCycle.vertexSet,
      X.disk.drawing.vertexPoint v ∉ X.disk.disk.closedDisk := by
  obtain ⟨v,hv⟩ := hn
  let q := P.branchAt v (hT hv)
  refine ⟨q,A.toCycleOrder_spans.symm ▸ mem_univ q,?_⟩
  exact X.terminals_outside q ⟨v,hv,rfl⟩

/-- Exact trace-level contact sets are transported by the actual contraction,
as long as the original leg trace is saturated. -/
theorem InternalContactCollapse.quotient_leg_contact_eq
    (X : InternalContactCollapse P T hT A K) (L : GraphPath G)
    (Q : GraphPath P.quotientGraph)
    (hiq : X.disk.drawing.pathImage Q = X.collapse.map '' D.drawing.pathImage L)
    (hs : X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) = D.drawing.pathImage L)
    (k : Fin s) :
    X.disk.drawing.pathImage Q ∩ (X.circles.circle k).disk.boundary =
      X.collapse.map '' (D.drawing.pathImage L ∩ (F.circle k).disk.boundary) := by
  change X.disk.drawing.pathImage Q ∩ (X.circleDisk k).boundary = _
  rw [hiq,X.circleBoundary]
  apply Subset.antisymm
  · rintro z ⟨hz,⟨p,hp,rfl⟩⟩
    have hh : p ∈ X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) := hz
    exact ⟨p,⟨hs ▸ hh,hp⟩,rfl⟩
  · exact image_inter_subset _ _ _

/-- Membership of a quotient leg vertex is exactly representation by a
physical branch inside the original leg. Saturation even shows that the
whole representing branch is contained in the old leg, not just one point. -/
theorem InternalContactCollapse.quotient_leg_vertex_mem_iff
    (X : InternalContactCollapse P T hT A K) (L : GraphPath G)
    (Q : GraphPath P.quotientGraph)
    (hiq : X.disk.drawing.pathImage Q = X.collapse.map '' D.drawing.pathImage L)
    (hs : X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) = D.drawing.pathImage L)
    (v : P.quotientGraph.Vertex) :
    v ∈ Q.vertexSet ↔ (P.branch v).vertexSet ⊆ L.vertexSet := by
  constructor
  · intro hv u hu
    have hh := (X.disk.drawing.vertex_mem_pathImage_iff Q v).mpr hv
    rw [hiq] at hh
    have he := X.collapse.vertexPoint_at_branch_vertex v hu
    change X.collapse.localDrawing.vertexPoint v ∈ _ at hh
    rw [he] at hh
    have hh' : D.drawing.vertexPoint u ∈
        X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) := hh
    exact (D.drawing.vertex_mem_pathImage_iff L u).mp (hs ▸ hh')
  · intro h
    have huv : (P.branch v).start ∈ (P.branch v).vertexSet := ⟨0,rfl⟩
    have hu := (D.drawing.vertex_mem_pathImage_iff L _).mpr (h huv)
    apply (X.disk.drawing.vertex_mem_pathImage_iff Q v).mp
    rw [hiq]
    exact ⟨_,hu,(X.collapse.vertexPoint_at_branch_vertex v huv).symm⟩

private theorem pathImage_single_edge {H : FiniteMultigraph} (d : LocalDrawing H)
    (p : GraphPath H) (e : H.Edge) (h₁ : p.length = 1) (hE : p.edgeSet = {e})
    (hl : e ∈ d.localEdges) : d.pathImage p = d.edgeImage e := by
  apply Subset.antisymm
  · rintro z (⟨v,⟨i,rfl⟩,rfl⟩|hz)
    · let k : Fin p.length := ⟨0,by omega⟩
      have hk : p.edge k = e := mem_singleton_iff.mp (hE ▸ (show p.edge k ∈ p.edgeSet from ⟨k,rfl⟩))
      have hi : i = k.castSucc ∨ i = k.succ := by
        by_cases h : i.val = 0
        · exact Or.inl (Fin.ext h)
        · right
          apply Fin.ext
          have := i.isLt
          dsimp [k]
          omega
      have hinc := p.incidence k
      rw [hk] at hinc
      rcases hinc with ⟨hs,hf⟩|⟨hs,hf⟩ <;> rcases hi with rfl|rfl
      · exact mem_iUnion.mpr ⟨hl,intervalZero,(d.arc_start _ hl).trans (congrArg d.vertexPoint hs)⟩
      · exact mem_iUnion.mpr ⟨hl,intervalOne,(d.arc_end _ hl).trans (congrArg d.vertexPoint hf)⟩
      · exact mem_iUnion.mpr ⟨hl,intervalOne,(d.arc_end _ hl).trans (congrArg d.vertexPoint hf)⟩
      · exact mem_iUnion.mpr ⟨hl,intervalZero,(d.arc_start _ hl).trans (congrArg d.vertexPoint hs)⟩
    · obtain ⟨f,hf⟩ := mem_iUnion.mp hz
      obtain ⟨hf,hz⟩ := mem_iUnion.mp hf
      have h : f = e := mem_singleton_iff.mp (hE ▸ hf)
      exact h ▸ hz
  · intro z hz
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hE.symm ▸ mem_singleton e,hz⟩⟩)

private theorem edge_mem_of_edgeImage_subset_path {H : FiniteMultigraph} (d : LocalDrawing H)
    (p : GraphPath H) (e : H.Edge) (hl : e ∈ d.localEdges)
    (hsub : d.edgeImage e ⊆ d.pathImage p) : e ∈ p.edgeSet := by
  let t : UnitInterval := ⟨1/2,by norm_num⟩
  have ht0 : t ≠ intervalZero := by
    intro h
    have hh := congrArg Subtype.val h
    norm_num [t,intervalZero] at hh
  have ht1 : t ≠ intervalOne := by
    intro h
    have hh := congrArg Subtype.val h
    norm_num [t,intervalOne] at hh
  have hz := hsub (show d.edgeArc e hl t ∈ d.edgeImage e from mem_iUnion.mpr ⟨hl,t,rfl⟩)
  rcases hz with ⟨v,_,hv⟩|hz
  · exact (d.arc_avoids_vertices _ _ _ ht0 ht1 _ hv.symm).elim
  · obtain ⟨f,hf⟩ := mem_iUnion.mp hz
    obtain ⟨hf,hz⟩ := mem_iUnion.mp hf
    obtain ⟨hfL,u,hu⟩ := mem_iUnion.mp hz
    by_cases h : e = f
    · exact h ▸ hf
    · exact ((d.arcs_intersect_at_ends e f hl hfL h t u hu.symm).1.elim ht0 ht1).elim

/-- On edges of the actual quotient spanning cycle, the quotient leg
contains an edge exactly when it contains the single original edge that
it represents. Contracted zero edges are not mislabeled as routes. -/
theorem InternalContactCollapse.quotient_leg_edge_mem_iff
    (X : InternalContactCollapse P T hT A K) (L : GraphPath G)
    (Q : GraphPath P.quotientGraph) (e : P.quotientGraph.Edge)
    (heS : e ∈ A.toCycleOrder.toGraphCycle.edgeSet) (heL : e ∈ X.disk.drawing.localEdges)
    (hiq : X.disk.drawing.pathImage Q = X.collapse.map '' D.drawing.pathImage L)
    (hs : X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) = D.drawing.pathImage L) :
    e ∈ Q.edgeSet ↔ ∃ f, (P.route e).edgeSet = {f} ∧ f ∈ L.edgeSet := by
  obtain ⟨f,_,_,h₁,hE⟩ := (A.toCycleOrder_exact_image e).mp heS
  have heL' : e ∈ collapsedLocalEdges P := heL
  have hfL : f ∈ D.drawing.localEdges := heL' (hE.symm ▸ mem_singleton f)
  have hI := pathImage_single_edge D.drawing (P.route e) f h₁ hE hfL
  have hIm : X.disk.drawing.edgeImage e = X.collapse.map '' D.drawing.edgeImage f := by
    change X.collapse.localDrawing.edgeImage e = _
    rw [X.collapse.edgeImage_eq e heL',hI]
  constructor
  · intro he
    refine ⟨f,hE,edge_mem_of_edgeImage_subset_path D.drawing L f hfL ?_⟩
    intro z hz
    have h : X.collapse.map z ∈ X.disk.drawing.pathImage Q :=
      Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,hIm.symm ▸ mem_image_of_mem _ hz⟩⟩)
    rw [hiq] at h
    exact hs ▸ (show z ∈ X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) from h)
  · rintro ⟨g,hG,hg⟩
    have hfg : f = g := mem_singleton_iff.mp (hG ▸ (hE.symm ▸ mem_singleton f))
    subst g
    apply edge_mem_of_edgeImage_subset_path X.disk.drawing Q e heL
    rw [hIm,hiq]
    apply image_mono
    exact fun z hz => Or.inr (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hg,hz⟩⟩)

#print axioms InternalContactCollapse.quotient_has_exterior
#print axioms InternalContactCollapse.quotient_leg_contact_eq
#print axioms InternalContactCollapse.quotient_leg_vertex_mem_iff
#print axioms InternalContactCollapse.quotient_leg_edge_mem_iff

theorem InternalContactCollapse.spanning_circle_edges_disjoint
    (X : InternalContactCollapse P T hT A K) (k : Fin s) :
    Disjoint A.toCycleOrder.toGraphCycle.edgeSet (X.circles.circle k).cycle.edgeSet := by
  refine disjoint_left.mpr fun e he hK => ?_
  obtain ⟨f,_,hf,_,hE⟩ := (A.toCycleOrder_exact_image e).mp he
  have hk : e ∈ (K k).order.toGraphCycle.edgeSet := hK
  have hmem : f ∈ (F.circle k).cycle.edgeSet :=
    ((K k).routes_exact _).mp hk (hE.symm ▸ mem_singleton f)
  exact hf (mem_iUnion.mpr ⟨k,hmem⟩)

theorem InternalContactCollapse.quotient_leg_contact_vertices_image
    (X : InternalContactCollapse P T hT A K) (L : GraphPath G)
    (Q : GraphPath P.quotientGraph)
    (hQ : Q.edgeSet ⊆ A.toCycleOrder.toGraphCycle.edgeSet)
    (hiq : X.disk.drawing.pathImage Q = X.collapse.map '' D.drawing.pathImage L)
    (hs : X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) = D.drawing.pathImage L)
    (k : Fin s) :
    X.disk.drawing.vertexPoint '' pathCycleVertices Q (X.circles.circle k).cycle =
      X.collapse.map '' (D.drawing.pathImage L ∩ (F.circle k).disk.boundary) := by
  have hdis := (X.spanning_circle_edges_disjoint k).mono_left hQ
  have he := drawing_path_cycle_inter_of_edge_disjoint X.disk.drawing Q
    (X.circles.circle k).cycle hdis
  rw [(X.circles.circle k).image_eq_boundary] at he
  exact he.symm.trans (X.quotient_leg_contact_eq L Q hiq hs k)

theorem InternalContactCollapse.quotient_leg_contact_ncard
    (X : InternalContactCollapse P T hT A K) (L : GraphPath G)
    (Q : GraphPath P.quotientGraph)
    (hQ : Q.edgeSet ⊆ A.toCycleOrder.toGraphCycle.edgeSet)
    (hiq : X.disk.drawing.pathImage Q = X.collapse.map '' D.drawing.pathImage L)
    (hs : X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) = D.drawing.pathImage L)
    (k : Fin s) :
    (pathCycleVertices Q (X.circles.circle k).cycle).ncard =
      (X.collapse.map '' (D.drawing.pathImage L ∩ (F.circle k).disk.boundary)).ncard := by
  rw [← X.quotient_leg_contact_vertices_image L Q hQ hiq hs k]
  exact (ncard_image_of_injective _ X.disk.drawing.vertex_injective).symm

#print axioms InternalContactCollapse.spanning_circle_edges_disjoint
#print axioms InternalContactCollapse.quotient_leg_contact_vertices_image
#print axioms InternalContactCollapse.quotient_leg_contact_ncard

private theorem components_ncard_eq_finite_image_of_connected_fibers
    (f : Plane → Plane) (hf : Continuous f) (Z : Set Plane) (hfin : (f '' Z).Finite)
    (hc : ∀ z ∈ f '' Z, IsPreconnected (Z ∩ f ⁻¹' {z})) :
    (components Z).ncard = (f '' Z).ncard := by
  let c := fun z : Plane => Z ∩ f ⁻¹' {z}
  have hcomp (x : Plane) (hx : x ∈ Z) : connectedComponentIn Z x = c (f x) := by
    apply Subset.antisymm
    · intro p hp
      have hC : IsPreconnected (connectedComponentIn Z x) := isPreconnected_connectedComponentIn
      have he := hC.constant_of_mapsTo
        hfin.isDiscrete hf.continuousOn
        (fun u hu => mem_image_of_mem _ (connectedComponentIn_subset _ _ hu))
        hp (mem_connectedComponentIn hx)
      exact ⟨connectedComponentIn_subset _ _ hp,he⟩
    · exact (hc (f x) (mem_image_of_mem _ hx)).subset_connectedComponentIn ⟨hx,rfl⟩ inter_subset_left
  have he : components Z = c '' (f '' Z) := by
    ext U
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f x,mem_image_of_mem _ hx,(hcomp x hx).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(hcomp x hx).symm⟩
  have hi : Set.InjOn c (f '' Z) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    have h : x ∈ c (f x) := ⟨hx,rfl⟩
    exact (show x ∈ c (f y) from hxy ▸ h).2
  rw [he]
  exact hi.ncard_image

/-- The counted quotient contact vertices correspond bijectively to the
connected components of the physical old leg/circle contact set. -/
theorem InternalContactCollapse.quotient_leg_contact_components_ncard
    (X : InternalContactCollapse P T hT A K) (L : GraphPath G)
    (Q : GraphPath P.quotientGraph)
    (hQ : Q.edgeSet ⊆ A.toCycleOrder.toGraphCycle.edgeSet)
    (hiq : X.disk.drawing.pathImage Q = X.collapse.map '' D.drawing.pathImage L)
    (hs : X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage L) = D.drawing.pathImage L)
    (k : Fin s) :
    (pathCycleVertices Q (X.circles.circle k).cycle).ncard =
      (components (D.drawing.pathImage L ∩ (F.circle k).disk.boundary)).ncard := by
  let Z := D.drawing.pathImage L ∩ (F.circle k).disk.boundary
  let map := X.collapse.map
  have he := X.quotient_leg_contact_vertices_image L Q hQ hiq hs k
  have hfin : (map '' Z).Finite := by
    change (X.collapse.map '' Z).Finite
    rw [← he]
    letI : Finite P.quotientGraph.Vertex :=
      inferInstanceAs (Finite (Fin P.quotientGraph.vertexCount))
    exact (Set.toFinite _).image _
  have hc (z : Plane) (hz : z ∈ map '' Z) : IsPreconnected (Z ∩ map ⁻¹' {z}) := by
    change z ∈ X.collapse.map '' Z at hz
    rw [← he] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    let p := D.drawing.vertexPoint (P.branch v).start
    have hp : p ∈ D.drawing.pathImage (P.branch v) := Or.inl ⟨_,⟨0,rfl⟩,rfl⟩
    have hpMap : map p = X.disk.drawing.vertexPoint v := rfl
    have hFiber : ∀ x : Plane, map x = X.disk.drawing.vertexPoint v ↔
        x ∈ D.drawing.pathImage (P.branch v) := by
      intro x
      constructor
      · intro hx
        rcases (X.collapse.fiber x p).mp (hx.trans hpMap.symm) with h|⟨w,hw,hw'⟩
        · exact h.symm ▸ hp
        · have h := (X.collapse.map_of_branch_mem w hw').symm.trans hpMap
          exact (X.collapse.vertexPosition_injective h) ▸ hw
      · exact fun h => X.collapse.map_of_branch_mem v h
    have hKm : X.disk.drawing.vertexPoint v ∈ X.collapse.map '' Z := he ▸ ⟨v,hv,rfl⟩
    have hEq : Z ∩ map ⁻¹' {X.disk.drawing.vertexPoint v} = D.drawing.pathImage (P.branch v) := by
      ext x
      constructor
      · intro hx
        exact (hFiber _).mp hx.2
      · intro hx
        have hxK := (hFiber _).mpr hx
        obtain ⟨u,hu,hu'⟩ := hKm
        have huX : x ∈ map ⁻¹' (map '' D.drawing.pathImage L) :=
          ⟨u,hu.1,hu'.trans hxK.symm⟩
        have huC : x ∈ map ⁻¹' (map '' (F.circle k).disk.boundary) :=
          ⟨u,hu.2,hu'.trans hxK.symm⟩
        exact ⟨⟨hs ▸ huX,X.collapse.input_circle_boundary_saturated k ▸ huC⟩,hxK⟩
    rw [hEq]
    by_cases hp' : 0 < (P.branch v).length
    · obtain ⟨g,_,hg⟩ := D.drawing.drawn_path_arc (P.branch v) hp' (P.physicalBranch_edgesLocal v)
      rw [← hg]
      exact isPreconnected_range g.continuous
    · rw [D.drawing.pathImage_eq_singleton_of_length_zero (P.branch v) (by omega)]
      exact isPreconnected_singleton
  rw [X.quotient_leg_contact_ncard L Q hQ hiq hs k]
  exact (components_ncard_eq_finite_image_of_connected_fibers map X.collapse.continuous Z hfin hc).symm

#print axioms InternalContactCollapse.quotient_leg_contact_components_ncard
end
end Q23.Repair.Normalization
