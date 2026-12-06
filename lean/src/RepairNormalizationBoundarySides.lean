import RepairDiskTopology
import RepairDrawingIntersection

open Set
namespace Q23.Repair

private theorem cycleEnds_mem {G : FiniteMultigraph} (c : GraphCycle G)
    (e : G.Edge) (he : e ∈ c.edgeSet) : G.src e ∈ c.vertexSet ∧ G.dst e ∈ c.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases c.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨i,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨i,h₂.symm⟩⟩

/-- Realization of a Jordan cycle has no other vertices on its boundary. -/
theorem EmbeddedJordanCycle.mem_boundary_iff_vertex {G : FiniteMultigraph}
    {d : LocalDrawing G} (J : EmbeddedJordanCycle d) (v : G.Vertex) :
    d.vertexPoint v ∈ J.disk.boundary ↔ v ∈ J.cycle.vertexSet := by
  rw [← J.image_eq_boundary]
  constructor
  · rintro (⟨w, hw, heq⟩ | h)
    · exact d.vertex_injective heq ▸ hw
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp h
      obtain ⟨heC, h⟩ := Set.mem_iUnion.mp he
      obtain ⟨hl, t, ht⟩ := Set.mem_iUnion.mp h
      have hend : t = intervalZero ∨ t = intervalOne := by
        by_contra! hne
        exact d.arc_avoids_vertices e hl t hne.1 hne.2 v ht
      rcases hend with rfl | rfl
      · exact d.vertex_injective ((d.arc_start e hl).symm.trans ht) ▸ (cycleEnds_mem J.cycle e heC).1
      · exact d.vertex_injective ((d.arc_end e hl).symm.trans ht) ▸ (cycleEnds_mem J.cycle e heC).2
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩

/-- An edge incident to an interior point is locally drawn. It cannot cross
a drawn Jordan cycle from its interior to its exterior without a boundary endpoint. -/
theorem LocalDiskEmbedding.no_edge_from_circle_inside_to_outside
    {G : FiniteMultigraph} (D : LocalDiskEmbedding G)
    (J : EmbeddedJordanCycle D.drawing) (hsub : J.disk.openDisk ⊆ D.disk.openDisk)
    (e : G.Edge) (u v : G.Vertex) (he : G.Incident e u v)
    (hu : D.drawing.vertexPoint u ∈ J.disk.openDisk)
    (hv : D.drawing.vertexPoint v ∉ J.disk.closedDisk) : False := by
  have hb (w : G.Vertex) (hin : w = u ∨ w = v) :
      D.drawing.vertexPoint w ∉ J.disk.boundary := by
    rw [J.disk.boundary_eq_closed_sdiff_open]
    rcases hin with rfl | rfl
    · exact fun h => h.2 hu
    · exact fun h => hv h.1
  have hl : e ∈ D.drawing.localEdges := by
    apply D.interior_complete u (hsub hu) e
    rcases he with ⟨he,_⟩ | ⟨_,he⟩
    · exact Or.inl he
    · exact Or.inr he
  let V : Set G.Vertex := {w | w = u ∨ w = v}
  have hend : G.src e ∈ V ∧ G.dst e ∈ V := by
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> exact ⟨by change _ = u ∨ _ = v; simp [h₁], by change _ = u ∨ _ = v; simp [h₂]⟩
  have hdis : Disjoint ({e} : Set G.Edge) J.cycle.edgeSet := by
    apply Set.disjoint_left.mpr
    intro f hf hfJ
    have hfe : f = e := hf
    subst f
    exact hb _ hend.1
      ((J.mem_boundary_iff_vertex _).mpr (cycleEnds_mem J.cycle e hfJ).1)
  have hinter := drawing_graphImage_inter_of_edge_disjoint D.drawing V J.cycle.vertexSet
    {e} J.cycle.edgeSet hdis (by
      intro f hf
      have hfe : f = e := hf
      subst f
      exact hend) (cycleEnds_mem J.cycle)
  have hnonempty : Disjoint (Set.range (D.drawing.edgeArc e hl)) J.disk.boundary := by
    apply Set.disjoint_left.mpr
    intro x hx hxb
    have hxG : x ∈ D.drawing.graphImage V {e} :=
      Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨rfl,Set.mem_iUnion.mpr ⟨hl,hx⟩⟩⟩)
    rw [← J.image_eq_boundary] at hxb
    have hxI : x ∈ D.drawing.graphImage V {e} ∩ D.drawing.cycleImage J.cycle := ⟨hxG,hxb⟩
    change x ∈ D.drawing.graphImage V {e} ∩ D.drawing.graphImage J.cycle.vertexSet J.cycle.edgeSet at hxI
    rw [hinter] at hxI
    obtain ⟨w, hw, _⟩ := hxI
    exact hb w hw.1
      ((J.mem_boundary_iff_vertex _).mpr hw.2)
  have hconn : IsPreconnected (Set.range (D.drawing.edgeArc e hl)) :=
    isPreconnected_range (D.drawing.arc_continuous e hl)
  have hEnds : D.drawing.vertexPoint u ∈ Set.range (D.drawing.edgeArc e hl) ∧
      D.drawing.vertexPoint v ∈ Set.range (D.drawing.edgeArc e hl) := by
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨⟨intervalZero,(D.drawing.arc_start e hl).trans (congrArg D.drawing.vertexPoint h₁)⟩,
        ⟨intervalOne,(D.drawing.arc_end e hl).trans (congrArg D.drawing.vertexPoint h₂)⟩⟩
    · exact ⟨⟨intervalOne,(D.drawing.arc_end e hl).trans (congrArg D.drawing.vertexPoint h₂)⟩,
        ⟨intervalZero,(D.drawing.arc_start e hl).trans (congrArg D.drawing.vertexPoint h₁)⟩⟩
  obtain ⟨w, _, hw⟩ := hu
  exact J.disk.connected_avoids_boundary_outside _ hconn hnonempty
    ⟨_,hEnds.2,hv⟩ hEnds.1 ⟨w,hw⟩

/-- The reverse direction follows by applying planar invariance of domain to
the inverse parameterization on the interior of the target disk. -/
theorem JordanDisk.interior_closedDisk_eq_openDisk (J : JordanDisk) :
    interior J.closedDisk = J.openDisk := by
  apply Set.Subset.antisymm
  · let U := interior J.closedDisk
    letI : CompactSpace unitClosedDisk := isCompact_iff_compactSpace.mp unitClosedDisk_isCompact
    let E := (J.continuous.isClosedEmbedding J.injective).isEmbedding.toHomeomorph
    let g : U → J.closedDisk := fun x => ⟨x.val, interior_subset x.property⟩
    let f : U → Plane := fun x => (E.symm (g x)).val
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    have hf : Continuous f := continuous_subtype_val.comp (E.symm.continuous.comp hg)
    have hfi : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun z : J.closedDisk => z.val) (E.symm.injective (Subtype.ext h)))
    have hF : IsOpen (Set.range f) := by
      simpa only [Set.image_univ] using
        planar_invariance_of_domain U isOpen_interior f hf hfi Set.univ isOpen_univ
    have hD : Set.range f ⊆ unitClosedDisk := by
      rintro _ ⟨x,rfl⟩
      exact (E.symm (g x)).property
    intro x hx
    let y := E.symm (g ⟨x,hx⟩)
    have hy : y.val ∈ Set.range f := ⟨⟨x,hx⟩,rfl⟩
    have hyopen : y.val ∈ unitOpenDisk := by
      change y.val.1 ^ 2 + y.val.2 ^ 2 < 1
      by_contra! hygt
      let m : ℝ → Plane := fun a => (a * y.val.1, a * y.val.2)
      have hm : Continuous m := (continuous_id.mul continuous_const).prodMk
        (continuous_id.mul continuous_const)
      have ho : IsOpen (m ⁻¹' Set.range f) := hm.isOpen_preimage _ hF
      have hsubset : m ⁻¹' Set.range f ⊆ Set.Iic (1 : ℝ) := by
        intro a ha
        have hbound := hD ha
        change (a * y.val.1) ^ 2 + (a * y.val.2) ^ 2 ≤ 1 at hbound
        have hb' : a^2 * (y.val.1^2 + y.val.2^2) ≤ 1 := by nlinarith only [hbound]
        change a ≤ 1
        by_contra! h
        have hsquare : 1 < a^2 := by nlinarith only [h, sq_nonneg (a-1)]
        have hprod := mul_le_mul_of_nonneg_left hygt (sq_nonneg a)
        nlinarith only [hb', hsquare, hprod]
      have h1 : (1 : ℝ) ∈ m ⁻¹' Set.range f := by
        change (1 * y.val.1, 1 * y.val.2) ∈ Set.range f
        simpa only [one_mul, Prod.eta] using hy
      have h1' := interior_mono hsubset (ho.interior_eq.symm ▸ h1)
      rw [interior_Iic] at h1'
      exact (lt_irrefl (1 : ℝ)) h1'
    refine ⟨y, hyopen, ?_⟩
    exact congrArg Subtype.val (E.apply_symm_apply (g ⟨x,hx⟩))
  · exact interior_maximal (by rintro _ ⟨z, _, rfl⟩; exact ⟨z,rfl⟩) J.openDisk_isOpen

theorem JordanDisk.openDisk_subset_of_closedDisk_subset {J K : JordanDisk}
    (h : J.closedDisk ⊆ K.closedDisk) : J.openDisk ⊆ K.openDisk := by
  rw [← J.interior_closedDisk_eq_openDisk, ← K.interior_closedDisk_eq_openDisk]
  exact interior_mono h

/-- Interior status is unchanged across an edge whose two endpoints avoid the
Jordan-cycle vertices. It also works for an edge not known to be locally drawn. -/
theorem LocalDiskEmbedding.circle_inside_iff_across_edge
    {G : FiniteMultigraph} (D : LocalDiskEmbedding G) (J : EmbeddedJordanCycle D.drawing)
    (hsub : J.disk.closedDisk ⊆ D.disk.closedDisk)
    (e : G.Edge) (u v : G.Vertex) (he : G.Incident e u v)
    (hu : u ∉ J.cycle.vertexSet) (hv : v ∉ J.cycle.vertexSet) :
    D.drawing.vertexPoint u ∈ J.disk.openDisk ↔ D.drawing.vertexPoint v ∈ J.disk.openDisk := by
  have hdir (a b : G.Vertex) (hab : G.Incident e a b) (hb : b ∉ J.cycle.vertexSet)
      (ha : D.drawing.vertexPoint a ∈ J.disk.openDisk) :
      D.drawing.vertexPoint b ∈ J.disk.openDisk := by
    by_contra hbo
    have hbc : D.drawing.vertexPoint b ∉ J.disk.closedDisk := by
      intro hc
      apply hb ((J.mem_boundary_iff_vertex b).mp ?_)
      rw [J.disk.boundary_eq_closed_sdiff_open]
      exact ⟨hc,hbo⟩
    exact D.no_edge_from_circle_inside_to_outside J
      (JordanDisk.openDisk_subset_of_closedDisk_subset hsub) e a b hab ha hbc
  exact ⟨hdir u v he hv, hdir v u (he.elim Or.inr Or.inl) hu⟩

/-- No boundary-free graph path can change its Jordan side. -/
theorem LocalDiskEmbedding.circle_inside_iff_along_path
    {G : FiniteMultigraph} (D : LocalDiskEmbedding G) (J : EmbeddedJordanCycle D.drawing)
    (hsub : J.disk.closedDisk ⊆ D.disk.closedDisk) (P : GraphPath G)
    (hP : Disjoint P.vertexSet J.cycle.vertexSet) (i : Fin (P.length + 1)) :
    D.drawing.vertexPoint P.start ∈ J.disk.openDisk ↔
      D.drawing.vertexPoint (P.vertex i) ∈ J.disk.openDisk := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    exact ih.trans (D.circle_inside_iff_across_edge J hsub _ _ _ (P.incidence i)
      (fun h => Set.disjoint_left.mp hP ⟨i.castSucc,rfl⟩ h)
      (fun h => Set.disjoint_left.mp hP ⟨i.succ,rfl⟩ h))

/-- The interior indices of a graph path stay on one side when they avoid
the Jordan boundary. Endpoints of the path may lie on the boundary. -/
theorem LocalDiskEmbedding.circle_inside_iff_interior_path_indices
    {G : FiniteMultigraph} (D : LocalDiskEmbedding G) (J : EmbeddedJordanCycle D.drawing)
    (hsub : J.disk.closedDisk ⊆ D.disk.closedDisk) (P : GraphPath G)
    (hP : ∀ k : Fin (P.length + 1), 0 < k.val → k.val < P.length →
      D.drawing.vertexPoint (P.vertex k) ∉ J.disk.boundary)
    (i j : Fin (P.length + 1)) (hi₀ : 0 < i.val) (hi₁ : i.val < P.length)
    (hj₀ : 0 < j.val) (hj₁ : j.val < P.length) :
    D.drawing.vertexPoint (P.vertex i) ∈ J.disk.openDisk ↔
      D.drawing.vertexPoint (P.vertex j) ∈ J.disk.openDisk := by
  let first : Fin (P.length + 1) := ⟨1,by omega⟩
  have hfirst (k : ℕ) (hk₀ : 0 < k) (hk₁ : k < P.length) :
      D.drawing.vertexPoint (P.vertex first) ∈ J.disk.openDisk ↔
      D.drawing.vertexPoint (P.vertex ⟨k,by omega⟩) ∈ J.disk.openDisk := by
    induction k with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst n
        rfl
      · let l : Fin P.length := ⟨n,by omega⟩
        have hl₀ : 0 < l.castSucc.val := by change 0 < n; omega
        have hl₁ : l.castSucc.val < P.length := by change n < P.length; omega
        have hr₀ : 0 < l.succ.val := by change 0 < n + 1; omega
        have hr₁ : l.succ.val < P.length := by change n + 1 < P.length; omega
        have hvert (a : Fin (P.length + 1)) (ha₀ : 0 < a.val) (ha₁ : a.val < P.length) :
            P.vertex a ∉ J.cycle.vertexSet :=
          fun ha => hP a ha₀ ha₁ ((J.mem_boundary_iff_vertex _).mpr ha)
        exact (ih (by omega) (by omega)).trans (D.circle_inside_iff_across_edge J hsub
          _ _ _ (P.incidence l) (hvert _ hl₀ hl₁) (hvert _ hr₀ hr₁))
  exact (hfirst i.val hi₀ hi₁).symm.trans (hfirst j.val hj₀ hj₁)

#print axioms LocalDiskEmbedding.circle_inside_iff_interior_path_indices
#print axioms JordanDisk.interior_closedDisk_eq_openDisk
#print axioms JordanDisk.openDisk_subset_of_closedDisk_subset
#print axioms LocalDiskEmbedding.circle_inside_iff_across_edge
#print axioms LocalDiskEmbedding.circle_inside_iff_along_path
#print axioms EmbeddedJordanCycle.mem_boundary_iff_vertex
#print axioms LocalDiskEmbedding.no_edge_from_circle_inside_to_outside
end Q23.Repair
