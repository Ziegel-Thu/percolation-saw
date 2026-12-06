import RepairDryWellPreparationPendantArcs
import RepairNormalizationData

open Set
namespace Q23.Repair

/-- A genuine finite restriction of an old disk drawing with selected new
degree-one exterior terminals. The Boolean chooses one of two disjoint
rays, allowing both ends of a singleton branch at its unique old vertex. -/
structure PendantGraphInput {G : FiniteMultigraph} (D : LocalDiskEmbedding G)
    (I : Type) where
  selected : Set G.Edge
  selected_local : selected ⊆ D.drawing.localEdges
  base : I → G.Vertex
  side : I → Bool
  base_boundary : ∀ i, D.drawing.vertexPoint (base i) ∈ D.disk.boundary
  marked_injective : Function.Injective (fun i => (base i,side i))

namespace PendantGraphInput
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {I : Type}
variable (P : PendantGraphInput D I) [Finite I]

abbrev InteriorVertices (D : LocalDiskEmbedding G) :=
  {v : G.Vertex // D.drawing.vertexPoint v ∈ D.disk.closedDisk}
abbrev BoundaryVertices (D : LocalDiskEmbedding G) :=
  {v : G.Vertex // D.drawing.vertexPoint v ∈ D.disk.boundary}

theorem boundary_closed (v : BoundaryVertices D) :
    D.drawing.vertexPoint v.val ∈ D.disk.closedDisk := by
  obtain ⟨v,h⟩ := v
  rw [D.disk.boundary_eq_closed_sdiff_open] at h
  exact h.1

def anchor (i : I) : BoundaryVertices D := ⟨P.base i,P.base_boundary i⟩

theorem selected_src_closed (e : P.selected) :
    D.drawing.vertexPoint (G.src e.val) ∈ D.disk.closedDisk := by
  have h := P.selected_local e.property
  exact D.edges_in_disk _ h (mem_iUnion.mpr ⟨h,intervalZero,D.drawing.arc_start _ h⟩)

theorem selected_dst_closed (e : P.selected) :
    D.drawing.vertexPoint (G.dst e.val) ∈ D.disk.closedDisk := by
  have h := P.selected_local e.property
  exact D.edges_in_disk _ h (mem_iUnion.mpr ⟨h,intervalOne,D.drawing.arc_end _ h⟩)

private instance vertexFinite (G : FiniteMultigraph) : Finite G.Vertex :=
  inferInstanceAs (Finite (Fin G.vertexCount))
private instance edgeFinite (G : FiniteMultigraph) : Finite G.Edge :=
  inferInstanceAs (Finite (Fin G.edgeCount))

private noncomputable abbrev vFintype (D : LocalDiskEmbedding G) (I : Type) [Finite I] :
    Fintype (InteriorVertices D ⊕ I) := Fintype.ofFinite _
private noncomputable abbrev eFintype (P : PendantGraphInput D I) :
    Fintype (P.selected ⊕ I) := Fintype.ofFinite _

/-- Physical labels of the retained and newly added vertices. -/
noncomputable def vertexCode : InteriorVertices D ⊕ I ≃
    Fin (@Fintype.card _ (vFintype D I)) :=
  @Fintype.equivFin _ (vFintype D I)

/-- Physical labels of the retained and newly added edges. -/
noncomputable def edgeCode : P.selected ⊕ I ≃
    Fin (@Fintype.card _ (eFintype P)) :=
  @Fintype.equivFin _ (eFintype P)

noncomputable def graph : FiniteMultigraph where
  vertexCount := @Fintype.card _ (vFintype D I)
  edgeCount := @Fintype.card _ (eFintype P)
  src e := vertexCode <| (P.edgeCode.symm e).elim
    (fun f => Sum.inl ⟨G.src f.val,P.selected_src_closed f⟩)
    (fun i => Sum.inl ⟨P.base i,boundary_closed (P.anchor i)⟩)
  dst e := vertexCode <| (P.edgeCode.symm e).elim
    (fun f => Sum.inl ⟨G.dst f.val,P.selected_dst_closed f⟩) Sum.inr

noncomputable def oldVertex (v : InteriorVertices D) : P.graph.Vertex :=
  vertexCode (Sum.inl v)

noncomputable def leafVertex (i : I) : P.graph.Vertex :=
  vertexCode (Sum.inr i)

noncomputable def oldEdge (e : P.selected) : P.graph.Edge := P.edgeCode (Sum.inl e)
noncomputable def leafEdge (i : I) : P.graph.Edge := P.edgeCode (Sum.inr i)

@[simp] theorem src_old (e : P.selected) :
    P.graph.src (P.oldEdge e) = P.oldVertex ⟨G.src e.val,P.selected_src_closed e⟩ := by
  simp [graph,oldEdge,oldVertex]
@[simp] theorem dst_old (e : P.selected) :
    P.graph.dst (P.oldEdge e) = P.oldVertex ⟨G.dst e.val,P.selected_dst_closed e⟩ := by
  simp [graph,oldEdge,oldVertex]
@[simp] theorem src_leaf (i : I) :
    P.graph.src (P.leafEdge i) = P.oldVertex ⟨P.base i,boundary_closed (P.anchor i)⟩ := by
  simp [graph,leafEdge,oldVertex]
@[simp] theorem dst_leaf (i : I) : P.graph.dst (P.leafEdge i) = P.leafVertex i := by
  simp [graph,leafEdge,leafVertex]

private theorem edge_cases (e : P.graph.Edge) :
    (∃ f, e = P.oldEdge f) ∨ (∃ i, e = P.leafEdge i) := by
  cases h : P.edgeCode.symm e with
  | inl f => exact Or.inl ⟨f,(P.edgeCode.apply_symm_apply e).symm.trans (congrArg P.edgeCode h)⟩
  | inr i => exact Or.inr ⟨i,(P.edgeCode.apply_symm_apply e).symm.trans (congrArg P.edgeCode h)⟩

private theorem vertex_cases (v : P.graph.Vertex) :
    (∃ w, v = P.oldVertex w) ∨ (∃ i, v = P.leafVertex i) := by
  let E : InteriorVertices D ⊕ I ≃ Fin P.graph.vertexCount := vertexCode
  cases h : E.symm v with
  | inl w => exact Or.inl ⟨w,(E.apply_symm_apply v).symm.trans (congrArg E h)⟩
  | inr i => exact Or.inr ⟨i,(E.apply_symm_apply v).symm.trans (congrArg E h)⟩

theorem old_ne_leaf (v : InteriorVertices D) (i : I) :
    P.oldVertex v ≠ P.leafVertex i := by
  intro h
  have hh := (vertexCode (D:=D) (I:=I)).injective h
  cases hh

theorem leafVertex_only_incident (i : I) (e : P.graph.Edge) :
    P.graph.IncidentAt e (P.leafVertex i) ↔ e = P.leafEdge i := by
  constructor
  · intro h
    rcases P.edge_cases e with ⟨f,rfl⟩|⟨j,rfl⟩
    · rcases h with h|h
      · exact (P.old_ne_leaf _ i ((P.src_old f).symm.trans h)).elim
      · exact (P.old_ne_leaf _ i ((P.dst_old f).symm.trans h)).elim
    · rcases h with h|h
      · exact (P.old_ne_leaf _ i ((P.src_leaf j).symm.trans h)).elim
      · have hj := Sum.inr.inj ((vertexCode (D:=D) (I:=I)).injective ((P.dst_leaf j).symm.trans h))
        exact congrArg P.leafEdge hj
  · rintro rfl
    exact Or.inr (P.dst_leaf i)

variable (A : D.disk.PendantArcs (fun v : BoundaryVertices D => D.drawing.vertexPoint v.val))

noncomputable def point (v : P.graph.Vertex) : Plane :=
  ((vertexCode (D:=D) (I:=I)).symm v).elim
    (fun w => D.drawing.vertexPoint w.val)
    (fun i => A.arc (P.anchor i) (P.side i) intervalOne)

noncomputable def arc (e : P.graph.Edge) : UnitInterval → Plane :=
  (P.edgeCode.symm e).elim
    (fun f => D.drawing.edgeArc f.val (P.selected_local f.property))
    (fun i => A.arc (P.anchor i) (P.side i))

@[simp] theorem point_old (v : InteriorVertices D) :
    P.point A (P.oldVertex v) = D.drawing.vertexPoint v.val := by simp [point,oldVertex]
@[simp] theorem point_leaf (i : I) :
    P.point A (P.leafVertex i) = A.arc (P.anchor i) (P.side i) intervalOne := by
  simp [point,leafVertex]
@[simp] theorem arc_old (f : P.selected) :
    P.arc A (P.oldEdge f) = D.drawing.edgeArc f.val (P.selected_local f.property) := by
  simp [arc,oldEdge]
@[simp] theorem arc_leaf (i : I) :
    P.arc A (P.leafEdge i) = A.arc (P.anchor i) (P.side i) := by simp [arc,leafEdge]

private theorem intervalOne_ne_zero : intervalOne ≠ intervalZero := by
  intro h
  have hh := congrArg Subtype.val h
  norm_num [intervalOne,intervalZero] at hh

private theorem marked_anchor (i j : I) (h : i ≠ j) :
    (P.anchor i,P.side i) ≠ (P.anchor j,P.side j) := by
  intro he
  exact h (P.marked_injective (Prod.ext (congrArg (fun k => k.1.val) he) (congrArg (fun p : BoundaryVertices D × Bool => p.2) he)))

private theorem arc_old_mem_closed (f : P.selected) (t : UnitInterval) :
    P.arc A (P.oldEdge f) t ∈ D.disk.closedDisk := by
  rw [P.arc_old]
  have h := P.selected_local f.property
  exact D.edges_in_disk _ h (mem_iUnion.mpr ⟨h,t,rfl⟩)

private theorem mix_arcs (f : P.selected) (i : I) (t u : UnitInterval)
    (he : P.arc A (P.oldEdge f) t = P.arc A (P.leafEdge i) u) :
    (t = intervalZero ∨ t = intervalOne) ∧ u = intervalZero := by
  have hu : u = intervalZero := by
    by_contra hn
    apply A.outside (P.anchor i) (P.side i) u hn
    rw [← congrFun (P.arc_leaf A i) u,← he]
    exact P.arc_old_mem_closed A f t
  subst u
  simp only [P.arc_old,P.arc_leaf,A.starts] at he
  refine ⟨?_,rfl⟩
  by_contra! hn
  exact D.drawing.arc_avoids_vertices _ _ t hn.1 hn.2 (P.base i) he

/-- The actual graph drawing contains the selected old arcs unchanged and
exactly the newly constructed exterior leaf arcs. No old exterior edge or
unembedded exterior vertex is drawn. -/
noncomputable def drawing : LocalDrawing P.graph where
  vertexPoint := P.point A
  vertex_injective := by
    intro v w hvw
    rcases P.vertex_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
      rcases P.vertex_cases w with ⟨w,rfl⟩|⟨w,rfl⟩ <;>
      simp only [P.point_old,P.point_leaf] at hvw
    · exact congrArg P.oldVertex (Subtype.ext (D.drawing.vertex_injective hvw))
    · exact (A.outside (P.anchor w) (P.side w) _ intervalOne_ne_zero (hvw ▸ v.property)).elim
    · exact (A.outside (P.anchor v) (P.side v) _ intervalOne_ne_zero (hvw.symm ▸ w.property)).elim
    · by_cases h : v = w
      · exact congrArg P.leafVertex h
      · exact (intervalOne_ne_zero ((A.only_common_start _ _ _ _ _ _ hvw
          (P.marked_anchor v w h)).2.1)).elim
  localEdges := univ
  edgeArc := fun e _ => P.arc A e
  arc_continuous := by
    intro e _
    rcases P.edge_cases e with ⟨f,rfl⟩|⟨i,rfl⟩
    · rw [P.arc_old]
      exact D.drawing.arc_continuous _ _
    · rw [P.arc_leaf]
      exact A.continuous _ _
  arc_start := by
    intro e _
    rcases P.edge_cases e with ⟨f,rfl⟩|⟨i,rfl⟩
    · rw [P.arc_old,P.src_old,P.point_old]
      exact D.drawing.arc_start _ _
    · rw [P.arc_leaf,P.src_leaf,P.point_old]
      exact A.starts _ _
  arc_end := by
    intro e _
    rcases P.edge_cases e with ⟨f,rfl⟩|⟨i,rfl⟩
    · rw [P.arc_old,P.dst_old,P.point_old]
      exact D.drawing.arc_end _ _
    · rw [P.arc_leaf,P.dst_leaf,P.point_leaf]
  arc_simple := by
    intro e _ t u h
    rcases P.edge_cases e with ⟨f,rfl⟩|⟨i,rfl⟩
    · rw [P.arc_old] at h
      rcases D.drawing.arc_simple _ _ _ _ h with he|⟨ht,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨ht,by rw [P.src_old,P.dst_old]; exact congrArg P.oldVertex (Subtype.ext he)⟩
    · rw [P.arc_leaf] at h
      exact Or.inl (A.injective _ _ h)
  arc_avoids_vertices := by
    intro e _ t ht0 ht1 v h
    rcases P.edge_cases e with ⟨f,rfl⟩|⟨i,rfl⟩ <;>
      rcases P.vertex_cases v with ⟨w,rfl⟩|⟨j,rfl⟩
    · simp only [P.arc_old,P.point_old] at h
      exact D.drawing.arc_avoids_vertices _ _ _ ht0 ht1 _ h
    · have hl := P.arc_old_mem_closed A f t
      rw [h,P.point_leaf] at hl
      exact A.outside _ _ _ intervalOne_ne_zero hl
    · rw [P.point_old,P.arc_leaf] at h
      exact A.outside _ _ _ ht0 (h.symm ▸ w.property)
    · rw [P.point_leaf,P.arc_leaf] at h
      by_cases hji : i = j
      · subst j
        exact ht1 (A.injective _ _ h)
      · exact ht0 (A.only_common_start _ _ _ _ _ _ h (P.marked_anchor _ _ hji)).2.1
  arcs_intersect_at_ends := by
    intro e f _ _ hef t u h
    rcases P.edge_cases e with ⟨e,rfl⟩|⟨i,rfl⟩ <;>
      rcases P.edge_cases f with ⟨f,rfl⟩|⟨j,rfl⟩
    · simp only [P.arc_old] at h
      exact D.drawing.arcs_intersect_at_ends _ _ _ _
        (fun he => hef (congrArg P.oldEdge (Subtype.ext he))) _ _ h
    · obtain ⟨ht,hu⟩ := P.mix_arcs A e j t u h
      exact ⟨ht,Or.inl hu⟩
    · obtain ⟨hu,ht⟩ := P.mix_arcs A f i u t h.symm
      exact ⟨Or.inl ht,hu⟩
    · simp only [P.arc_leaf] at h
      have hn : i ≠ j := fun h => hef (congrArg P.leafEdge h)
      obtain ⟨_,ht,hu⟩ := A.only_common_start _ _ _ _ _ _ h (P.marked_anchor _ _ hn)
      exact ⟨Or.inl ht,Or.inl hu⟩

theorem drawing_all_edges (e : P.graph.Edge) : e ∈ (P.drawing A).localEdges := mem_univ e

theorem drawing_leaf_outside (i : I) :
    (P.drawing A).vertexPoint (P.leafVertex i) ∉ D.disk.closedDisk := by
  change P.point A (P.leafVertex i) ∉ _
  rw [P.point_leaf]
  exact A.outside _ _ _ intervalOne_ne_zero

#print axioms drawing
#print axioms drawing_leaf_outside

theorem oldVertex_injective : Function.Injective P.oldVertex := by
  intro x y h
  exact Sum.inl.inj ((vertexCode (D:=D) (I:=I)).injective h)

theorem graph_simple (hG : SimpleFiniteGraph G) : SimpleFiniteGraph P.graph := by
  constructor
  · intro e
    rcases P.edge_cases e with ⟨f,rfl⟩|⟨i,rfl⟩
    · rw [P.src_old,P.dst_old]
      intro h
      exact hG.1 f.val (congrArg Subtype.val (P.oldVertex_injective h))
    · rw [P.src_leaf,P.dst_leaf]
      exact P.old_ne_leaf _ _
  · intro e f h
    rcases P.edge_cases f with ⟨f,rfl⟩|⟨j,rfl⟩
    · rcases P.edge_cases e with ⟨e,rfl⟩|⟨i,rfl⟩
      · have hi : G.Incident e.val (G.src f.val) (G.dst f.val) := by
          unfold FiniteMultigraph.Incident at h ⊢
          simp only [P.src_old,P.dst_old] at h
          rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
          · exact Or.inl ⟨congrArg Subtype.val (P.oldVertex_injective h₁),
              congrArg Subtype.val (P.oldVertex_injective h₂)⟩
          · exact Or.inr ⟨congrArg Subtype.val (P.oldVertex_injective h₁),
              congrArg Subtype.val (P.oldVertex_injective h₂)⟩
        exact congrArg P.oldEdge (Subtype.ext (hG.2 _ _ hi))
      · unfold FiniteMultigraph.Incident at h
        simp only [P.src_old,P.dst_old,P.dst_leaf] at h
        exact (h.elim (fun h => P.old_ne_leaf _ _ h.2.symm)
          (fun h => P.old_ne_leaf _ _ h.2.symm)).elim
    · apply (P.leafVertex_only_incident j e).mp
      rw [← P.dst_leaf j]
      exact h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

private def largeRoundDisk (ρ : ℝ) (hr : 0 < ρ) : JordanDisk where
  map z := (ρ*z.val.1,ρ*z.val.2)
  continuous := by fun_prop
  injective := by
    intro x y h
    exact Subtype.ext (Prod.ext
      ((mul_right_inj' hr.ne').mp (congrArg Prod.fst h))
      ((mul_right_inj' hr.ne').mp (congrArg Prod.snd h)))

/-- Any compact subset of the actual product plane is contained in the
interior of a larger round Jordan disk. -/
theorem compact_subset_roundDisk {K : Set Plane} (hK : IsCompact K) :
    ∃ B : JordanDisk, K ⊆ B.openDisk := by
  obtain ⟨r,hs⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  let a : ℝ := max 0 r
  let ρ : ℝ := 2*a+1
  have ha : 0 ≤ a := le_max_left _ _
  have hr : 0 < ρ := by dsimp [ρ]; linarith
  refine ⟨largeRoundDisk ρ hr,?_⟩
  intro z hz
  have hh := Metric.mem_closedBall.mp (hs hz)
  rw [Prod.dist_eq,max_le_iff] at hh
  have hx := hh.1
  have hy := hh.2
  change dist z.1 0 ≤ r at hx
  change dist z.2 0 ≤ r at hy
  rw [Real.dist_eq,sub_zero] at hx hy
  have hx' : |z.1| ≤ a := hx.trans (le_max_right _ _)
  have hy' : |z.2| ≤ a := hy.trans (le_max_right _ _)
  have hsx : z.1^2 ≤ a^2 := by
    rw [← sq_abs z.1]
    exact pow_le_pow_left₀ (abs_nonneg _) hx' _
  have hsy : z.2^2 ≤ a^2 := by
    rw [← sq_abs z.2]
    exact pow_le_pow_left₀ (abs_nonneg _) hy' _
  have hq : z.1^2+z.2^2 < ρ^2 := by dsimp [ρ]; nlinarith [sq_nonneg a]
  let u : Plane := (z.1 / ρ,z.2 / ρ)
  have hu : u ∈ unitOpenDisk := by
    change (z.1 / ρ)^2+(z.2 / ρ)^2 < 1
    rw [div_pow,div_pow,← add_div,div_lt_one₀ (sq_pos_of_pos hr)]
    exact hq
  have hu' : u ∈ unitClosedDisk := by
    change u.1^2+u.2^2 ≤ 1
    exact le_of_lt (show u.1^2+u.2^2 < 1 from hu)
  refine ⟨⟨u,hu'⟩,hu,?_⟩
  change (ρ*(z.1/ρ),ρ*(z.2/ρ)) = z
  exact Prod.ext (mul_div_cancel₀ _ hr.ne') (mul_div_cancel₀ _ hr.ne')

/-- The auxiliary graph is planar on every one of its edges. A larger round
Jordan disk contains even the exterior leaves, whereas the old boundary
still determines the convex-linkage clipping disk. -/
theorem exists_ambient_embedding :
    ∃ B : LocalDiskEmbedding P.graph, B.drawing = P.drawing A ∧
      D.disk.closedDisk ⊆ B.disk.openDisk := by
  let K := D.disk.closedDisk ∪ ⋃ e : P.graph.Edge, range (P.arc A e)
  have hc : IsCompact K := by
    apply D.disk.closedDisk_isCompact.union
    apply isCompact_iUnion
    intro e
    exact isCompact_range ((P.drawing A).arc_continuous e (P.drawing_all_edges A e))
  obtain ⟨B,hB⟩ := compact_subset_roundDisk hc
  let H : LocalDiskEmbedding P.graph := {
    disk := B
    drawing := P.drawing A
    edges_in_disk := by
      intro e _ z hz
      obtain ⟨he,ht,heq⟩ := mem_iUnion.mp hz
      have hw : z ∈ B.openDisk := hB (Or.inr (mem_iUnion.mpr ⟨e,ht,heq⟩))
      rw [← B.closure_openDisk]
      exact subset_closure hw
    interior_complete := fun _ _ e _ => P.drawing_all_edges A e }
  exact ⟨H,rfl,fun z hz => hB (Or.inl hz)⟩

#print axioms graph_simple
#print axioms exists_ambient_embedding

#print axioms leafVertex_only_incident
end PendantGraphInput
end Q23.Repair
