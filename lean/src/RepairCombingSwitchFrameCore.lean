import RepairCombingSwitchGeometry
import RepairPathIndexInterval
import RepairRailOrderedContacts
import RepairNormalizationBoundarySides

namespace Q23.Repair.CombingSwitch

open Set

/-- The uncontracted four-row frame in the ORIGINAL graph.  Each of the
twelve contacts is an actual path, and the seventeen connecting paths avoid
the contact interiors.  No point-contact grid or quotient graph is assumed.
The two horizontal gaps in each row join consecutive USED rails; their
source-intersection equations record exactly the required empty gaps. -/
structure Frame {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (b : ℕ)
    (hroom : 2 * (b + 3) + 10 ≤ a)
    (S : GraphCycle G) (selected : Finset (Fin s)) where
  chosen : Fin 3 ↪ Fin s
  chosen_mem : ∀ i, chosen i ∈ selected
  contact : Grid43Node → GraphPath G
  contact_image : ∀ n, A.drawing.pathImage (contact n) =
    A.drawing.cycleImage (R.circle (rowIndex a b hroom n.1)).cycle ∩
      A.drawing.pathImage (R.rail (chosen n.2))
  contact_vertices : ∀ n, (contact n).vertexSet =
    (R.circle (rowIndex a b hroom n.1)).cycle.vertexSet ∩
      (R.rail (chosen n.2)).vertexSet
  contact_edges : ∀ n, (contact n).edgeSet =
    (R.circle (rowIndex a b hroom n.1)).cycle.edgeSet ∩
      (R.rail (chosen n.2)).edgeSet
  contact_source_vertices : ∀ n, (contact n).vertexSet ⊆ S.vertexSet
  contact_source_edges : ∀ n, (contact n).edgeSet ⊆ S.edgeSet
  segment : Grid43Segment → GraphPath G
  segment_positive : ∀ seg, 0 < (segment seg).length
  segment_start : ∀ seg, (segment seg).start ∈ (contact seg.first).vertexSet
  segment_finish : ∀ seg, (segment seg).finish ∈ (contact seg.last).vertexSet
  segment_inner_avoids_contacts : ∀ seg (j : Fin ((segment seg).length + 1)),
    0 < j.val → j.val < (segment seg).length →
    ∀ n, (segment seg).vertex j ∉ (contact n).vertexSet
  segment_inner_avoids_segments : ∀ seg t, seg ≠ t →
    ∀ j : Fin ((segment seg).length + 1),
      0 < j.val → j.val < (segment seg).length →
      (segment seg).vertex j ∉ (segment t).vertexSet
  segment_edge_disjoint : ∀ seg t, seg ≠ t →
    Disjoint (segment seg).edgeSet (segment t).edgeSet
  contact_segment_edge_disjoint : ∀ n seg,
    Disjoint (contact n).edgeSet (segment seg).edgeSet
  segment_vertices_on_supply : ∀ seg, (segment seg).vertexSet ⊆ match seg with
    | .horizontal r _ => (R.circle (rowIndex a b hroom r)).cycle.vertexSet
    | .vertical _ c => (R.rail (chosen c)).vertexSet
  segment_edges_on_supply : ∀ seg, (segment seg).edgeSet ⊆ match seg with
    | .horizontal r _ => (R.circle (rowIndex a b hroom r)).cycle.edgeSet
    | .vertical _ c => (R.rail (chosen c)).edgeSet
  source_segment_vertices : ∀ seg, S.vertexSet ∩ (segment seg).vertexSet = match seg with
    | .horizontal _ _ => {(segment seg).start, (segment seg).finish}
    | .vertical _ _ => (segment seg).vertexSet
  source_segment_edges : ∀ seg, S.edgeSet ∩ (segment seg).edgeSet = match seg with
    | .horizontal _ _ => ∅
    | .vertical _ _ => (segment seg).edgeSet

section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}

def Frame.vertices (F : Frame R b hroom S selected) : Set G.Vertex :=
  (⋃ n, (F.contact n).vertexSet) ∪ ⋃ seg, (F.segment seg).vertexSet

def Frame.edges (F : Frame R b hroom S selected) : Set G.Edge :=
  (⋃ n, (F.contact n).edgeSet) ∪ ⋃ seg, (F.segment seg).edgeSet

def Frame.exteriorEdges (F : Frame R b hroom S selected) : Set G.Edge :=
  S.edgeSet \ F.edges

/-- Endpoints of the actual remaining edges, not an induced subgraph and not
a vertex set from which all frame contacts have simply been deleted. -/
def Frame.exteriorVertices (F : Frame R b hroom S selected) : Set G.Vertex :=
  {v | ∃ e ∈ F.exteriorEdges, G.IncidentAt e v}

/-- Geometric traces of specified ORIGINAL paths and the unchanged ORIGINAL
exterior edges.  This contains no new cycle and no final rail-count target. -/
structure FrameTraces (F : Frame R b hroom S selected) : Prop where
  segments : ∀ seg, A.drawing.pathImage (F.segment seg) ∩
    R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
      middleTrace R F.chosen b hroom seg
  exterior : A.drawing.graphImage F.exteriorVertices F.exteriorEdges ∩
    R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
      (⋃ j ∈ selected \ chosenSet F.chosen, A.drawing.pathImage (R.rail j)) ∩
        R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega)

/-- Disjointness of the twelve contraction supports follows from the supplied
circle/rail disjointness and the exact contact vertex sets. -/
theorem Frame.contact_disjoint (F : Frame R b hroom S selected)
    (n m : Grid43Node) (hnm : n ≠ m) :
    Disjoint (F.contact n).vertexSet (F.contact m).vertexSet := by
  apply Set.disjoint_left.mpr
  intro v hvn hvm
  rw [F.contact_vertices] at hvn hvm
  by_cases hr : n.1 = m.1
  · have hc : n.2 ≠ m.2 := fun h => hnm (Prod.ext hr h)
    exact Set.disjoint_left.mp (R.rails_disjoint _ _
      (fun h => hc (F.chosen.injective h))) hvn.2 hvm.2
  · exact Set.disjoint_left.mp (R.circle_vertices_disjoint _ _
      (fun h => hr (rowIndex_injective a b hroom h))) hvn.1 hvm.1

theorem Frame.contact_avoids_deep (F : Frame R b hroom S selected) (n : Grid43Node) :
    Disjoint (A.drawing.pathImage (F.contact n))
      (R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega)) := by
  rw [F.contact_image]
  exact Set.disjoint_of_subset_left Set.inter_subset_left
    (work_row_disjoint_deep R b hroom n.1)

private theorem graphImage_mono (d : LocalDrawing G)
    {V W : Set G.Vertex} {E F : Set G.Edge} (hv : V ⊆ W) (he : E ⊆ F) :
    d.graphImage V E ⊆ d.graphImage W F := by
  rintro z (⟨v, hvV, rfl⟩ | hz)
  · exact Or.inl ⟨v, hv hvV, rfl⟩
  · obtain ⟨e, h⟩ := Set.mem_iUnion.mp hz
    obtain ⟨heE, hze⟩ := Set.mem_iUnion.mp h
    exact Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he heE, hze⟩⟩)

/-- Horizontal moves stay on work rows, so their whole image vanishes from
the three-layer deeper open band. -/
theorem Frame.horizontal_trace (F : Frame R b hroom S selected)
    (r : Fin 4) (c : Fin 2) :
    A.drawing.pathImage (F.segment (.horizontal r c)) ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) = ∅ := by
  have hsub := graphImage_mono A.drawing
    (F.segment_vertices_on_supply (.horizontal r c))
    (F.segment_edges_on_supply (.horizontal r c))
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact Set.disjoint_left.mp (work_row_disjoint_deep R b hroom r) (hsub hz.1) hz.2

theorem Frame.terminals_disjoint (F : Frame R b hroom S selected)
    (T : Set G.Vertex)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion) :
    Disjoint T F.vertices := by
  apply Set.disjoint_left.mpr
  intro t ht htF
  apply hTout t ht
  rcases htF with htcontact | htseg
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp htcontact
    have hp : A.drawing.vertexPoint t ∈ A.drawing.pathImage (F.contact n) :=
      Or.inl ⟨t, hn, rfl⟩
    rw [F.contact_image] at hp
    exact R.circles_in_annulus _ hp.1
  · obtain ⟨seg, hs⟩ := Set.mem_iUnion.mp htseg
    have hp : A.drawing.vertexPoint t ∈ A.drawing.pathImage (F.segment seg) :=
      Or.inl ⟨t, hs, rfl⟩
    have hsub := graphImage_mono A.drawing
      (F.segment_vertices_on_supply seg) (F.segment_edges_on_supply seg)
    cases seg with
    | horizontal r c => exact R.circles_in_annulus _ (hsub hp)
    | vertical r c => exact R.rail_in_annulus _ (hsub hp)

/-- The original rail subpath between consecutive contact rows contains the
entire deep rail exactly for the middle row interval; the two side intervals
avoid the deep band.  This is an ordered-contact/Jordan separation obligation. -/
theorem annular_switch_vertical_traces (F : Frame R b hroom S selected)
    (r c : Fin 3) :
    A.drawing.pathImage (F.segment (.vertical r c)) ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
        middleTrace R F.chosen b hroom (.vertical r c) := by
  let P := F.segment (.vertical r c)
  let j := F.chosen c
  let Q := R.rail j
  let C := R.toWeakRailedAnnulus
  let o := C.trimOuterIndex (b+3) (by omega)
  let d := C.trimInnerIndex (b+3) (by omega)
  let l := rowIndex a b hroom r.castSucc
  let u := rowIndex a b hroom r.succ
  let U := C.trimOpen (b+3) (by omega)
  have hv : P.vertexSet ⊆ Q.vertexSet := F.segment_vertices_on_supply (.vertical r c)
  have he : P.edgeSet ⊆ Q.edgeSet := F.segment_edges_on_supply (.vertical r c)
  obtain ⟨x,y,hx,hy,hV,hE⟩ := graphPath_subpath_index_interval P Q hv he
  have hxC : Q.vertex x ∈ (R.circle l).cycle.vertexSet := by
    rw [hx]
    have h := F.segment_start (.vertical r c)
    rw [F.contact_vertices] at h
    exact h.1
  have hyC : Q.vertex y ∈ (R.circle u).cycle.vertexSet := by
    rw [hy]
    have h := F.segment_finish (.vertical r c)
    rw [F.contact_vertices] at h
    exact h.1
  have hl_u : l.val < u.val := by
    fin_cases r <;> simp [l,u,rowIndex] <;> omega
  have hxy := C.contact_indices_lt l u hl_u j x y hxC hyC
  rw [min_eq_left hxy.le,max_eq_right hxy.le] at hV hE
  have hU : ∀ z ∈ U, z ∈ (R.circle o).disk.openDisk ∧ z ∉ (R.circle d).disk.closedDisk :=
    fun _ hz => hz
  have hpre (w : Fin a) (i : Fin (Q.length+1)) (hw : w.val < o.val)
      (hi : Q.vertex i ∈ (R.circle w).cycle.vertexSet) :
      (∀ k : Fin (Q.length+1), k.val ≤ i.val → A.drawing.vertexPoint (Q.vertex k) ∉ U) ∧
      (∀ (k : Fin Q.length) (hk : Q.edge k ∈ A.drawing.localEdges),
        k.val < i.val → Set.range (A.drawing.edgeArc (Q.edge k) hk) ⊆ Uᶜ) := by
    obtain ⟨h1,h2⟩ := C.prefix_before_circle w o hw j i hi
    refine ⟨fun k h hz => h1 k h (combing_openDisk_subset_closedDisk _ (hU _ hz).1), ?_⟩
    intro k hk hi z hz hzU
    exact h2 k hk hi hz (combing_openDisk_subset_closedDisk _ (hU _ hzU).1)
  have hpost (w : Fin a) (i : Fin (Q.length+1)) (hw : d.val < w.val)
      (hi : Q.vertex i ∈ (R.circle w).cycle.vertexSet) :
      (∀ k : Fin (Q.length+1), i.val ≤ k.val → A.drawing.vertexPoint (Q.vertex k) ∉ U) ∧
      (∀ (k : Fin Q.length) (hk : Q.edge k ∈ A.drawing.localEdges),
        i.val ≤ k.val → Set.range (A.drawing.edgeArc (Q.edge k) hk) ⊆ Uᶜ) := by
    obtain ⟨h1,h2⟩ := C.suffix_after_circle d w hw j i hi
    refine ⟨fun k h hz => (hU _ hz).2 (combing_openDisk_subset_closedDisk _ (h1 k h)), ?_⟩
    intro k hk hi z hz hzU
    exact (hU _ hzU).2 (combing_openDisk_subset_closedDisk _ (h2 k hk hi hz))
  change A.drawing.pathImage P ∩ U = if r = 1 then A.drawing.pathImage Q ∩ U else ∅
  by_cases hm : r = 1
  · rw [if_pos hm]
    have h1 : l.val < o.val := by simp [hm,l,o,rowIndex,C,WeakRailedAnnulus.trimOuterIndex]
    have h2 : d.val < u.val := by simp [hm,u,d,rowIndex,C,WeakRailedAnnulus.trimInnerIndex]; omega
    obtain ⟨hVp,hEp⟩ := hpre l x h1 hxC
    obtain ⟨hVs,hEs⟩ := hpost u y h2 hyC
    refine Set.Subset.antisymm (Set.inter_subset_inter (graphImage_mono A.drawing hv he) (fun _ h => h)) ?_
    rintro z ⟨hz,hzU⟩
    refine ⟨?_,hzU⟩
    rcases hz with ⟨v,⟨k,rfl⟩,rfl⟩ | h
    · apply Or.inl
      refine ⟨_, ?_, rfl⟩
      rw [hV]
      refine ⟨k,rfl,?_,?_⟩
      · by_contra! hn
        exact hVp k hn.le hzU
      · by_contra! hn
        exact hVs k hn.le hzU
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
      obtain ⟨⟨k,rfl⟩,hk⟩ := Set.mem_iUnion.mp he
      obtain ⟨hlocal,harc⟩ := Set.mem_iUnion.mp hk
      have hPk : Q.edge k ∈ P.edgeSet := by
        rw [hE]
        refine ⟨k,rfl,?_,?_⟩
        · by_contra! hn
          exact hEp k hlocal hn harc hzU
        · by_contra! hn
          exact hEs k hlocal hn harc hzU
      exact Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
        ⟨hPk,Set.mem_iUnion.mpr ⟨hlocal,harc⟩⟩⟩)
  · rw [if_neg hm]
    have hside : u.val < o.val ∨ d.val < l.val := by
      fin_cases r <;> simp [l,u,o,d,C,rowIndex,WeakRailedAnnulus.trimOuterIndex,
        WeakRailedAnnulus.trimInnerIndex] at hm ⊢ ; omega
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,hzU⟩
    rcases hz with ⟨v,hv,rfl⟩ | h
    · rw [hV] at hv
      obtain ⟨k,rfl,hxk,hky⟩ := hv
      rcases hside with ho|hd
      · exact (hpre u y ho hyC).1 k hky hzU
      · exact (hpost l x hd hxC).1 k hxk hzU
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
      obtain ⟨he,hk⟩ := Set.mem_iUnion.mp he
      obtain ⟨hlocal,harc⟩ := Set.mem_iUnion.mp hk
      rw [hE] at he
      obtain ⟨k,rfl,hxk,hky⟩ := he
      rcases hside with ho|hd
      · exact (hpre u y ho hyC).2 k hlocal hky harc hzU
      · exact (hpost l x hd hxC).2 k hlocal hxk harc hzU

private theorem trace_path_ends (p : GraphPath G) (e : G.Edge) (he : e ∈ p.edgeSet) :
    G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases p.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩

private theorem trace_cycle_ends (p : GraphCycle G) (e : G.Edge) (he : e ∈ p.edgeSet) :
    G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases p.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩

private theorem trace_arc_mem (d : LocalDrawing G) {V : Set G.Vertex} {E : Set G.Edge}
    (e : G.Edge) (he : e ∈ E) (hl : e ∈ d.localEdges) (t : UnitInterval) :
    d.edgeArc e hl t ∈ d.graphImage V E :=
  Or.inr (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, mem_iUnion.mpr ⟨hl, ⟨t,rfl⟩⟩⟩⟩)

private theorem trace_path_closed (d : LocalDrawing G) (p : GraphPath G) :
    IsClosed (d.pathImage p) := by
  apply IsClosed.union
  · exact (Set.finite_range p.vertex).image _ |>.isClosed
  · apply (Set.finite_range p.edge).isClosed_biUnion
    intro e he
    by_cases hl : e ∈ d.localEdges
    · simpa [LocalDrawing.edgeImage, hl] using (isCompact_range (d.arc_continuous e hl)).isClosed
    · simp [LocalDrawing.edgeImage, hl]

private theorem trace_dense_parameters :
    Dense {t : UnitInterval | t.val ∈ Ioo (0 : ℝ) 1} := by
  intro t
  rw [closure_subtype]
  have himg : Subtype.val '' {t : UnitInterval | t.val ∈ Ioo (0 : ℝ) 1} = Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, Ioo_subset_Icc_self hx⟩,hx,rfl⟩
  rw [himg, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact t.property

private theorem trace_deep_subset_open (hfitroom : 2 * (b + 3) + 10 ≤ a) :
    R.toWeakRailedAnnulus.trimOpen (b + 3) (le_trans (by omega) hfitroom) ⊆ A.openRegion := by
  let hfit : 2 * (b + 3) + 2 ≤ a := by omega
  let o := R.toWeakRailedAnnulus.trimOuterIndex (b + 3) hfit
  let i := R.toWeakRailedAnnulus.trimInnerIndex (b + 3) hfit
  let first : Fin a := ⟨0, by omega⟩
  let last : Fin a := ⟨a - 1, by omega⟩
  have ho : first.val < o.val := by
    dsimp [first,o,WeakRailedAnnulus.trimOuterIndex]
    omega
  have hi : i.val < last.val := by
    dsimp [last,i,WeakRailedAnnulus.trimInnerIndex]
    omega
  have h₁ : (R.circle o).disk.closedDisk ⊆ A.outer.closedDisk := by
    rw [← R.outer_boundary first rfl]
    intro x hx
    obtain ⟨u, _, he⟩ := R.nested first o ho hx
    exact ⟨u,he⟩
  have h₂ : A.inner.closedDisk ⊆ (R.circle i).disk.closedDisk := by
    rw [← R.inner_boundary last (by dsimp [last]; omega)]
    intro x hx
    obtain ⟨u, _, he⟩ := R.nested i last hi hx
    exact ⟨u,he⟩
  exact fun _ hx => ⟨JordanDisk.openDisk_subset_of_closedDisk_subset h₁ hx.1,
    fun h => hx.2 (h₂ h)⟩

/-- Point-set subtraction inside the deep band, conditional only on the
explicit vertical-segment equalities. Retained endpoints are handled by the
density of interior arc parameters, rather than by deleting shared vertices. -/
private theorem trace_exterior_from_vertical (F : Frame R b hroom S selected)
    (hstraight : StraightInBand R b (by omega) S selected)
    (hv : ∀ r c : Fin 3, A.drawing.pathImage (F.segment (.vertical r c)) ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
        middleTrace R F.chosen b hroom (.vertical r c)) :
    A.drawing.graphImage F.exteriorVertices F.exteriorEdges ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
        (⋃ j ∈ selected \ chosenSet F.chosen, A.drawing.pathImage (R.rail j)) ∩
          R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) := by
  classical
  let d := A.drawing
  let D := R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega)
  let K := d.graphImage F.vertices F.edges
  let X := d.graphImage F.exteriorVertices F.exteriorEdges
  let C := ⋃ j ∈ selected \ chosenSet F.chosen, d.pathImage (R.rail j)
  have hD : IsOpen D := JordanDisk.openDisk_isOpen _ |>.sdiff (JordanDisk.closedDisk_isClosed _)
  have hC : IsClosed C := isClosed_biUnion_finset fun j _ => trace_path_closed _ _
  have hS (x : Plane) (hDₓ : x ∈ D) :
      x ∈ d.cycleImage S ↔ ∃ j ∈ selected, x ∈ d.pathImage (R.rail j) := by
    have hx := combing_trimOpen_mono R b (b + 3) (by omega) (by omega) (by omega) hDₓ
    constructor
    · intro hxS
      have h : x ∈ d.cycleImage S ∩ R.toWeakRailedAnnulus.trimOpen b (by omega) := ⟨hxS,hx⟩
      rw [hstraight] at h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h.1
      obtain ⟨hjS,hxj⟩ := mem_iUnion.mp hj
      exact ⟨j,hjS,hxj⟩
    · rintro ⟨j,hj,hxj⟩
      have h : x ∈ (⋃ j ∈ selected, d.pathImage (R.rail j)) ∩
          R.toWeakRailedAnnulus.trimOpen b (by omega) :=
        ⟨mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,hxj⟩⟩, hx⟩
      rw [← hstraight] at h
      exact h.1
  have hc (c : Fin 3) : F.chosen c ∈ chosenSet F.chosen :=
    Finset.mem_map.mpr ⟨c,Finset.mem_univ _,rfl⟩
  have hpK (seg : Grid43Segment) : d.pathImage (F.segment seg) ⊆ K :=
    graphImage_mono _ (fun _ h => Or.inr (mem_iUnion.mpr ⟨seg,h⟩))
      (fun _ h => Or.inr (mem_iUnion.mpr ⟨seg,h⟩))
  have hK (x : Plane) (hx : x ∈ D) :
      x ∈ K ↔ ∃ c : Fin 3, x ∈ d.pathImage (R.rail (F.chosen c)) := by
    have hsplit : x ∈ K →
        (∃ n, x ∈ d.pathImage (F.contact n)) ∨
        (∃ seg, x ∈ d.pathImage (F.segment seg)) := by
      intro h
      rcases h with ⟨v, hv, rfl⟩ | h
      · rcases hv with hv | hv
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hv
          exact Or.inl ⟨n,Or.inl ⟨v,hn,rfl⟩⟩
        · obtain ⟨seg, hs⟩ := mem_iUnion.mp hv
          exact Or.inr ⟨seg,Or.inl ⟨v,hs,rfl⟩⟩
      · obtain ⟨e,he⟩ := mem_iUnion.mp h
        obtain ⟨he,hx⟩ := mem_iUnion.mp he
        rcases he with he | he
        · obtain ⟨n,hn⟩ := mem_iUnion.mp he
          exact Or.inl ⟨n,Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hn,hx⟩⟩)⟩
        · obtain ⟨seg,hs⟩ := mem_iUnion.mp he
          exact Or.inr ⟨seg,Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hs,hx⟩⟩)⟩
    constructor
    · intro hxK
      rcases hsplit hxK with ⟨n,hn⟩ | ⟨seg,hs⟩
      · exact (Set.disjoint_left.mp (F.contact_avoids_deep n) hn hx).elim
      · cases seg with
        | horizontal r c =>
          have h : x ∈ d.pathImage (F.segment (.horizontal r c)) ∩ D := ⟨hs,hx⟩
          rw [F.horizontal_trace] at h
          exact h.elim
        | vertical r c =>
          have h : x ∈ d.pathImage (F.segment (.vertical r c)) ∩ D := ⟨hs,hx⟩
          rw [hv] at h
          by_cases hr : r = 1
          · exact ⟨c,(show x ∈ d.pathImage (R.rail (F.chosen c)) ∩ D from by
              simpa only [middleTrace, if_pos hr] using h).1⟩
          · simp [middleTrace, hr] at h
    · rintro ⟨c,hxC⟩
      apply hpK (.vertical 1 c)
      have h : x ∈ d.pathImage (F.segment (.vertical 1 c)) ∩ D := by
        rw [hv]
        simpa [middleTrace] using
          (show x ∈ d.pathImage (R.rail (F.chosen c)) ∩ D from ⟨hxC,hx⟩)
      exact h.1
  have hendsK (e : G.Edge) (he : e ∈ F.edges) :
      G.src e ∈ F.vertices ∧ G.dst e ∈ F.vertices := by
    rcases he with he | he
    · obtain ⟨n,hn⟩ := mem_iUnion.mp he
      obtain ⟨h₁,h₂⟩ := trace_path_ends _ _ hn
      exact ⟨Or.inl (mem_iUnion.mpr ⟨n,h₁⟩),Or.inl (mem_iUnion.mpr ⟨n,h₂⟩)⟩
    · obtain ⟨seg,hs⟩ := mem_iUnion.mp he
      obtain ⟨h₁,h₂⟩ := trace_path_ends _ _ hs
      exact ⟨Or.inr (mem_iUnion.mpr ⟨seg,h₁⟩),Or.inr (mem_iUnion.mpr ⟨seg,h₂⟩)⟩
  have hXK : X ∩ K = d.vertexPoint '' (F.exteriorVertices ∩ F.vertices) :=
    drawing_graphImage_inter_of_edge_disjoint d _ _ _ _
      (Set.disjoint_left.mpr fun _ he hk => he.2 hk)
      (fun e he => ⟨⟨e,he,Or.inl rfl⟩,⟨e,he,Or.inr rfl⟩⟩) hendsK
  have hrails (j k : Fin s) (hne : j ≠ k) :
      Disjoint (d.pathImage (R.rail j)) (d.pathImage (R.rail k)) := by
    have hv := R.rails_disjoint j k hne
    have he : Disjoint (R.rail j).edgeSet (R.rail k).edgeSet :=
      Set.disjoint_left.mpr fun e hej hek =>
        Set.disjoint_left.mp hv (trace_path_ends _ _ hej).1 (trace_path_ends _ _ hek).1
    rw [Set.disjoint_iff_inter_eq_empty]
    change d.graphImage _ _ ∩ d.graphImage _ _ = ∅
    rw [drawing_graphImage_inter_of_edge_disjoint d _ _ _ _ he
      (trace_path_ends _) (trace_path_ends _), Set.disjoint_iff_inter_eq_empty.mp hv, image_empty]
  have hCX (x : Plane) (hx : x ∈ D) (hXC : x ∈ X) (hnv : ∀ v, x ≠ d.vertexPoint v) :
      x ∈ C := by
    have hXS : X ⊆ d.cycleImage S := graphImage_mono d
      (fun _ ⟨e,he,hi⟩ => by
        rcases hi with h | h
        · exact h ▸ (trace_cycle_ends S e he.1).1
        · exact h ▸ (trace_cycle_ends S e he.1).2)
      (fun _ he => he.1)
    obtain ⟨j,hj,hxj⟩ := (hS x hx).1 (hXS hXC)
    have hj' : j ∉ chosenSet F.chosen := by
      intro h
      obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp h
      have hh : x ∈ X ∩ K := ⟨hXC,(hK x hx).2 ⟨c,hxj⟩⟩
      rw [hXK] at hh
      obtain ⟨v,_,he⟩ := hh
      exact hnv v he.symm
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_sdiff.mpr ⟨hj,hj'⟩,hxj⟩⟩
  have harc (e : G.Edge) (he : e ∈ F.exteriorEdges) (hl : e ∈ d.localEdges)
      (t : UnitInterval) (ht : d.edgeArc e hl t ∈ D) :
      d.edgeArc e hl t ∈ C := by
    by_contra hn
    let U := (d.edgeArc e hl) ⁻¹' (D \ C)
    have hu : IsOpen U := (hD.sdiff hC).preimage (d.arc_continuous e hl)
    obtain ⟨u,huU,huI⟩ := trace_dense_parameters.inter_open_nonempty U hu ⟨t,ht,hn⟩
    have h₀ : u ≠ intervalZero := fun h => by
      have hh := (show u.val ∈ Ioo (0 : ℝ) 1 from huI).1
      rw [h] at hh
      exact (lt_irrefl (0 : ℝ)) hh
    have h₁ : u ≠ intervalOne := fun h => by
      have hh := (show u.val ∈ Ioo (0 : ℝ) 1 from huI).2
      rw [h] at hh
      exact (lt_irrefl (1 : ℝ)) hh
    exact huU.2 (hCX _ huU.1 (trace_arc_mem d e he hl u)
      (d.arc_avoids_vertices e hl u h₀ h₁))
  ext x
  constructor
  · rintro ⟨hX,hx⟩
    refine ⟨?_,hx⟩
    rcases hX with ⟨v, ⟨e,he,hi⟩,rfl⟩ | hX
    · have hl := A.interior_complete v (trace_deep_subset_open hroom hx) e hi
      rcases hi with h | h
      · have heq := (d.arc_start e hl).trans (congrArg d.vertexPoint h)
        rw [← heq] at hx ⊢
        exact harc e he hl _ hx
      · have heq := (d.arc_end e hl).trans (congrArg d.vertexPoint h)
        rw [← heq] at hx ⊢
        exact harc e he hl _ hx
    · obtain ⟨e,he⟩ := mem_iUnion.mp hX
      have hxE : ∃ (_ : e ∈ F.exteriorEdges), x ∈ d.edgeImage e := mem_iUnion.mp he
      obtain ⟨heE,h'⟩ := hxE
      obtain ⟨hl,hlIm⟩ := mem_iUnion.mp h'
      obtain ⟨t,rfl⟩ := hlIm
      exact harc e heE hl _ hx
  · rintro ⟨hC,hx⟩
    refine ⟨?_,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hC
    obtain ⟨hj,hxj⟩ := mem_iUnion.mp hj
    have hj' := Finset.mem_sdiff.mp hj
    have hnK : x ∉ K := by
      intro h
      obtain ⟨c,hxc⟩ := (hK x hx).1 h
      exact Set.disjoint_left.mp (hrails j (F.chosen c) (fun he => hj'.2 (he ▸ hc c))) hxj hxc
    rcases (hS x hx).2 ⟨j,hj'.1,hxj⟩ with ⟨v,⟨i,rfl⟩,rfl⟩ | hxS
    · let e := S.edge i
      have he : e ∈ S.edgeSet := ⟨i,rfl⟩
      have hi : G.IncidentAt e (S.vertex i) :=
        (S.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      have hn : e ∉ F.edges := by
        intro hE
        apply hnK
        have h := hendsK e hE
        rcases hi with hh | hh
        · exact Or.inl ⟨_,hh ▸ h.1,rfl⟩
        · exact Or.inl ⟨_,hh ▸ h.2,rfl⟩
      exact Or.inl ⟨_,⟨e,⟨he,hn⟩,hi⟩,rfl⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hxS
      obtain ⟨he,heIm⟩ := mem_iUnion.mp he
      have hn : e ∉ F.edges := fun h =>
        hnK (Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨h,heIm⟩⟩))
      exact Or.inr (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨⟨he,hn⟩,heIm⟩⟩)

/-- After deleting the specified original frame edges, exactly the other
selected rails remain in the deep band.  The endpoint vertex set is explicit. -/
theorem annular_switch_exterior_trace (F : Frame R b hroom S selected)
    (hstraight : StraightInBand R b (by omega) S selected) :
    A.drawing.graphImage F.exteriorVertices F.exteriorEdges ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
        (⋃ j ∈ selected \ chosenSet F.chosen, A.drawing.pathImage (R.rail j)) ∩
          R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) := by
  exact trace_exterior_from_vertical F hstraight (annular_switch_vertical_traces F)

/-- Actual trace assembly: horizontal paths are already excluded by the
proved row calculation; vertical coverage and exterior support are separate. -/
theorem annular_switch_frame_traces (F : Frame R b hroom S selected)
    (hstraight : StraightInBand R b (by omega) S selected) : FrameTraces F := by
  refine ⟨?_, annular_switch_exterior_trace F hstraight⟩
  intro seg
  cases seg with
  | horizontal r c => exact F.horizontal_trace r c
  | vertical r c => exact annular_switch_vertical_traces F r c

end

end Q23.Repair.CombingSwitch
#print axioms Q23.Repair.CombingSwitch.trace_exterior_from_vertical
