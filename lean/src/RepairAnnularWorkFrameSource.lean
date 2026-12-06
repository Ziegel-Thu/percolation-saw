import RepairAnnularWorkFrameVertical
import RepairDrawingPathInclusion

open Set
namespace Q23.Repair.CombingSwitch
section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s) (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)

private theorem work_graphImage_mono (d : LocalDrawing G)
    {V W : Set G.Vertex} {E F : Set G.Edge} (hv : V ⊆ W) (he : E ⊆ F) :
    d.graphImage V E ⊆ d.graphImage W F := by
  rintro z (⟨v,h,rfl⟩ | hz)
  · exact Or.inl ⟨v,hv h,rfl⟩
  · obtain ⟨e,hh⟩ := mem_iUnion.mp hz
    obtain ⟨h,hz⟩ := mem_iUnion.mp hh
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he h,hz⟩⟩)

private theorem work_vert_cycle (d : LocalDrawing G) (S : GraphCycle G) (v : G.Vertex) :
    d.vertexPoint v ∈ d.cycleImage S ↔ v ∈ S.vertexSet := by
  constructor
  · rintro (⟨w,hw,he⟩|h)
    · exact (d.vertex_injective he) ▸ hw
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨hs,he⟩ := mem_iUnion.mp he
      obtain ⟨hl,he⟩ := mem_iUnion.mp he
      obtain ⟨t,ht⟩ := he
      have hend : t = intervalZero ∨ t = intervalOne := by
        by_contra! hn
        exact d.arc_avoids_vertices e hl t hn.1 hn.2 v ht
      have ends : G.src e ∈ S.vertexSet ∧ G.dst e ∈ S.vertexSet := by
        obtain ⟨i,rfl⟩ := hs
        rcases S.incidence i with h | h <;> exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
      rcases hend with rfl | rfl
      · exact (d.vertex_injective ((d.arc_start e hl).symm.trans ht)) ▸ ends.1
      · exact (d.vertex_injective ((d.arc_end e hl).symm.trans ht)) ▸ ends.2
  · exact fun h => Or.inl ⟨v,h,rfl⟩

private noncomputable def work_mid : UnitInterval := ⟨1/2,by norm_num⟩
private theorem work_mid_neq_zero : work_mid ≠ intervalZero := by
  intro h
  have eq := congrArg Subtype.val h
  norm_num [work_mid,intervalZero] at eq
private theorem work_mid_neq_one : work_mid ≠ intervalOne := by
  intro h
  have eq := congrArg Subtype.val h
  norm_num [work_mid,intervalOne] at eq

private theorem work_edge_mid (d : LocalDrawing G) {E : Set G.Edge} {V : Set G.Vertex}
    (e : G.Edge) (he : e ∈ d.localEdges) :
    d.edgeArc e he work_mid ∈ d.graphImage V E ↔ e ∈ E := by
  constructor
  · rintro (⟨v,_,hx⟩|h)
    · exact (d.arc_avoids_vertices e he _ work_mid_neq_zero work_mid_neq_one v hx.symm).elim
    · obtain ⟨f,hf⟩ := mem_iUnion.mp h
      obtain ⟨hE,hf⟩ := mem_iUnion.mp hf
      obtain ⟨hl,hf⟩ := mem_iUnion.mp hf
      obtain ⟨t,hx⟩ := hf
      by_cases same : e = f
      · exact same.symm ▸ hE
      · exact ((d.arcs_intersect_at_ends e f he hl same _ _ hx.symm).1.elim
          work_mid_neq_zero work_mid_neq_one).elim
  · intro h
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨he,work_mid,rfl⟩⟩⟩)

private theorem work_vertical_image_inside {chosen : Fin 3 ↪ Fin s}
    (V : WorkVerticalGaps R b hroom chosen) (r c : Fin 3) :
    A.drawing.pathImage (V.path r c) ⊆ R.toWeakRailedAnnulus.trimOpen b (by omega) := by
  let J := R.toWeakRailedAnnulus
  let o := J.trimOuterIndex b (by omega)
  let t := J.trimInnerIndex b (by omega)
  let l := rowIndex a b hroom r.castSucc
  let u := rowIndex a b hroom r.succ
  let P := V.path r c
  let Q := R.rail (chosen c)
  obtain ⟨i,j,hi,hj,hV,hE⟩ := graphPath_subpath_index_interval P Q (V.vertices r c) (V.edges r c)
  have ri : Q.vertex i ∈ (R.circle l).cycle.vertexSet := by
    rw [hi]
    exact (workContact_vertexSet R b hroom chosen _ ▸ V.start r c).1
  have rj : Q.vertex j ∈ (R.circle u).cycle.vertexSet := by
    rw [hj]
    exact (workContact_vertexSet R b hroom chosen _ ▸ V.finish r c).1
  have ij := J.contact_indices_lt _ _ (workRow_strictMono b hroom (show r.castSucc < r.succ by
    change r.val < r.val+1; omega)) (chosen c) i j ri rj
  rw [min_eq_left ij.le,max_eq_right ij.le] at hV hE
  have H₁ : o.val < l.val := by
    fin_cases r <;> simp [o,l,J,WeakRailedAnnulus.trimOuterIndex,rowIndex] <;> omega
  have H₂ : u.val < t.val := by
    fin_cases r <;> simp [u,t,J,WeakRailedAnnulus.trimInnerIndex,rowIndex] <;> omega
  obtain ⟨passV,passE⟩ := J.suffix_after_circle o l H₁ (chosen c) i ri
  obtain ⟨beforeV,beforeE⟩ := J.prefix_before_circle u t H₂ (chosen c) j rj
  rintro z (⟨v,h,rfl⟩|h)
  · rw [hV] at h
    obtain ⟨k,rfl,h₁,h₂⟩ := h
    exact ⟨passV k h₁,beforeV k h₂⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp h
    obtain ⟨hp,he⟩ := mem_iUnion.mp he
    obtain ⟨hl,he⟩ := mem_iUnion.mp he
    rw [hE] at hp
    obtain ⟨k,rfl,h₁,h₂⟩ := hp
    exact ⟨passE k hl h₁ he,beforeE k hl h₂ he⟩

/-- Exact source-cycle incidence is read from the whole straight-band
point-set equality, using original vertex labels and edge-interior points. -/
theorem actual_work_source_support (S : GraphCycle G) (selected : Finset (Fin s))
    (hs : StraightInBand R b (by omega) S selected)
    (H : WorkHorizontalGaps R b hroom selected)
    (V : WorkVerticalGaps R b hroom H.chosen) :
    WorkSourceSupport R b hroom S H V := by
  classical
  let U := R.toWeakRailedAnnulus.trimOpen b (by omega)
  let D := A.drawing
  have forward (z : Plane) (hz : z ∈ U) (hS : z ∈ D.cycleImage S) :
      ∃ j ∈ selected, z ∈ D.pathImage (R.rail j) := by
    have hh : z ∈ D.cycleImage S ∩ U := ⟨hS,hz⟩
    rw [hs] at hh
    obtain ⟨j,h⟩ := mem_iUnion.mp hh.1
    obtain ⟨hj,hz⟩ := mem_iUnion.mp h
    exact ⟨j,hj,hz⟩
  have backward (z : Plane) (hz : z ∈ U) {j : Fin s} (hj : j ∈ selected)
      (h : z ∈ D.pathImage (R.rail j)) : z ∈ D.cycleImage S := by
    have hh : z ∈ (⋃ j ∈ selected, D.pathImage (R.rail j)) ∩ U :=
      ⟨mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,h⟩⟩,hz⟩
    rw [← hs] at hh
    exact hh.1
  have subset_ground (P : GraphPath G) {j : Fin s}
      (hj : j ∈ selected) (inside : D.pathImage P ⊆ U)
      (hV : P.vertexSet ⊆ (R.rail j).vertexSet) (hE : P.edgeSet ⊆ (R.rail j).edgeSet) :
      P.vertexSet ⊆ S.vertexSet ∧ P.edgeSet ⊆ S.edgeSet := by
    constructor
    · intro v hv
      have ha : D.vertexPoint v ∈ D.pathImage P := Or.inl ⟨v,hv,rfl⟩
      exact (work_vert_cycle D S v).mp (backward _ (inside ha) hj
        (Or.inl ⟨v,hV hv,rfl⟩))
    · intro e he
      have hl := R.rail_edges_local j (hE he)
      have hmid : D.edgeArc e hl work_mid ∈ D.pathImage P := (work_edge_mid D e hl).mpr he
      exact (work_edge_mid D e hl).mp (backward _ (inside hmid) hj
        ((work_edge_mid D e hl).mpr (hE he)))
  have contact_ground (n : Grid43Node) :
      (workContact R b hroom H.chosen n).vertexSet ⊆ S.vertexSet ∧
        (workContact R b hroom H.chosen n).edgeSet ⊆ S.edgeSet := by
    apply subset_ground _ (H.used n.2)
    · rw [workContact_pathImage]
      exact inter_subset_left.trans (work_row_inside_current R b hroom n.1)
    · rw [workContact_vertexSet]
      exact inter_subset_right
    · rw [workContact_edgeSet]
      exact inter_subset_right
  have vertical_ground (r c : Fin 3) : (V.path r c).vertexSet ⊆ S.vertexSet ∧
      (V.path r c).edgeSet ⊆ S.edgeSet :=
    subset_ground _ (H.used c) (work_vertical_image_inside R b hroom V r c)
      (V.vertices r c) (V.edges r c)
  have horizontal_inside (r : Fin 4) (c : Fin 2) : D.pathImage (H.path r c) ⊆ U :=
    (work_graphImage_mono _ (H.vertices r c) (H.edges r c)).trans (work_row_inside_current R b hroom r)
  refine ⟨fun n => (contact_ground n).1,fun n => (contact_ground n).2,?_,?_,
    fun r c => (vertical_ground r c).1,fun r c => (vertical_ground r c).2⟩
  · intro r c
    ext v
    constructor
    · rintro ⟨hs,⟨i,rfl⟩⟩
      by_cases h₁ : i.val = 0
      · have hi : i = 0 := Fin.ext h₁
        exact Or.inl (congrArg (H.path r c).vertex hi)
      by_cases h₂ : i.val = (H.path r c).length
      · have hi : i = Fin.last _ := Fin.ext h₂
        exact Or.inr (congrArg (H.path r c).vertex hi)
      obtain ⟨j,hj,hp⟩ := forward _ (horizontal_inside r c
        (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)) ((work_vert_cycle D S _).mpr hs)
      exact (H.clear r c _ ⟨i,by omega,by have := i.isLt; omega,rfl⟩ j hj
        ((D.vertex_mem_pathImage_iff _ _).mp hp)).elim
    · rintro (rfl|rfl)
      · exact ⟨(contact_ground _).1 (H.start r c),⟨0,rfl⟩⟩
      · exact ⟨(contact_ground _).1 (H.finish r c),⟨Fin.last _,rfl⟩⟩
  · intro r c
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨hs,he⟩
    have hl := (R.circle (rowIndex a b hroom r)).edges_local (H.edges r c he)
    have hz := horizontal_inside r c ((work_edge_mid D e hl).mpr he)
    obtain ⟨j,hj,hp⟩ := forward _ hz ((work_edge_mid D e hl).mpr hs)
    exact Set.disjoint_left.mp (H.edge_clear r c j hj) he ((work_edge_mid D e hl).mp hp)

end
end Q23.Repair.CombingSwitch
#print axioms Q23.Repair.CombingSwitch.actual_work_source_support
