import RepairDrawnPathArc
import RepairDiskTopology
import RepairDrawingIntersection

open Set
namespace Q23.Repair

private theorem GraphPath.edge_ends_mem_clip {G : FiniteMultigraph}
    (p : GraphPath G) {e : G.Edge} (he : e ∈ p.edgeSet) :
    G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases p.incidence i with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨⟨i.castSucc,ha.symm⟩,⟨i.succ,hb.symm⟩⟩
  · exact ⟨⟨i.succ,ha.symm⟩,⟨i.castSucc,hb.symm⟩⟩

theorem LocalDrawing.pathImage_eq_singleton_of_length_zero {G : FiniteMultigraph}
    (d : LocalDrawing G) (p : GraphPath G) (h : p.length = 0) :
    d.pathImage p = {d.vertexPoint p.start} := by
  ext z
  constructor
  · rintro ((⟨v,⟨j,rfl⟩,rfl⟩)|hz)
    · have he : j = 0 := Fin.ext (by have hj := j.isLt; simp [h] at hj; omega)
      subst j
      exact mem_singleton _
    · obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨⟨i,_⟩,_⟩ := mem_iUnion.mp he
      exact False.elim (by have hi := i.isLt; omega)
  · rintro hz
    exact Or.inl ⟨p.start,⟨0,rfl⟩,(mem_singleton_iff.mp hz).symm⟩

theorem LocalDrawing.pathImage_isClosed {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) (hl : p.edgeSet ⊆ d.localEdges) : IsClosed (d.pathImage p) := by
  by_cases hp : 0 < p.length
  · obtain ⟨f,_,himg⟩ := d.drawn_path_arc p hp hl
    rw [← himg]
    exact (isCompact_range f.continuous).isClosed
  · rw [d.pathImage_eq_singleton_of_length_zero p (by omega)]
    exact isClosed_singleton

theorem PathLinkage.pathImage_disjoint {G : FiniteMultigraph} (L : PathLinkage G)
    (d : LocalDrawing G) {i j : Fin L.count} (hij : i ≠ j) :
    Disjoint (d.pathImage (L.path i)) (d.pathImage (L.path j)) := by
  have hv := L.disjoint_vertices i j hij
  have he : Disjoint (L.path i).edgeSet (L.path j).edgeSet := by
    apply disjoint_left.mpr
    intro e hi hj
    exact disjoint_left.mp hv ((L.path i).edge_ends_mem_clip hi).1 ((L.path j).edge_ends_mem_clip hj).1
  rw [disjoint_iff_inter_eq_empty, LocalDrawing.pathImage, LocalDrawing.pathImage,
    drawing_graphImage_inter_of_edge_disjoint d _ _ _ _ he
      (fun _ h => (L.path i).edge_ends_mem_clip h) (fun _ h => (L.path j).edge_ends_mem_clip h),
    disjoint_iff_inter_eq_empty.mp hv, image_empty]

/-- Every actual connected disk segment belongs to one linkage path. The
full finite family is used, preventing any implicit path-switching. -/
theorem PathLinkage.diskSegment_of_single_path {G : FiniteMultigraph} (L : PathLinkage G)
    (d : LocalDrawing G) (D : JordanDisk) (hl : ∀ e : G.Edge, e ∈ d.localEdges)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image d) D) :
    ∃ i a, a ∈ d.pathImage (L.path i) ∩ D.closedDisk ∧
      W = connectedComponentIn (d.pathImage (L.path i) ∩ D.closedDisk) a := by
  obtain ⟨a,ha,rfl⟩ := hW
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha.1
  let A := d.pathImage (L.path i)
  let R : Set Plane := ⋃ j : {j : Fin L.count // j ≠ i}, d.pathImage (L.path j.val)
  let U := L.image d ∩ D.closedDisk
  let W := connectedComponentIn U a
  have hA : IsClosed A := d.pathImage_isClosed _ (fun e _ => hl e)
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun _ => d.pathImage_isClosed _ (fun e _ => hl e))
  have hd : Disjoint A R := by
    apply disjoint_left.mpr
    intro z hz hzR
    obtain ⟨j,hj⟩ := mem_iUnion.mp hzR
    exact disjoint_left.mp (L.pathImage_disjoint d (Ne.symm j.property)) hz hj
  have hs : W ⊆ A ∪ R := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (connectedComponentIn_subset U a hz).1
    by_cases h : j = i
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  have haW : a ∈ W := mem_connectedComponentIn ha
  have hWA : W ⊆ A := by
    intro z hz
    by_contra hn
    have hRz := (hs hz).resolve_left hn
    obtain ⟨_,_,hx⟩ := (isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn)
      A R hA hR hs ⟨a,haW,hi⟩ ⟨z,hz,hRz⟩
    exact disjoint_left.mp hd hx.1 hx.2
  have hsub : A ∩ D.closedDisk ⊆ U := fun _ h => ⟨mem_iUnion.mpr ⟨i,h.1⟩,h.2⟩
  refine ⟨i,a,⟨hi,ha.2⟩,?_⟩
  change W = connectedComponentIn (A ∩ D.closedDisk) a
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn haW
      (fun z hz => ⟨hWA hz,(connectedComponentIn_subset U a hz).2⟩)
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨hi,ha.2⟩) ((connectedComponentIn_subset _ a).trans hsub)

private theorem connectedComponentIn_isClosed_of_closed {S : Set Plane} (hS : IsClosed S)
    {x : Plane} (hx : x ∈ S) : IsClosed (connectedComponentIn S x) := by
  rw [connectedComponentIn_eq_image hx]
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

/-- Exact interval representation of the actual segment, permitting a
singleton boundary touch. No reduced-linkage assumption is used. -/
theorem PathLinkage.diskSegment_as_closed_parameter_interval {G : FiniteMultigraph}
    (L : PathLinkage G) (d : LocalDrawing G) (D : JordanDisk)
    (hl : ∀ e : G.Edge, e ∈ d.localEdges)
    (hends : ∀ i, d.vertexPoint (L.path i).start ∉ D.closedDisk ∧
      d.vertexPoint (L.path i).finish ∉ D.closedDisk)
    {W : Set Plane} (hW : W ∈ diskSegments (L.image d) D) :
    ∃ i, ∃ f : Path (d.vertexPoint (L.path i).start) (d.vertexPoint (L.path i).finish),
      Function.Injective f ∧ range f = d.pathImage (L.path i) ∧
      ∃ a b : UnitInterval, a ≤ b ∧ W = f '' Icc a b ∧
        ∃ z ∈ range f ∩ D.closedDisk, W = connectedComponentIn (range f ∩ D.closedDisk) z := by
  obtain ⟨i,z,hz,rfl⟩ := L.diskSegment_of_single_path d D hl hW
  let p := L.path i
  let S := d.pathImage p ∩ D.closedDisk
  let W := connectedComponentIn S z
  have hp : 0 < p.length := by
    by_contra hn
    have he := d.pathImage_eq_singleton_of_length_zero p (by omega)
    have h : z ∈ d.pathImage p := hz.1
    rw [he,mem_singleton_iff] at h
    exact (hends i).1 (h ▸ hz.2)
  obtain ⟨f,hf,hr⟩ := d.drawn_path_arc p hp (fun e _ => hl e)
  have hS : IsClosed S := (d.pathImage_isClosed p (fun e _ => hl e)).inter D.closedDisk_isClosed
  have hC : IsClosed W := connectedComponentIn_isClosed_of_closed hS hz
  have hsub : W ⊆ range f := fun _ h => hr.symm ▸ (connectedComponentIn_subset S z h).1
  have hconn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hz
  let A := f ⁻¹' W
  have haC : IsConnected A := hconn.preimage_of_isClosedMap hf f.continuous.isClosedMap hsub
  have haK : IsCompact A := (hC.preimage f.continuous).isCompact
  let v : UnitInterval → ℝ := Subtype.val
  have hReal : v '' A = Icc (sInf (v '' A)) (sSup (v '' A)) :=
    eq_Icc_of_connected_compact (haC.image v continuous_subtype_val.continuousOn)
      (haK.image continuous_subtype_val)
  obtain ⟨t,ht⟩ := haC.nonempty
  have htR : v t ∈ Icc (sInf (v '' A)) (sSup (v '' A)) := hReal ▸ ⟨t,ht,rfl⟩
  have hle := htR.1.trans htR.2
  have haR := left_mem_Icc.mpr hle
  rw [← hReal] at haR
  obtain ⟨a,ha,hea⟩ := haR
  have hbR := right_mem_Icc.mpr hle
  rw [← hReal] at hbR
  obtain ⟨b,hb,heb⟩ := hbR
  refine ⟨i,f,hf,hr,a,b,?_,?_,z,?_,?_⟩
  · change v a ≤ v b
    rwa [hea,heb]
  · change W = f '' Icc a b
    have hA : A = Icc a b := by
      ext t
      change t ∈ A ↔ v a ≤ v t ∧ v t ≤ v b
      rw [hea,heb,← Set.mem_Icc,hReal.symm]
      exact ⟨fun h => ⟨t,h,rfl⟩,fun ⟨u,hu,he⟩ => (Subtype.ext he : u = t) ▸ hu⟩
    rw [← hA]
    exact (image_preimage_eq_of_subset hsub).symm
  · rwa [hr]
  · rw [hr]

/-- The closed clipping interval really starts and ends on the boundary,
even for a singleton tangency. An interior endpoint could be extended a
short distance on the original path while staying in the same component. -/
theorem path_interval_component_endpoints_on_boundary
    {x y : Plane} (f : Path x y) (hf : Function.Injective f)
    (D : JordanDisk) (hx : x ∉ D.closedDisk) (hy : y ∉ D.closedDisk)
    {z : Plane} (hz : z ∈ range f ∩ D.closedDisk)
    {a b : UnitInterval} (hab : a ≤ b)
    (h : connectedComponentIn (range f ∩ D.closedDisk) z = f '' Icc a b) :
    f a ∈ D.boundary ∧ f b ∈ D.boundary := by
  let S := range f ∩ D.closedDisk
  let W := connectedComponentIn S z
  have ha : f a ∈ W := by
    change f a ∈ connectedComponentIn (range f ∩ D.closedDisk) z
    rw [h]; exact ⟨a,left_mem_Icc.mpr hab,rfl⟩
  have hb : f b ∈ W := by
    change f b ∈ connectedComponentIn (range f ∩ D.closedDisk) z
    rw [h]; exact ⟨b,right_mem_Icc.mpr hab,rfl⟩
  have haD := (connectedComponentIn_subset S z ha).2
  have hbD := (connectedComponentIn_subset S z hb).2
  have hzero : (0 : ℝ) < a.val := by
    by_contra! hn
    have he : a = 0 := Subtype.ext (le_antisymm hn a.property.1)
    exact hx (f.source ▸ he ▸ haD)
  have hone : b.val < (1 : ℝ) := by
    by_contra! hn
    have he : b = 1 := Subtype.ext (le_antisymm b.property.2 hn)
    exact hy (f.target ▸ he ▸ hbD)
  let proj := Set.projIcc (0 : ℝ) 1 (by norm_num)
  let g := f ∘ proj
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have g_eq (u : UnitInterval) : g u.val = f u := by
    change f (Set.projIcc _ _ _ u.val) = f u
    rw [Set.projIcc_of_mem _ u.property]
  have hIn : IsOpen (g ⁻¹' D.openDisk) := D.openDisk_isOpen.preimage hg
  have intoClosed {q : Plane} (hq : q ∈ D.openDisk) : q ∈ D.closedDisk := by
    obtain ⟨t,_,rfl⟩ := hq
    exact ⟨t,rfl⟩
  have extend {u v : UnitInterval} (huv : u ≤ v) (hsub : ∀ t ∈ Icc u v, f t ∈ D.closedDisk)
      {t₀ : UnitInterval} (ht₀ : t₀ ∈ Icc u v) (htW : f t₀ ∈ W) :
      Icc u v ⊆ Icc a b := by
    have hS : f '' Icc u v ⊆ S := by
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨⟨t,rfl⟩,hsub t ht⟩
    have hC : IsPreconnected (f '' Icc u v) :=
      isPreconnected_Icc.image _ f.continuous.continuousOn
    have hW := hC.subset_connectedComponentIn ⟨t₀,ht₀,rfl⟩ hS
    rw [← connectedComponentIn_eq htW,h] at hW
    intro q hq
    obtain ⟨r,hr,hrq⟩ := hW (show f q ∈ f '' Icc u v from ⟨q,hq,rfl⟩)
    exact (hf hrq) ▸ hr
  rw [D.boundary_eq_closed_sdiff_open]
  refine ⟨⟨haD,?_⟩,⟨hbD,?_⟩⟩
  · intro hao
    obtain ⟨l,r,⟨hla,har⟩,hN⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hIn.mem_nhds (show a.val ∈ g ⁻¹' D.openDisk by change g a.val ∈ D.openDisk; rwa [g_eq]))
    obtain ⟨s,hls,hsa⟩ := exists_between (show max l 0 < a.val from max_lt hla hzero)
    let u : UnitInterval := ⟨s,⟨(le_max_right l 0).trans hls.le,hsa.le.trans a.property.2⟩⟩
    have hua : u < a := hsa
    have hu := extend hua.le (fun t ht => intoClosed (by
      change s ≤ t.val ∧ t.val ≤ a.val at ht
      have hT := hN (show t.val ∈ Ioo l r from
        ⟨(lt_of_le_of_lt (le_max_left l 0) hls).trans_le ht.1,ht.2.trans_lt har⟩)
      change g t.val ∈ D.openDisk at hT
      rwa [g_eq] at hT)) (right_mem_Icc.mpr hua.le) ha (left_mem_Icc.mpr hua.le)
    exact (not_le_of_gt hua) hu.1
  · intro hbo
    obtain ⟨l,r,⟨hlb,hbr⟩,hN⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hIn.mem_nhds (show b.val ∈ g ⁻¹' D.openDisk by change g b.val ∈ D.openDisk; rwa [g_eq]))
    obtain ⟨s,hbs,hsr⟩ := exists_between (show b.val < min r 1 from lt_min hbr hone)
    let u : UnitInterval := ⟨s,⟨b.property.1.trans hbs.le,hsr.le.trans (min_le_right r 1)⟩⟩
    have hbu : b < u := hbs
    have hu := extend hbu.le (fun t ht => intoClosed (by
      change b.val ≤ t.val ∧ t.val ≤ s at ht
      have hT := hN (show t.val ∈ Ioo l r from
        ⟨hlb.trans_le ht.1,ht.2.trans_lt (hsr.trans_le (min_le_left r 1))⟩)
      change g t.val ∈ D.openDisk at hT
      rwa [g_eq] at hT)) (left_mem_Icc.mpr hbu.le) hb (right_mem_Icc.mpr hbu.le)
    exact (not_le_of_gt hbu) hu.2

#print axioms path_interval_component_endpoints_on_boundary
#print axioms PathLinkage.diskSegment_of_single_path
#print axioms PathLinkage.diskSegment_as_closed_parameter_interval
end Q23.Repair
