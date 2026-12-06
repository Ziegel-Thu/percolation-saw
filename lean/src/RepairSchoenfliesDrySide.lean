import RepairSchoenfliesClosedCrosscut
import RepairDrawingIntersection

open Set
namespace Q23.Repair

private theorem path_avoids_disk_of_one_boundary_contact {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (D : JordanDisk) (hx : x ∉ D.closedDisk)
    (hy : y ∉ D.closedDisk) (hc : (range f ∩ D.boundary).Subsingleton) :
    Disjoint (range f) D.openDisk := by
  let proj := Set.projIcc (0 : ℝ) 1 (by norm_num)
  let g := f ∘ proj
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have hsub (z : Plane) (h : z ∈ D.openDisk) : z ∈ D.closedDisk := by
    obtain ⟨u,_,rfl⟩ := h
    exact ⟨u,rfl⟩
  have hb (z : Plane) (hz : z ∈ D.boundary) : z ∈ D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open] at hz
    exact hz.1
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ht
  have g_eq (u : Q23.Repair.UnitInterval) : g u.val = f u := by
    change f (Set.projIcc _ _ _ u.val) = f u
    rw [Set.projIcc_of_mem _ u.property]
  have g0 : g 0 = x := (g_eq 0).trans f.source
  have g1 : g 1 = y := (g_eq 1).trans f.target
  by_cases h : (range f ∩ D.boundary).Nonempty
  · obtain ⟨b,⟨s,rfl⟩,hs⟩ := h
    have hs0 : (0 : ℝ) < s.val := by
      by_contra! hh
      have he : s = 0 := Subtype.ext (by change s.val = 0; exact le_antisymm hh s.property.1)
      exact hx (f.source ▸ he ▸ hb _ hs)
    have hs1 : s.val < 1 := by
      by_contra! hh
      have he : s = 1 := Subtype.ext (by change s.val = 1; exact le_antisymm s.property.2 hh)
      exact hy (f.target ▸ he ▸ hb _ hs)
    have hav (U : Set ℝ) (hU : U ⊆ Icc 0 1) (hsn : s.val ∉ U) :
        Disjoint (g '' U) D.boundary := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨r,hr,rfl⟩ hrb
      have heq : g r = f s := hc ⟨⟨proj r,rfl⟩,hrb⟩ ⟨⟨s,rfl⟩,hs⟩
      have hh : (⟨r,hU hr⟩ : Q23.Repair.UnitInterval) = s :=
        hf (by simpa only [g_eq ⟨r,hU hr⟩] using heq)
      exact hsn (congrArg Subtype.val hh ▸ hr)
    rcases lt_trichotomy t.val s.val with hl | he | hr
    · have hV : Ico (0:ℝ) s.val ⊆ Icc 0 1 := fun _ hh => ⟨hh.1,hh.2.le.trans s.property.2⟩
      have hconn : IsPreconnected (g '' Ico (0:ℝ) s.val) := isPreconnected_Ico.image g hg.continuousOn
      have havoid := hav _ hV (by simp)
      have hout : ∃ z ∈ g '' Ico (0:ℝ) s.val, z ∉ D.closedDisk := ⟨x,⟨0,⟨le_rfl,hs0⟩,g0⟩,hx⟩
      exact D.connected_avoids_boundary_outside _ hconn havoid hout ⟨t.val,⟨t.property.1,hl⟩,g_eq t⟩
        (hsub _ ht)
    · have heq : t = s := Subtype.ext he
      subst t
      rw [D.boundary_eq_closed_sdiff_open] at hs
      exact hs.2 ht
    · have hV : Ioc s.val (1:ℝ) ⊆ Icc 0 1 := fun _ hh => ⟨s.property.1.trans hh.1.le,hh.2⟩
      have hconn : IsPreconnected (g '' Ioc s.val (1:ℝ)) := isPreconnected_Ioc.image g hg.continuousOn
      have havoid := hav _ hV (by simp)
      have hout : ∃ z ∈ g '' Ioc s.val (1:ℝ), z ∉ D.closedDisk := ⟨y,⟨1,⟨hs1,le_rfl⟩,g1⟩,hy⟩
      exact D.connected_avoids_boundary_outside _ hconn havoid hout ⟨t.val,⟨hr,t.property.2⟩,g_eq t⟩
        (hsub _ ht)
  · have havoid : Disjoint (range f) D.boundary :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)
    have he := D.connected_avoids_boundary_outside _ (isPreconnected_range f.continuous) havoid
      ⟨x,⟨0,f.source⟩,hx⟩
    exact he ⟨t,rfl⟩ (hsub _ ht)

/-- Dry legs avoid the open innermost disk. The level-zero case may touch
its boundary once, but the two resulting arc pieces extend from outside. -/
theorem DryWell.leg_avoids_innermost_openDisk {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    Disjoint (D.drawing.pathImage (W.leg i))
      (W.cycles.circle ⟨0,W.w_positive⟩).disk.openDisk := by
  let k : Fin w := ⟨0,W.w_positive⟩
  let J := W.cycles.circle k
  let p := W.leg i
  have hEnds (z : Plane) (hz : z ∈ D.disk.boundary) : z ∉ J.disk.closedDisk := by
    intro h
    have hh := W.cycles_strictly_inside k h
    rw [D.disk.boundary_eq_closed_sdiff_open] at hz
    exact hz.2 hh
  have hEdges : Disjoint p.edgeSet J.cycle.edgeSet :=
    (W.circle_edges_unused k).symm.mono_left (W.leg_edges_in_spanning i)
  have hVerts : (p.vertexSet ∩ J.cycle.vertexSet).Subsingleton := by
    by_cases h : W.level i = k
    · have hcard := W.top_contact i
      rw [h] at hcard
      obtain ⟨v,hv⟩ := Set.ncard_eq_one.mp hcard
      change p.vertexSet ∩ J.cycle.vertexSet = {v} at hv
      rw [hv]
      exact subsingleton_singleton
    · have hlt : k.val < (W.level i).val := by
        have hn : (W.level i).val ≠ 0 := fun he => h (Fin.ext he)
        change 0 < (W.level i).val
        omega
      have hh := W.no_inner_contact i k hlt
      change p.vertexSet ∩ J.cycle.vertexSet = ∅ at hh
      rw [hh]
      exact subsingleton_empty
  have hGeometric : (D.drawing.pathImage p ∩ J.disk.boundary).Subsingleton := by
    rw [← J.image_eq_boundary,drawing_path_cycle_inter_of_edge_disjoint D.drawing p J.cycle hEdges]
    exact hVerts.image _
  obtain ⟨f,hf,hfimg⟩ := D.drawing.drawn_path_arc p (W.leg_nontrivial i) (W.leg_edges_local i)
  rw [← hfimg] at hGeometric ⊢
  exact path_avoids_disk_of_one_boundary_contact f hf J.disk
    (hEnds _ (W.leg_start_on_boundary i)) (hEnds _ (W.leg_finish_on_boundary i)) hGeometric

/-- Actual dry-well ordinary side is one entire Jordan disk, not an arbitrary
subset of a component. Its boundary uses the corresponding original outer
arc and the actual drawn leg. The inner open disk is in the other component. -/
theorem DryWell.ordinarySide_eq_crosscut_disk {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    ∃ A B : JordanDisk, ∃ outerArc : Set Plane,
      W.ordinarySide i = A.closedDisk ∧
      A.boundary = outerArc ∪ D.drawing.pathImage (W.leg i) ∧ outerArc ⊆ D.disk.boundary ∧
      (W.cycles.circle ⟨0,W.w_positive⟩).disk.openDisk ⊆
        B.closedDisk \ D.drawing.pathImage (W.leg i) ∧
      (∀ x ∈ B.closedDisk \ D.drawing.pathImage (W.leg i),
        connectedComponentIn (D.disk.closedDisk \ D.drawing.pathImage (W.leg i)) x =
          B.closedDisk \ D.drawing.pathImage (W.leg i)) := by
  let k : Fin w := ⟨0,W.w_positive⟩
  let J := W.cycles.circle k
  obtain ⟨S⟩ := D.drawing.exists_drawn_closedCrosscutSides D.disk (W.leg i)
    (W.leg_nontrivial i) (W.leg_edges_local i) (W.leg_start_on_boundary i)
    (W.leg_finish_on_boundary i) (W.leg_interior_inside i)
  have hInner : J.disk.openDisk ⊆ D.disk.closedDisk \ D.drawing.pathImage (W.leg i) := by
    intro x hx
    exact ⟨by
      have hc : x ∈ J.disk.closedDisk := by
        obtain ⟨v,hv,rfl⟩ := hx
        exact ⟨v,rfl⟩
      obtain ⟨u,hu,hux⟩ := W.cycles_strictly_inside k hc
      exact ⟨u,hux⟩,
      fun he => Set.disjoint_left.mp (W.leg_avoids_innermost_openDisk i) he hx⟩
  rcases S.awaySide_eq_either J.disk.openDisk_isConnected hInner with ⟨hfirst,hside⟩ | ⟨hsecond,hside⟩
  · exact ⟨S.second,S.first,S.secondArc,hside,S.second_boundary,
      S.boundary_union ▸ subset_union_right,hfirst,S.first_component⟩
  · exact ⟨S.first,S.second,S.firstArc,hside,S.first_boundary,
      S.boundary_union ▸ subset_union_left,hsecond,S.second_component⟩

/-- Exact original nonemptiness leaf, with no unproved side-topology input. -/
theorem dry_well_ordinary_side_nonempty_actual {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    (interior (W.ordinarySide i)).Nonempty := by
  obtain ⟨A,B,arc,hA,_,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk i
  rw [hA]
  exact A.openDisk_isConnected.nonempty.mono (interior_maximal
    (by rintro _ ⟨v,_,rfl⟩; exact ⟨v,rfl⟩) A.openDisk_isOpen)

#print axioms DryWell.leg_avoids_innermost_openDisk
#print axioms DryWell.ordinarySide_eq_crosscut_disk
#print axioms dry_well_ordinary_side_nonempty_actual
end Q23.Repair
