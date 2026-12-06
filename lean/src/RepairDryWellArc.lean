import RepairDrawnPathArc
import RepairCrosscut

namespace Q23.Repair
open Set

/-- To enter a parameterized disk and leave it, a simple arc with external
endpoints meets its boundary in at least two different points. -/
theorem JordanDisk.simple_arc_avoids_interior_of_one_contact (D : JordanDisk)
    {x y : Plane} (f : Path x y) (hf : Function.Injective f)
    (hx : x ∉ D.closedDisk) (hy : y ∉ D.closedDisk)
    (hcontact : (Set.range f ∩ D.boundary).Subsingleton) :
    Disjoint (Set.range f) D.openDisk := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ht
  let L := f.extend '' Icc 0 (t:ℝ)
  let R := f.extend '' Icc (t:ℝ) 1
  have hL : IsPreconnected L := isPreconnected_Icc.image _ f.continuous_extend.continuousOn
  have hR : IsPreconnected R := isPreconnected_Icc.image _ f.continuous_extend.continuousOn
  have hxt : x ∈ L := ⟨0,⟨le_rfl,t.2.1⟩,f.extend_zero⟩
  have hyt : y ∈ R := ⟨1,⟨t.2.2,le_rfl⟩,f.extend_one⟩
  have hftL : f t ∈ L := ⟨t,⟨t.2.1,le_rfl⟩,f.extend_extends' t⟩
  have hftR : f t ∈ R := ⟨t,⟨le_rfl,t.2.2⟩,f.extend_extends' t⟩
  have htc : f t ∈ D.closedDisk := by
    obtain ⟨v,_,hv⟩ := ht
    exact ⟨v,hv⟩
  have cross (S : Set Plane) (hS : IsPreconnected S) (hSx : ∃ p ∈ S, p ∉ D.closedDisk)
      (hSt : f t ∈ S) : (S ∩ D.boundary).Nonempty := by
    by_contra! h
    have hd : Disjoint S D.boundary := Set.disjoint_left.mpr
      (fun x h₁ h₂ => show x ∈ (∅ : Set Plane) from h ▸ (show x ∈ S ∩ D.boundary from ⟨h₁,h₂⟩))
    exact D.connected_avoids_boundary_outside S hS hd hSx hSt htc
  obtain ⟨a,⟨s,hs,rfl⟩,ha⟩ := cross L hL ⟨x,hxt,hx⟩ hftL
  obtain ⟨b,⟨u,hu,rfl⟩,hb⟩ := cross R hR ⟨y,hyt,hy⟩ hftR
  let s' : UnitInterval := ⟨s,⟨hs.1,hs.2.trans t.2.2⟩⟩
  let u' : UnitInterval := ⟨u,⟨t.2.1.trans hu.1,hu.2⟩⟩
  rw [f.extend_extends' s'] at ha
  rw [f.extend_extends' u'] at hb
  have hh := hf (hcontact ⟨⟨s',rfl⟩,ha⟩ ⟨⟨u',rfl⟩,hb⟩)
  have ht' : s' = t := Subtype.ext (le_antisymm hs.2
    (hu.1.trans_eq (congrArg (fun r : UnitInterval => (r:ℝ)) hh).symm))
  rw [ht',D.boundary_eq_closed_sdiff_open] at ha
  exact ha.2 ht

/-- Every open disk at or below the top of the dry-well leg is disjoint from it. -/
theorem DryWell.leg_avoids_open_through_level {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount)
    (k : Fin w) (hk : k.val ≤ (W.level i).val) :
    Disjoint (D.drawing.pathImage (W.leg i))
      (W.cycles.circle k).disk.openDisk := by
  let C := W.cycles.circle k
  let p := W.leg i
  have hv : (p.vertexSet ∩ C.cycle.vertexSet).Subsingleton := by
    letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
    apply (Set.ncard_le_one (Set.toFinite _)).mp
    by_cases h : k = W.level i
    · change (pathCycleVertices p (W.cycles.circle k).cycle).ncard ≤ 1
      rw [h]
      exact (W.top_contact i).le
    · have hkl : k.val < (W.level i).val :=
        lt_of_le_of_ne hk (fun h' => h (Fin.ext h'))
      change (pathCycleVertices p C.cycle).ncard ≤ 1
      rw [W.no_inner_contact i k hkl]
      simp
  have he : Disjoint p.edgeSet C.cycle.edgeSet :=
    (Disjoint.mono_right (W.leg_edges_in_spanning i) (W.circle_edges_unused k)).symm
  obtain ⟨f,hf,hfp⟩ := D.drawing.drawn_path_arc p (W.leg_nontrivial i) (W.leg_edges_local i)
  have hb : (Set.range f ∩ C.disk.boundary).Subsingleton := by
    rw [hfp,← C.image_eq_boundary,drawing_path_cycle_inter_of_edge_disjoint _ p C.cycle he]
    exact hv.image _
  have hout : ∀ z ∈ D.disk.boundary, z ∉ C.disk.closedDisk := by
    intro z hz hzc
    rw [D.disk.boundary_eq_closed_sdiff_open] at hz
    exact hz.2 (W.cycles_strictly_inside k hzc)
  rw [← hfp]
  exact C.disk.simple_arc_avoids_interior_of_one_contact f hf
    (hout _ (W.leg_start_on_boundary i)) (hout _ (W.leg_finish_on_boundary i)) hb

theorem DryWell.leg_avoids_innermost_open {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    Disjoint (D.drawing.pathImage (W.leg i))
      (W.cycles.circle ⟨0,W.w_positive⟩).disk.openDisk :=
  W.leg_avoids_open_through_level i ⟨0,W.w_positive⟩ (Nat.zero_le _)

#print axioms DryWell.leg_avoids_open_through_level
#print axioms JordanDisk.simple_arc_avoids_interior_of_one_contact
#print axioms DryWell.leg_avoids_innermost_open

/-- Separation is required in the complement in the CLOSED disk. The strict
interior supplies a genuine planar open neighborhood within the away side. -/
theorem JordanDisk.interior_awaySide_nonempty_of_two_components
    (D : JordanDisk) (A K : Set Plane) (hA : IsClosed A)
    (hK : IsPreconnected K) (hKsub : K ⊆ D.closedDisk \ A)
    (hsep : ∃ x ∈ D.openDisk \ A, ∃ y ∈ D.openDisk \ A,
      y ∉ connectedComponentIn (D.closedDisk \ A) x) :
    (interior (awaySide D.closedDisk A K)).Nonempty := by
  let F := D.closedDisk \ A
  let U := D.openDisk \ A
  have hUF : U ⊆ F := by
    rintro z ⟨⟨v,_,hv⟩,hna⟩
    exact ⟨⟨v,hv⟩,hna⟩
  have lift (x : Plane) (hx : x ∈ U) (hd : Disjoint (connectedComponentIn F x) K) :
      (interior (awaySide D.closedDisk A K)).Nonempty := by
    let V := connectedComponentIn U x
    have ho : IsOpen V := (D.openDisk_isOpen.sdiff hA).connectedComponentIn
    have hin : V ⊆ awaySide D.closedDisk A K := by
      intro z hz
      have hz' : z ∈ connectedComponentIn F x := connectedComponentIn_mono x hUF hz
      exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hUF hx,
        Set.mem_iUnion.mpr ⟨hd,subset_closure hz'⟩⟩⟩
    exact ⟨x, interior_maximal hin ho (mem_connectedComponentIn hx)⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hsep
  by_cases hd : Disjoint (connectedComponentIn F x) K
  · exact lift x hx hd
  · apply lift y hy
    by_contra hd'
    obtain ⟨a,ha,haK⟩ := Set.not_disjoint_iff.mp hd
    obtain ⟨b,hb,hbK⟩ := Set.not_disjoint_iff.mp hd'
    have hab : b ∈ connectedComponentIn F a := hK.subset_connectedComponentIn haK hKsub hbK
    have hxa := connectedComponentIn_eq ha
    have hby := connectedComponentIn_eq hb
    have hab' := connectedComponentIn_eq hab
    apply hxy
    rw [hxa,hab',← hby]
    exact mem_connectedComponentIn (hUF hy)

#print axioms JordanDisk.interior_awaySide_nonempty_of_two_components

private theorem unitOpenDisk_convex : Convex ℝ unitOpenDisk := by
  intro u hu v hv a b ha hb hab
  rcases u with ⟨x,y⟩
  rcases v with ⟨s,t⟩
  change x^2 + y^2 < 1 at hu
  change s^2 + t^2 < 1 at hv
  change (a*x+b*s)^2+(a*y+b*t)^2 < 1
  have hpos : 0 < a*(1-(x^2+y^2))+b*(1-(s^2+t^2)) := by
    rcases lt_or_eq_of_le ha with hap|ha0
    · exact add_pos_of_pos_of_nonneg (mul_pos hap (by linarith)) (mul_nonneg hb (by linarith))
    · have hbp : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (by linarith)) (mul_pos hbp (by linarith))
  have hid : (a*x+b*s)^2+(a*y+b*t)^2 +
      a*b*((x-s)^2+(y-t)^2) = a*(x^2+y^2)+b*(s^2+t^2) := by
    linear_combination (a*(x^2+y^2)+b*(s^2+t^2))*hab
  nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x-s)) (sq_nonneg (y-t)))]

theorem JordanDisk.openDisk_isPreconnected (D : JordanDisk) : IsPreconnected D.openDisk := by
  let f : unitOpenDisk → Plane := fun p => D.map ⟨p.val,by change p.val.1^2+p.val.2^2 ≤ 1; exact (show p.val.1^2+p.val.2^2 < 1 from p.property).le⟩
  have hf : Continuous f :=
    D.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hR : Set.range f = D.openDisk := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u.val,hu⟩,rfl⟩
  rw [← hR]
  letI : PreconnectedSpace unitOpenDisk :=
    isPreconnected_iff_preconnectedSpace.mp unitOpenDisk_convex.isPreconnected
  exact isPreconnected_range hf

/-- A proper simple crosscut of the given disk provides points of its strict
interior in different connected components of the CLOSED-disk complement. -/
theorem JordanDisk.crosscut_separates_interior (D : JordanDisk)
    {x y : Plane} (f : Path x y) (hf : Function.Injective f)
    (hx : x ∈ D.boundary) (hy : y ∈ D.boundary)
    (hproper : ∀ t : UnitInterval, t ≠ 0 → t ≠ 1 → f t ∈ D.openDisk) :
    ∃ a ∈ D.openDisk \ Set.range f, ∃ b ∈ D.openDisk \ Set.range f,
      b ∉ connectedComponentIn (D.closedDisk \ Set.range f) a := by
  exact D.crosscut_separation f hf hx hy hproper

theorem DryWell.ordinary_side_from_crosscut {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    (interior (W.ordinarySide i)).Nonempty := by
  let A := D.drawing.pathImage (W.leg i)
  let K := (W.cycles.circle ⟨0,W.w_positive⟩).disk
  obtain ⟨f,hf,hImage⟩ := D.drawing.drawn_path_arc (W.leg i)
    (W.leg_nontrivial i) (W.leg_edges_local i)
  have hproper (t : UnitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
      f t ∈ D.disk.openDisk := by
    apply W.leg_interior_inside i
    refine ⟨?_,?_⟩
    · rw [← hImage]
      exact ⟨t,rfl⟩
    · intro h
      rcases h with h|h
      · exact h0 (hf ((Set.mem_singleton_iff.mp h).trans f.source.symm))
      · exact h1 (hf ((Set.mem_singleton_iff.mp h).trans f.target.symm))
  have hsep := D.disk.crosscut_separates_interior f hf
    (W.leg_start_on_boundary i) (W.leg_finish_on_boundary i) hproper
  rw [hImage] at hsep
  apply D.disk.interior_awaySide_nonempty_of_two_components A K.openDisk
    ?_ K.openDisk_isPreconnected ?_ hsep
  · rw [show A = Set.range f from hImage.symm]
    exact (isCompact_range f.continuous).isClosed
  · intro z hz
    have hc : z ∈ K.closedDisk := by
      obtain ⟨u,_,hu⟩ := hz
      exact ⟨u,hu⟩
    refine ⟨W.cycles.disks_in_disk _ hc,?_⟩
    exact fun ha => Set.disjoint_left.mp (W.leg_avoids_innermost_open i) ha hz

#print axioms JordanDisk.openDisk_isPreconnected
#print axioms DryWell.ordinary_side_from_crosscut
end Q23.Repair
