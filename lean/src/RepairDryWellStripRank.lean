import RepairStripBoundaryOrder
import RepairDryWellStripArms
import RepairDryWellCircleRows
import RepairNestedRowOrder

open Set

namespace Q23.Repair

/-- Parameterized opposite rows of an actual closed Jordan strip. The two
side arcs join matching row ends; the row directions are therefore fixed
geometrically rather than selected independently at every level. -/
structure JordanStripAlignedRows (D : JordanDisk) where
  lowerStart : Plane
  lowerFinish : Plane
  upperStart : Plane
  upperFinish : Plane
  lower : Path lowerStart lowerFinish
  upper : Path upperStart upperFinish
  left : Path lowerStart upperStart
  right : Path lowerFinish upperFinish
  lower_injective : Function.Injective lower
  upper_injective : Function.Injective upper
  boundary_exact : D.boundary = (range lower ∪ range upper) ∪ (range left ∪ range right)

/-- A proper crosscut of an aligned strip with its one contact on each row.
The other two side arcs are genuinely disjoint from this crosscut. -/
structure JordanStripRankCut {D : JordanDisk} (J : JordanStripAlignedRows D) where
  carrier : Set Plane
  sides : ClosedDiskCrosscutSides D carrier
  lo : UnitInterval
  hi : UnitInterval
  lo_pos : 0 < lo
  lo_lt : lo < 1
  hi_pos : 0 < hi
  hi_lt : hi < 1
  lower_contact : range J.lower ∩ carrier = {J.lower lo}
  upper_contact : range J.upper ∩ carrier = {J.upper hi}
  avoids_left : Disjoint (range J.left) carrier
  avoids_right : Disjoint (range J.right) carrier

/-- A second connected strip crossing disjoint from the first cannot switch
its rank relative to the first when traveling between the two rows. This
proof uses the actual Jordan crosscut separation theorem, not a combinatorial
assumption that all rows have been oriented compatibly. -/
theorem JordanStripRankCut.rank_consistent {D : JordanDisk} {J : JordanStripAlignedRows D}
    (C : JordanStripRankCut J) (X : Set Plane) (hX : X ⊆ D.closedDisk)
    (hx : IsPreconnected X) (hd : Disjoint X C.carrier)
    (a b : UnitInterval) (ha : J.lower a ∈ X) (hb : J.upper b ∈ X) :
    (a < C.lo ∧ b < C.hi) ∨ (C.lo < a ∧ C.hi < b) := by
  let U : Set Plane := (J.lower '' Iio C.lo ∪ J.upper '' Iio C.hi) ∪ range J.left
  let V : Set Plane := (J.lower '' Ioi C.lo ∪ J.upper '' Ioi C.hi) ∪ range J.right
  have hu (y : Plane) (hy : y ∈ U) : y ∈ D.boundary := by
    rw [J.boundary_exact]
    rcases hy with (⟨t,_,rfl⟩ | ⟨t,_,rfl⟩) | hy
    · exact Or.inl (Or.inl ⟨t,rfl⟩)
    · exact Or.inl (Or.inr ⟨t,rfl⟩)
    · exact Or.inr (Or.inl hy)
  have hv (y : Plane) (hy : y ∈ V) : y ∈ D.boundary := by
    rw [J.boundary_exact]
    rcases hy with (⟨t,_,rfl⟩ | ⟨t,_,rfl⟩) | hy
    · exact Or.inl (Or.inl ⟨t,rfl⟩)
    · exact Or.inl (Or.inr ⟨t,rfl⟩)
    · exact Or.inr (Or.inr hy)
  have lower_ne (a : UnitInterval) (ha : a ≠ C.lo) : J.lower a ∉ C.carrier := by
    intro h
    have hp : J.lower a ∈ range J.lower ∩ C.carrier := ⟨⟨a,rfl⟩,h⟩
    rw [C.lower_contact] at hp
    exact ha (J.lower_injective hp)
  have upper_ne (b : UnitInterval) (hb : b ≠ C.hi) : J.upper b ∉ C.carrier := by
    intro h
    have hp : J.upper b ∈ range J.upper ∩ C.carrier := ⟨⟨b,rfl⟩,h⟩
    rw [C.upper_contact] at hp
    exact hb (J.upper_injective hp)
  have huP : Disjoint U C.carrier := by
    apply Set.disjoint_left.mpr
    rintro z ((⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩) | h) hp
    · exact lower_ne _ (ne_of_lt ht) hp
    · exact upper_ne _ (ne_of_lt ht) hp
    · exact Set.disjoint_left.mp C.avoids_left h hp
  have hvP : Disjoint V C.carrier := by
    apply Set.disjoint_left.mpr
    rintro z ((⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩) | h) hp
    · exact lower_ne _ (ne_of_gt ht) hp
    · exact upper_ne _ (ne_of_gt ht) hp
    · exact Set.disjoint_left.mp C.avoids_right h hp
  have hUc : IsPreconnected U := by
    have h₁ : IsPreconnected (J.lower '' Iio C.lo) :=
      isPreconnected_Iio.image _ J.lower.continuous.continuousOn
    have h₂ : IsPreconnected (J.upper '' Iio C.hi) :=
      isPreconnected_Iio.image _ J.upper.continuous.continuousOn
    have h₃ : IsPreconnected (range J.left) := isPreconnected_range J.left.continuous
    have hlo : J.lowerStart ∈ J.lower '' Iio C.lo := ⟨0,C.lo_pos,J.lower.source⟩
    have hhi : J.upperStart ∈ J.upper '' Iio C.hi := ⟨0,C.hi_pos,J.upper.source⟩
    have hls : J.lowerStart ∈ range J.left := ⟨0,J.left.source⟩
    have hlt : J.upperStart ∈ range J.left := ⟨1,J.left.target⟩
    have h₄ := h₁.union _ hlo hls h₃
    change IsPreconnected ((J.lower '' Iio C.lo ∪ J.upper '' Iio C.hi) ∪ range J.left)
    rw [union_right_comm]
    exact h₄.union _ (Or.inr hlt) hhi h₂
  have hVc : IsPreconnected V := by
    have h₁ : IsPreconnected (J.lower '' Ioi C.lo) :=
      isPreconnected_Ioi.image _ J.lower.continuous.continuousOn
    have h₂ : IsPreconnected (J.upper '' Ioi C.hi) :=
      isPreconnected_Ioi.image _ J.upper.continuous.continuousOn
    have h₃ : IsPreconnected (range J.right) := isPreconnected_range J.right.continuous
    have hlo : J.lowerFinish ∈ J.lower '' Ioi C.lo := ⟨1,C.lo_lt,J.lower.target⟩
    have hhi : J.upperFinish ∈ J.upper '' Ioi C.hi := ⟨1,C.hi_lt,J.upper.target⟩
    have hrs : J.lowerFinish ∈ range J.right := ⟨0,J.right.source⟩
    have hrt : J.upperFinish ∈ range J.right := ⟨1,J.right.target⟩
    have h₄ := h₁.union _ hlo hrs h₃
    change IsPreconnected ((J.lower '' Ioi C.lo ∪ J.upper '' Ioi C.hi) ∪ range J.right)
    rw [union_right_comm]
    exact h₄.union _ (Or.inr hrt) hhi h₂
  have hcover : D.boundary ⊆ (U ∪ V) ∪ C.carrier := by
    rw [J.boundary_exact]
    rintro z ((⟨t,rfl⟩ | ⟨t,rfl⟩) | (hl | hr))
    · rcases lt_trichotomy t C.lo with h | rfl | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨t,h,rfl⟩)))
      · exact Or.inr (show J.lower C.lo ∈ range J.lower ∩ C.carrier from
          C.lower_contact.symm ▸ (show J.lower C.lo ∈ ({J.lower C.lo} : Set Plane) from rfl)).2
      · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨t,h,rfl⟩)))
    · rcases lt_trichotomy t C.hi with h | rfl | h
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t,h,rfl⟩)))
      · exact Or.inr (show J.upper C.hi ∈ range J.upper ∩ C.carrier from
          C.upper_contact.symm ▸ (show J.upper C.hi ∈ ({J.upper C.hi} : Set Plane) from rfl)).2
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨t,h,rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr hl))
    · exact Or.inl (Or.inr (Or.inr hr))
  have sep (hU : (X ∩ U).Nonempty) (hV : (X ∩ V).Nonempty) : False := by
    obtain ⟨p,hp,hpc⟩ := C.sides.alternating_boundary_intersection hcover hu hv hUc hVc huP hvP hX hx hU hV
    exact Set.disjoint_left.mp hd hp hpc
  have ha' : a ≠ C.lo := by
    rintro rfl
    have h : J.lower C.lo ∈ range J.lower ∩ C.carrier :=
      C.lower_contact.symm ▸ (show J.lower C.lo ∈ ({J.lower C.lo} : Set Plane) from rfl)
    exact Set.disjoint_left.mp hd ha h.2
  have hb' : b ≠ C.hi := by
    rintro rfl
    have h : J.upper C.hi ∈ range J.upper ∩ C.carrier :=
      C.upper_contact.symm ▸ (show J.upper C.hi ∈ ({J.upper C.hi} : Set Plane) from rfl)
    exact Set.disjoint_left.mp hd hb h.2
  rcases lt_or_gt_of_ne ha' with h₁|h₁ <;> rcases lt_or_gt_of_ne hb' with h₂|h₂
  · exact Or.inl ⟨h₁,h₂⟩
  · exact (sep ⟨_,ha,Or.inl (Or.inl ⟨a,h₁,rfl⟩)⟩ ⟨_,hb,Or.inl (Or.inr ⟨b,h₂,rfl⟩)⟩).elim
  · exact (sep ⟨_,hb,Or.inl (Or.inr ⟨b,h₂,rfl⟩)⟩ ⟨_,ha,Or.inl (Or.inl ⟨a,h₁,rfl⟩)⟩).elim
  · exact Or.inr ⟨h₁,h₂⟩

#print axioms JordanStripRankCut.rank_consistent

/-- In the same leg parametrization, the two whole closed-annulus pieces are
exactly the two specified parameter intervals. This supplies the side arcs of
a strip and their endpoint labels simultaneously. -/
theorem DryWell.outer_strip_leg_exact {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount)
    (a b : Fin w) (ha : (W.level i).val < a.val) (hab : a.val < b.val) :
    ∃ f : Path (D.drawing.vertexPoint (W.leg i).start) (D.drawing.vertexPoint (W.leg i).finish),
      Function.Injective f ∧ range f = D.drawing.pathImage (W.leg i) ∧
      ∃ l₀ l₁ r₀ r₁ : UnitInterval, l₀ < l₁ ∧ l₁ < r₀ ∧ r₀ < r₁ ∧
      (∀ t, f t ∈ (W.cycles.circle a).disk.boundary ↔ t = l₁ ∨ t = r₀) ∧
      (∀ t, f t ∈ (W.cycles.circle b).disk.boundary ↔ t = l₀ ∨ t = r₁) ∧
      (closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
        D.drawing.pathImage (W.leg i) =
          f '' Icc l₀ l₁ ∪ f '' Icc r₀ r₁) ∧
      f '' Ioo l₀ l₁ ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∧
      f '' Ioo r₀ r₁ ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk := by
  obtain ⟨f,hf,himg,t,ht,l,r,hc,hor⟩ := W.arm_contact_parameters i
  let hb := ha.trans hab
  have hinside (k : Fin w) (hk : (W.level i).val < k.val) :
      f t ∈ (W.cycles.circle k).disk.openDisk := by
    apply W.cycles.nesting _ _ hk
    rw [(W.cycles.circle (W.level i)).disk.boundary_eq_closed_sdiff_open] at ht
    exact ht.1
  have hout (k : Fin w) {z : Plane} (hz : z ∈ D.disk.boundary) :
      z ∉ (W.cycles.circle k).disk.closedDisk := by
    intro hc
    rw [D.disk.boundary_eq_closed_sdiff_open] at hz
    exact hz.2 (W.cycles_strictly_inside k hc)
  have hside (k : Fin w) (hk : (W.level i).val < k.val) :=
    (W.cycles.circle k).disk.path_sides_of_two_contacts f (l k hk) (r k hk) t
      (hc k hk).1 (hc k hk).2.1 (hout k (W.leg_start_on_boundary i))
      (hout k (W.leg_finish_on_boundary i)) (hinside k hk) (hc k hk).2.2
  have hclosed (k : Fin w) (hk : (W.level i).val < k.val) (s : UnitInterval) :
      f s ∈ (W.cycles.circle k).disk.closedDisk ↔ l k hk ≤ s ∧ s ≤ r k hk := by
    rw [← not_iff_not, not_and_or, not_le, not_le]
    exact (hside k hk).2 s
  obtain ⟨hL,hR⟩ := hor a b ha hb hab
  have hM := (hc a ha).1.trans (hc a ha).2.1
  refine ⟨f,hf,himg,l b hb,l a ha,r a ha,r b hb,hL,hM,hR,(hc a ha).2.2,(hc b hb).2.2,?_,?_,?_⟩
  · rw [← himg]
    ext z
    constructor
    · rintro ⟨hz,⟨s,rfl⟩⟩
      obtain ⟨h₁,h₂⟩ := (hclosed b hb s).mp hz.1
      have hh : s ≤ l a ha ∨ r a ha ≤ s := by
        have hm := not_congr ((hside a ha).1 s)
        have hh := hm.mp hz.2
        rw [not_and_or,not_lt,not_lt] at hh
        exact hh
      exact hh.elim (fun h => Or.inl ⟨s,⟨h₁,h⟩,rfl⟩) (fun h => Or.inr ⟨s,⟨h,h₂⟩,rfl⟩)
    · rintro (⟨s,⟨h₁,h₂⟩,rfl⟩ | ⟨s,⟨h₁,h₂⟩,rfl⟩)
      · refine ⟨⟨(hclosed b hb s).mpr ⟨h₁,h₂.trans (hM.trans hR).le⟩,?_⟩,⟨s,rfl⟩⟩
        exact fun hp => not_lt_of_ge h₂ (((hside a ha).1 s).mp hp).1
      · refine ⟨⟨(hclosed b hb s).mpr ⟨(hL.trans hM).le.trans h₁,h₂⟩,?_⟩,⟨s,rfl⟩⟩
        exact fun hp => not_lt_of_ge h₁ (((hside a ha).1 s).mp hp).2
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨((hside b hb).1 s).mpr ⟨hs.1,hs.2.trans (hM.trans hR)⟩,
      ((hside a ha).2 s).mpr (Or.inl hs.2)⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨((hside b hb).1 s).mpr ⟨(hL.trans hM).trans hs.1,hs.2⟩,
      ((hside a ha).2 s).mpr (Or.inr hs.1)⟩

private theorem dryWell_row_named_ends {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount)
    (k : Fin w) (hk : (W.level i).val < k.val)
    {x y : Plane} (f : Path x y) (hF : Function.Injective f)
    (hImg : range f = D.drawing.pathImage (W.leg i))
    (l r : UnitInterval) (hlr : l < r)
    (hc : ∀ t, f t ∈ (W.cycles.circle k).disk.boundary ↔ t = l ∨ t = r) :
    ∃ g : Path (f l) (f r), Function.Injective g ∧
      range g = (W.cycles.circle k).disk.boundary ∩ W.ordinarySide i := by
  let J := W.cycles.circle k
  obtain ⟨a,b,_,hcontact,p,q,hp,_,hends,hE,_,_,hI⟩ := W.circle_row_of_above_level i k hk
  have hEnds : pathCycleVertices (W.leg i) J.cycle = {p.start,p.finish} := by
    rw [hcontact]
    rcases hends with h | h
    · rw [h.1,h.2.1]
    · rw [h.1,h.2.1,Set.pair_comm]
  have hdis : Disjoint (W.leg i).edgeSet J.cycle.edgeSet :=
    (W.circle_edges_unused k).symm.mono_left (W.leg_edges_in_spanning i)
  have heq : ({f l,f r} : Set Plane) =
      {D.drawing.vertexPoint p.start,D.drawing.vertexPoint p.finish} := by
    have hPair : (range f ∩ J.disk.boundary) = {f l,f r} := by
      ext z
      constructor
      · rintro ⟨⟨s,rfl⟩,h⟩
        rcases (hc s).mp h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨l,rfl⟩,(hc l).mpr (Or.inl rfl)⟩
        · exact ⟨⟨r,rfl⟩,(hc r).mpr (Or.inr rfl)⟩
    rw [← hPair,hImg,← J.image_eq_boundary,drawing_path_cycle_inter_of_edge_disjoint _ _ _ hdis]
    change D.drawing.vertexPoint '' pathCycleVertices (W.leg i) J.cycle = _
    rw [hEnds, image_insert_eq,image_singleton]
  obtain ⟨g,hginj,hgim⟩ := D.drawing.drawn_path_arc p hp
    ((show p.edgeSet ⊆ J.cycle.edgeSet from hE ▸ subset_union_left).trans J.edges_local)
  have hne : f l ≠ f r := fun he => hlr.ne (hF he)
  have hl : f l = D.drawing.vertexPoint p.start ∨ f l = D.drawing.vertexPoint p.finish := by
    change f l ∈ ({_,_} : Set Plane)
    exact heq ▸ (show f l ∈ ({f l,f r} : Set Plane) from Or.inl rfl)
  have hr : f r = D.drawing.vertexPoint p.start ∨ f r = D.drawing.vertexPoint p.finish := by
    change f r ∈ ({_,_} : Set Plane)
    exact heq ▸ (show f r ∈ ({f l,f r} : Set Plane) from Or.inr rfl)
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact (hne (hl.trans hr.symm)).elim
  · exact ⟨g.cast hl hr,hginj,hgim.trans hI.symm⟩
  · exact ⟨g.symm.cast hl hr,hginj.comp unitInterval.symm_involutive.injective,
      (Path.symm_range g).trans (hgim.trans hI.symm)⟩
  · exact (hne (hl.trans hr.symm)).elim

/-- Both row directions are realized by one enclosing leg's actual left and
right arcs, so endpoints on different rows cannot be silently relabeled. -/
theorem DryWell.aligned_strip_rows {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount)
    (a b : Fin w) (ha : (W.level i).val < a.val) (hab : a.val < b.val) :
    ∃ R : JordanDisk, ∃ J : JordanStripAlignedRows R,
      R.openDisk = openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
        interior (W.ordinarySide i) ∧
      range J.lower = (W.cycles.circle a).disk.boundary ∩ W.ordinarySide i ∧
      range J.upper = (W.cycles.circle b).disk.boundary ∩ W.ordinarySide i ∧
      range J.left ∪ range J.right =
        closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ D.drawing.pathImage (W.leg i) := by
  obtain ⟨R,hRo,hRb⟩ := W.side_strip_boundary_exact i a b ha hab
  obtain ⟨f,hF,hImg,l₀,l₁,r₀,r₁,hL,hM,hR,hca,hcb,hside,_,_⟩ :=
    W.outer_strip_leg_exact i a b ha hab
  obtain ⟨g,hgi,hgr⟩ := dryWell_row_named_ends W i a ha f hF hImg l₁ r₀ hM hca
  obtain ⟨h,hhi,hhr⟩ := dryWell_row_named_ends W i b (ha.trans hab) f hF hImg l₀ r₁
    (hL.trans (hM.trans hR)) hcb
  let J : JordanStripAlignedRows R :=
    { lowerStart := f l₁, lowerFinish := f r₀
      upperStart := f l₀, upperFinish := f r₁
      lower := g, upper := h
      left := (f.subpath l₀ l₁).symm
      right := f.subpath r₀ r₁
      lower_injective := hgi, upper_injective := hhi
      boundary_exact := by
        rw [Path.symm_range,f.range_subpath_of_le l₀ l₁ hL.le,
          f.range_subpath_of_le r₀ r₁ hR.le,← hside,hgr,hhr]
        rw [union_comm ((W.cycles.circle a).disk.boundary ∩ W.ordinarySide i)]
        exact hRb }
  refine ⟨R,J,hRo,hgr,hhr,?_⟩
  dsimp [J]
  rw [Path.symm_range,f.range_subpath_of_le l₀ l₁ hL.le,
    f.range_subpath_of_le r₀ r₁ hR.le,← hside]

#print axioms DryWell.outer_strip_leg_exact
#print axioms DryWell.aligned_strip_rows
/-- Within a chosen physical enclosing frame, both arms of a nested leg
supply rank cuts. The two named cut incidences cannot be swapped from
row to row: each cut uses an actual single subinterval of the original leg. -/
theorem DryWell.aligned_nested_leg_rank_cuts {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i j : Fin W.legCount) (hij : i ≠ j) (hsub : W.ordinarySide j ⊆ W.ordinarySide i)
    (a b : Fin w) (hja : (W.level j).val < a.val) (hab : a.val < b.val)
    (R : JordanDisk) (J : JordanStripAlignedRows R)
    (hRo : R.openDisk = openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ interior (W.ordinarySide i))
    (hlo : range J.lower = (W.cycles.circle a).disk.boundary ∩ W.ordinarySide i)
    (hhi : range J.upper = (W.cycles.circle b).disk.boundary ∩ W.ordinarySide i)
    (hsid : range J.left ∪ range J.right =
      closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ D.drawing.pathImage (W.leg i)) :
    ∃ P Q : JordanStripRankCut J,
      Disjoint P.carrier Q.carrier ∧
      (P.carrier ∪ Q.carrier =
        closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ D.drawing.pathImage (W.leg j)) ∧
      (P.lo < Q.lo ↔ P.hi < Q.hi) := by
  let A := (W.cycles.circle a).disk
  let B := (W.cycles.circle b).disk
  obtain ⟨f,hf,himg,l₀,l₁,r₀,r₁,hL,hM,hR,hA,hB,hGeom,hopenL,hopenR⟩ :=
    W.outer_strip_leg_exact j a b hja hab
  have hLeg : D.drawing.pathImage (W.leg j) ⊆ W.ordinarySide i := by
    obtain ⟨S,_,_,hS,hSB,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk j
    have hp : D.drawing.pathImage (W.leg j) ⊆ S.boundary := hSB ▸ subset_union_right
    have hs : S.boundary ⊆ S.closedDisk := by
      rw [S.boundary_eq_closed_sdiff_open]
      exact sdiff_subset
    exact hp.trans (hs.trans (hS ▸ hsub))
  let L := f '' Icc l₀ l₁
  let U := f '' Icc r₀ r₁
  have hpLeg (t : UnitInterval) : f t ∈ D.drawing.pathImage (W.leg j) := himg ▸ ⟨t,rfl⟩
  have hAnn (p : Plane) (hp : p ∈ closedAnnulus B A) : p ∈ D.disk.openDisk :=
    W.cycles_strictly_inside b hp.1
  have off_bd (p : Plane) (ho : p ∈ D.disk.openDisk) : p ∉ D.disk.boundary := by
    rw [D.disk.boundary_eq_closed_sdiff_open]
    exact fun hp => hp.2 ho
  have legInside (k : Fin W.legCount) (p : Plane) (ho : p ∈ D.disk.openDisk)
      (hp : p ∈ D.drawing.pathImage (W.leg k)) : p ∈ D.drawing.pathInterior (W.leg k) := by
    refine ⟨hp,?_⟩
    rintro (he | he)
    · exact off_bd p ho ((show p = _ from he).symm ▸ W.leg_start_on_boundary k)
    · exact off_bd p ho ((mem_singleton_iff.mp he).symm ▸ W.leg_finish_on_boundary k)
  have hLegDis {p : Plane} (ho : p ∈ D.disk.openDisk)
      (hi : p ∈ D.drawing.pathImage (W.leg i)) (hj : p ∈ D.drawing.pathImage (W.leg j)) : False :=
    Set.disjoint_left.mp (W.legs_internally_disjoint i j hij) (legInside i p ho hi) (legInside j p ho hj)
  have proper {s t : UnitInterval} (hp : f '' Ioo s t ⊆ openAnnulus B A) :
      f '' Ioo s t ⊆ R.openDisk := by
    rintro _ ⟨u,hu,rfl⟩
    have hh := hp ⟨u,hu,rfl⟩
    have hDin : f u ∈ D.disk.openDisk := by
      apply W.cycles_strictly_inside b
      obtain ⟨z,_,hz⟩ := hh.1
      exact ⟨z,hz⟩
    rw [hRo]
    exact ⟨hh,W.interior_of_side_point_off_leg i hDin (hLeg (hpLeg u))
      (fun h => hLegDis hDin h (hpLeg u))⟩
  have hleft {Z : Set Plane} (hZ : Z ⊆ L ∪ U) : Disjoint (range J.left) Z := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have ha : p ∈ closedAnnulus B A ∩ D.drawing.pathImage (W.leg i) := hsid ▸ Or.inl hp
    have hb : p ∈ closedAnnulus B A ∩ D.drawing.pathImage (W.leg j) := hGeom.symm ▸ hZ hq
    exact hLegDis (hAnn p ha.1) ha.2 hb.2
  have hright {Z : Set Plane} (hZ : Z ⊆ L ∪ U) : Disjoint (range J.right) Z := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have ha : p ∈ closedAnnulus B A ∩ D.drawing.pathImage (W.leg i) := hsid ▸ Or.inr hp
    have hb : p ∈ closedAnnulus B A ∩ D.drawing.pathImage (W.leg j) := hGeom.symm ▸ hZ hq
    exact hLegDis (hAnn p ha.1) ha.2 hb.2
  have hLa : f l₁ ∈ range J.lower := hlo.symm ▸ ⟨(hA _).mpr (Or.inl rfl), hLeg (hpLeg _)⟩
  have hLb : f l₀ ∈ range J.upper := hhi.symm ▸ ⟨(hB _).mpr (Or.inl rfl), hLeg (hpLeg _)⟩
  have hUa : f r₀ ∈ range J.lower := hlo.symm ▸ ⟨(hA _).mpr (Or.inr rfl), hLeg (hpLeg _)⟩
  have hUb : f r₁ ∈ range J.upper := hhi.symm ▸ ⟨(hB _).mpr (Or.inr rfl), hLeg (hpLeg _)⟩
  obtain ⟨pl,hpl⟩ := hLa
  obtain ⟨ph,hph⟩ := hLb
  obtain ⟨ql,hql⟩ := hUa
  obtain ⟨qh,hqh⟩ := hUb
  have hLa : f l₁ ∈ range J.lower := ⟨pl,hpl⟩
  have hLb : f l₀ ∈ range J.upper := ⟨ph,hph⟩
  have hUa : f r₀ ∈ range J.lower := ⟨ql,hql⟩
  have hUb : f r₁ ∈ range J.upper := ⟨qh,hqh⟩
  have hlR (z : Plane) (hz : z ∈ range J.lower) : z ∈ R.boundary := by
    rw [J.boundary_exact]
    exact Or.inl (Or.inl hz)
  have huR (z : Plane) (hz : z ∈ range J.upper) : z ∈ R.boundary := by
    rw [J.boundary_exact]
    exact Or.inl (Or.inr hz)
  obtain ⟨XL⟩ := R.cut_at_path_interval f hf hL (huR _ hLb) (hlR _ hLa) (proper hopenL)
  obtain ⟨XU⟩ := R.cut_at_path_interval f hf hR (hlR _ hUa) (huR _ hUb) (proper hopenR)
  have hctL : range J.lower ∩ L = {J.lower pl} := by
    rw [hpl]
    ext p
    constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩
      have h : f s ∈ A.boundary ∩ W.ordinarySide i := hlo ▸ hp
      rcases (hA s).mp h.1 with rfl | he
      · rfl
      · exact ((not_le_of_gt hM) (he ▸ hs.2)).elim
    · rintro rfl
      exact ⟨hLa,⟨l₁,⟨hL.le,le_rfl⟩,rfl⟩⟩
  have hctH : range J.upper ∩ L = {J.upper ph} := by
    rw [hph]
    ext p
    constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩
      have h : f s ∈ B.boundary ∩ W.ordinarySide i := hhi ▸ hp
      rcases (hB s).mp h.1 with rfl | he
      · rfl
      · exact ((not_le_of_gt (hM.trans hR)) (he ▸ hs.2)).elim
    · rintro rfl
      exact ⟨hLb,⟨l₀,⟨le_rfl,hL.le⟩,rfl⟩⟩
  have hctUL : range J.lower ∩ U = {J.lower ql} := by
    rw [hql]
    ext p
    constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩
      have h : f s ∈ A.boundary ∩ W.ordinarySide i := hlo ▸ hp
      rcases (hA s).mp h.1 with he | rfl
      · exact ((not_le_of_gt hM) (he ▸ hs.1)).elim
      · rfl
    · rintro rfl
      exact ⟨hUa,⟨r₀,⟨le_rfl,hR.le⟩,rfl⟩⟩
  have hctUH : range J.upper ∩ U = {J.upper qh} := by
    rw [hqh]
    ext p
    constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩
      have h : f s ∈ B.boundary ∩ W.ordinarySide i := hhi ▸ hp
      rcases (hB s).mp h.1 with he | rfl
      · exact ((not_le_of_gt (hL.trans hM)) (he ▸ hs.1)).elim
      · rfl
    · rintro rfl
      exact ⟨hUb,⟨r₁,⟨hR.le,le_rfl⟩,rfl⟩⟩
  have ctr {Z : Set Plane} (hd : Disjoint (range J.left) Z) (he : Disjoint (range J.right) Z)
      {u v : Plane} (g : Path u v)
      (hgo : u = J.lowerStart ∧ v = J.lowerFinish ∨ u = J.upperStart ∧ v = J.upperFinish)
      (z : UnitInterval) (hz : g z ∈ Z) :
      0 < z ∧ z < 1 := by
    refine ⟨lt_of_le_of_ne z.property.1 ?_, lt_of_le_of_ne z.property.2 ?_⟩
    · rintro rfl
      rw [g.source] at hz
      rcases hgo with h | h
      · exact Set.disjoint_left.mp hd ⟨0,J.left.source.trans h.1.symm⟩ hz
      · exact Set.disjoint_left.mp hd ⟨1,J.left.target.trans h.1.symm⟩ hz
    · rintro rfl
      rw [g.target] at hz
      rcases hgo with h | h
      · exact Set.disjoint_left.mp he ⟨0,J.right.source.trans h.2.symm⟩ hz
      · exact Set.disjoint_left.mp he ⟨1,J.right.target.trans h.2.symm⟩ hz
  have Lsub : L ⊆ L ∪ U := subset_union_left
  have Usub : U ⊆ L ∪ U := subset_union_right
  have inL (t : UnitInterval) (hz : J.lower t ∈ L) :
      0 < t ∧ t < 1 :=
    ctr (hleft Lsub) (hright Lsub) J.lower (Or.inl ⟨rfl,rfl⟩) t hz
  have inLH (t : UnitInterval) (hz : J.upper t ∈ L) :
      0 < t ∧ t < 1 :=
    ctr (hleft Lsub) (hright Lsub) J.upper (Or.inr ⟨rfl,rfl⟩) t hz
  have inU (t : UnitInterval) (hz : J.lower t ∈ U) :
      0 < t ∧ t < 1 :=
    ctr (hleft Usub) (hright Usub) J.lower (Or.inl ⟨rfl,rfl⟩) t hz
  have inUH (t : UnitInterval) (hz : J.upper t ∈ U) :
      0 < t ∧ t < 1 :=
    ctr (hleft Usub) (hright Usub) J.upper (Or.inr ⟨rfl,rfl⟩) t hz
  have hpL : J.lower pl ∈ L := hpl.symm ▸ ⟨l₁,⟨hL.le,le_rfl⟩,rfl⟩
  have hpH : J.upper ph ∈ L := hph.symm ▸ ⟨l₀,⟨le_rfl,hL.le⟩,rfl⟩
  have hqL : J.lower ql ∈ U := hql.symm ▸ ⟨r₀,⟨le_rfl,hR.le⟩,rfl⟩
  have hqH : J.upper qh ∈ U := hqh.symm ▸ ⟨r₁,⟨hR.le,le_rfl⟩,rfl⟩
  let P : JordanStripRankCut J :=
    ⟨L,XL,pl,ph,(inL _ hpL).1,(inL _ hpL).2,(inLH _ hpH).1,(inLH _ hpH).2,
      hctL,hctH,hleft Lsub,hright Lsub⟩
  let Q : JordanStripRankCut J :=
    ⟨U,XU,ql,qh,(inU _ hqL).1,(inU _ hqL).2,(inUH _ hqH).1,(inUH _ hqH).2,
      hctUL,hctUH,hleft Usub,hright Usub⟩
  have hDis : Disjoint L U := by
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    obtain rfl := hf he
    exact not_le_of_gt hM (ht.1.trans hs.2)
  have hUd : U ⊆ R.closedDisk := by
    have h : U ⊆ XU.first.closedDisk ∩ XU.second.closedDisk := XU.closed_inter.symm ▸ subset_rfl
    exact fun z hz => XU.closed_union ▸ Or.inl (h hz).1
  have hUc : IsPreconnected U := isPreconnected_Icc.image _ f.continuous.continuousOn
  have hh := P.rank_consistent U hUd hUc hDis.symm ql qh hqL hqH
  refine ⟨P,Q,hDis,hGeom.symm,?_⟩
  rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨fun hp => (lt_irrefl _ (hp.trans h1)).elim,
      fun hp => (lt_irrefl _ (hp.trans h2)).elim⟩
  · exact ⟨fun _ => h2,fun _ => h1⟩

#print axioms DryWell.aligned_nested_leg_rank_cuts

/-- The image of any injective path supported on a larger injective path
between two prescribed ordered parameters is exactly the original subarc. -/
theorem dryWell_injective_path_range_interval {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (a b : UnitInterval) (hab : a ≤ b)
    (g : Path (f a) (f b)) (hg : Function.Injective g) (hsub : range g ⊆ range f) :
    range g = f '' Icc a b := by
  let E := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let v (s : UnitInterval) : range f := ⟨g s,hsub ⟨s,rfl⟩⟩
  let u (s : UnitInterval) : UnitInterval := E.symm (v s)
  have huv (s : UnitInterval) : f (u s) = g s := by
    exact congrArg Subtype.val (E.apply_symm_apply (v s))
  have hc : Continuous u := E.symm.continuous.comp (g.continuous.subtype_mk _)
  have hi : Function.Injective u := by
    intro s t h
    exact hg ((huv s).symm.trans ((congrArg (fun k : UnitInterval => f k) h).trans (huv t)))
  have h₀ : u 0 = a := hf ((huv 0).trans g.source)
  have h₁ : u 1 = b := hf ((huv 1).trans g.target)
  have hmono : StrictMono u := hc.strictMono_of_inj_boundedOrder (by
    change u 0 ≤ u 1
    rwa [h₀,h₁]) hi
  have hcov : Icc a b ⊆ u '' Icc (0 : UnitInterval) 1 := by
    rw [← h₀,← h₁]
    exact intermediate_value_Icc (show (0:UnitInterval) ≤ 1 by exact zero_le) hc.continuousOn
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨u s,⟨?_,?_⟩,huv s⟩
    · rw [← h₀]
      exact hmono.monotone s.property.1
    · rw [← h₁]
      exact hmono.monotone s.property.2
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨t,_,rfl⟩ := hcov hs
    exact ⟨t,(huv t).symm⟩

/-- Extract a real original graph subpath, in either requested direction,
whose whole drawn support is exactly the directed geometric interval. -/
theorem LocalDrawing.graphPath_realize_arc_interval {G : FiniteMultigraph}
    (d : LocalDrawing G) (P : GraphPath G) (hl : P.edgeSet ⊆ d.localEdges)
    {x y : Plane} (f : Path x y) (hf : Function.Injective f) (himg : range f = d.pathImage P)
    (a b : UnitInterval) (hab : a < b) (u v : G.Vertex)
    (hu : d.vertexPoint u = f a) (hv : d.vertexPoint v = f b) :
    ∃ Q : GraphPath G, 0 < Q.length ∧ Q.start = u ∧ Q.finish = v ∧
      Q.vertexSet ⊆ P.vertexSet ∧ Q.edgeSet ⊆ P.edgeSet ∧
      d.pathImage Q = f '' Icc a b := by
  have hup : u ∈ P.vertexSet := (d.vertex_mem_pathImage_iff P _).mp
    (himg ▸ (show d.vertexPoint u ∈ range f from ⟨a,hu.symm⟩))
  have hvp : v ∈ P.vertexSet := (d.vertex_mem_pathImage_iff P _).mp
    (himg ▸ (show d.vertexPoint v ∈ range f from ⟨b,hv.symm⟩))
  obtain ⟨i,hi⟩ := hup
  obtain ⟨j,hj⟩ := hvp
  have hij : i ≠ j := by
    rintro rfl
    exact hab.ne (hf (hu.symm.trans ((congrArg d.vertexPoint (hi.symm.trans hj)).trans hv)))
  have ex : ∃ Q : GraphPath G, Q.start = u ∧ Q.finish = v ∧
      Q.vertexSet ⊆ P.vertexSet ∧ Q.edgeSet ⊆ P.edgeSet := by
    by_cases h : i.val ≤ j.val
    · obtain ⟨Q,_,hs,ht,hV,hE⟩ := P.interval_exact i j h
      exact ⟨Q,hs.trans hi,ht.trans hj,
        fun v hv => by rw [hV] at hv; obtain ⟨k,_,_,hk⟩ := hv; exact ⟨k,hk⟩,
        fun e he => by rw [hE] at he; obtain ⟨k,_,_,hk⟩ := he; exact ⟨k,hk⟩⟩
    · have h' : j.val ≤ i.val := by omega
      obtain ⟨Q,_,hs,ht,hV,hE⟩ := P.interval_exact j i h'
      obtain ⟨R,_,hrs,hrt,hrV,hrE⟩ := graphPath_reverse_exists Q
      exact ⟨R,hrs.trans (ht.trans hi),hrt.trans (hs.trans hj),
        fun v hv => by rw [hrV,hV] at hv; obtain ⟨k,_,_,hk⟩ := hv; exact ⟨k,hk⟩,
        fun e he => by rw [hrE,hE] at he; obtain ⟨k,_,_,hk⟩ := he; exact ⟨k,hk⟩⟩
  obtain ⟨Q,hs,ht,hV,hE⟩ := ex
  have hpos : 0 < Q.length := by
    by_contra! h
    have he : Fin.last Q.length = 0 := Fin.ext (by simp; omega)
    have hsame : Q.start = Q.finish := congrArg Q.vertex he.symm
    have hu' : u = v := hs.symm.trans (hsame.trans ht)
    exact hab.ne (hf (hu.symm.trans ((congrArg d.vertexPoint hu').trans hv)))
  obtain ⟨g,hg,hr⟩ := d.drawn_path_arc Q hpos (hE.trans hl)
  let g' := g.cast (hu.symm.trans (congrArg d.vertexPoint hs.symm))
    (hv.symm.trans (congrArg d.vertexPoint ht.symm))
  have hsub : range g' ⊆ range f := by
    change range g ⊆ range f
    rw [hr,himg]
    intro z hz
    rcases hz with h | h
    · exact Or.inl (image_mono hV h)
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨hee,hz⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hE hee,hz⟩⟩)
  refine ⟨Q,hpos,hs,ht,hV,hE,?_⟩
  rw [← hr]
  exact dryWell_injective_path_range_interval f hf a b hab.le g' hg hsub

#print axioms dryWell_injective_path_range_interval
#print axioms LocalDrawing.graphPath_realize_arc_interval

/-- Actual original vertical paths on the two arms of one leg, between two
row circles. Each whole image realizes one directed interval of the leg's
common parametrization and has no other row-boundary contacts. -/
theorem DryWell.actual_vertical_arm_paths {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i : Fin W.legCount) (a b : Fin w) (ha : (W.level i).val < a.val)
    (hab : a.val < b.val) :
    ∃ P Q : GraphPath G,
      0 < P.length ∧ 0 < Q.length ∧
      P.edgeSet ⊆ (W.leg i).edgeSet ∧ Q.edgeSet ⊆ (W.leg i).edgeSet ∧
      P.vertexSet ⊆ (W.leg i).vertexSet ∧ Q.vertexSet ⊆ (W.leg i).vertexSet ∧
      Disjoint (D.drawing.pathImage P) (D.drawing.pathImage Q) ∧
      D.drawing.pathImage P ∪ D.drawing.pathImage Q =
        closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
          D.drawing.pathImage (W.leg i) ∧
      P.start ∈ (W.cycles.circle b).cycle.vertexSet ∧
      P.finish ∈ (W.cycles.circle a).cycle.vertexSet ∧
      Q.start ∈ (W.cycles.circle a).cycle.vertexSet ∧
      Q.finish ∈ (W.cycles.circle b).cycle.vertexSet ∧
      D.drawing.pathInterior P ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∧
      D.drawing.pathInterior Q ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk := by
  obtain ⟨f,hf,himg,l₀,l₁,r₀,r₁,hL,hM,hR,hA,hB,hExact,hopL,hopR⟩ :=
    W.outer_strip_leg_exact i a b ha hab
  have vert (k : Fin w) (t : UnitInterval) (ht : f t ∈ (W.cycles.circle k).disk.boundary) :
      ∃ z : G.Vertex, z ∈ (W.cycles.circle k).cycle.vertexSet ∧ D.drawing.vertexPoint z = f t := by
    let J := W.cycles.circle k
    have hdis : Disjoint (W.leg i).edgeSet J.cycle.edgeSet :=
      (W.circle_edges_unused k).symm.mono_left (W.leg_edges_in_spanning i)
    rw [← J.image_eq_boundary] at ht
    have hz : f t ∈ D.drawing.pathImage (W.leg i) ∩ D.drawing.cycleImage J.cycle :=
      ⟨himg ▸ ⟨t,rfl⟩,ht⟩
    rw [drawing_path_cycle_inter_of_edge_disjoint _ _ _ hdis] at hz
    obtain ⟨z,hz,hp⟩ := hz
    exact ⟨z,hz.2,hp⟩
  obtain ⟨u₀,hu₀,hfu₀⟩ := vert b l₀ ((hB _).mpr (Or.inl rfl))
  obtain ⟨u₁,hu₁,hfu₁⟩ := vert a l₁ ((hA _).mpr (Or.inl rfl))
  obtain ⟨v₀,hv₀,hfv₀⟩ := vert a r₀ ((hA _).mpr (Or.inr rfl))
  obtain ⟨v₁,hv₁,hfv₁⟩ := vert b r₁ ((hB _).mpr (Or.inr rfl))
  obtain ⟨P,hP,hPs,hPf,hPv,hPe,hPi⟩ := D.drawing.graphPath_realize_arc_interval
    (W.leg i) (W.leg_edges_local i) f hf himg l₀ l₁ hL u₀ u₁ hfu₀ hfu₁
  obtain ⟨Q,hQ,hQs,hQf,hQv,hQe,hQi⟩ := D.drawing.graphPath_realize_arc_interval
    (W.leg i) (W.leg_edges_local i) f hf himg r₀ r₁ hR v₀ v₁ hfv₀ hfv₁
  have hDis : Disjoint (D.drawing.pathImage P) (D.drawing.pathImage Q) := by
    rw [hPi,hQi]
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    obtain rfl := hf he
    exact not_le_of_gt hM (ht.1.trans hs.2)
  have proper (S : GraphPath G) (s t : UnitInterval)
      (hI : D.drawing.pathImage S = f '' Icc s t)
      (hss : D.drawing.vertexPoint S.start = f s)
      (htt : D.drawing.vertexPoint S.finish = f t)
      (ho : f '' Ioo s t ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk) :
      D.drawing.pathInterior S ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk := by
    intro z hz
    obtain ⟨k,hk,hfz⟩ := hI ▸ hz.1
    refine ho ⟨k,⟨lt_of_le_of_ne hk.1 ?_,lt_of_le_of_ne hk.2 ?_⟩,hfz⟩
    · rintro rfl
      exact hz.2 (Or.inl (hfz.symm.trans hss.symm))
    · rintro rfl
      exact hz.2 (Or.inr (hfz.symm.trans htt.symm))
  refine ⟨P,Q,hP,hQ,hPe,hQe,hPv,hQv,hDis,by rw [hPi,hQi,← hExact],
    hPs.symm ▸ hu₀,hPf.symm ▸ hu₁,hQs.symm ▸ hv₀,hQf.symm ▸ hv₁,?_,?_⟩
  · exact proper P l₀ l₁ hPi ((congrArg D.drawing.vertexPoint hPs).trans hfu₀)
      ((congrArg D.drawing.vertexPoint hPf).trans hfu₁) hopL
  · exact proper Q r₀ r₁ hQi ((congrArg D.drawing.vertexPoint hQs).trans hfv₀)
      ((congrArg D.drawing.vertexPoint hQf).trans hfv₁) hopR

#print axioms DryWell.actual_vertical_arm_paths

/-- An injective parametrization from the original start to finish meets
the physical graph vertices in increasing index order. -/
theorem LocalDrawing.graphPath_vertex_params_strictMono {G : FiniteMultigraph}
    (d : LocalDrawing G) (P : GraphPath G) (hl : P.edgeSet ⊆ d.localEdges)
    (f : Path (d.vertexPoint P.start) (d.vertexPoint P.finish))
    (hf : Function.Injective f) (himg : range f = d.pathImage P)
    (t : Fin (P.length+1) → UnitInterval)
    (ht : ∀ i, f (t i) = d.vertexPoint (P.vertex i)) : StrictMono t := by
  intro i j hij
  have hijv : i.val < j.val := hij
  have hjpos : 0 < j.val := by omega
  have htz : 0 < t j := by
    refine lt_of_le_of_ne (t j).property.1 ?_
    intro h
    have he := (f.source.symm.trans (congrArg f h)).trans (ht j)
    have hEq : (0 : Fin (P.length+1)) = j := P.vertex_injective (d.vertex_injective he)
    have h₂ := congrArg Fin.val hEq
    simp at h₂
    omega
  obtain ⟨Q,_,hQs,hQf,hQv,hQe,hQImg⟩ := d.graphPath_realize_arc_interval P hl f hf himg
    0 (t j) htz P.start (P.vertex j) f.source.symm (ht j).symm
  obtain ⟨a,b,hab,_,hends,hSupp⟩ := P.support_closed_interval Q hQv hQe
  have hji : P.vertex i ∈ Q.vertexSet := by
    apply (hSupp i).mpr
    rcases hends with h | h
    · have ha : a = 0 := P.vertex_injective (h.1.trans hQs)
      have hb : b = j := P.vertex_injective (h.2.trans hQf)
      subst a; subst b
      exact ⟨Nat.zero_le _,hijv.le⟩
    · have ha : a = j := P.vertex_injective (h.1.trans hQf)
      have hb : b = 0 := P.vertex_injective (h.2.trans hQs)
      subst a; subst b
      exact (Nat.not_le_of_gt hjpos hab).elim
  have hxy := (d.vertex_mem_pathImage_iff Q _).mpr hji
  rw [hQImg] at hxy
  obtain ⟨u,hu,he⟩ := hxy
  have hEq : u = t i := hf (he.trans (ht i).symm)
  have htne : t i ≠ t j := fun h => (ne_of_lt hij) (P.vertex_injective
    (d.vertex_injective ((ht i).symm.trans ((congrArg f h).trans (ht j)))))
  exact lt_of_le_of_ne (hEq ▸ hu.2) htne

/-- The two geometric contacts of an oriented drawn leg agree, in order,
with the corresponding original graph-path indices. -/
theorem DryWell.leg_contact_points_match_graph_indices {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i : Fin W.legCount) (k : Fin w)
    (f : Path (D.drawing.vertexPoint (W.leg i).start) (D.drawing.vertexPoint (W.leg i).finish))
    (hf : Function.Injective f) (himg : range f = D.drawing.pathImage (W.leg i))
    (l r : UnitInterval) (hlr : l < r)
    (hfC : ∀ t, f t ∈ (W.cycles.circle k).disk.boundary ↔ t = l ∨ t = r)
    (a b : Fin ((W.leg i).length+1)) (hab : a.val < b.val)
    (hC : ∀ t, (W.leg i).vertex t ∈ (W.cycles.circle k).cycle.vertexSet ↔ t = a ∨ t = b) :
    f l = D.drawing.vertexPoint ((W.leg i).vertex a) ∧
      f r = D.drawing.vertexPoint ((W.leg i).vertex b) := by
  classical
  have ex (u : Fin ((W.leg i).length+1)) :
      ∃ c : UnitInterval, f c = D.drawing.vertexPoint ((W.leg i).vertex u) := by
    change _ ∈ range f
    exact himg.symm ▸ (show D.drawing.vertexPoint ((W.leg i).vertex u) ∈
      D.drawing.pathImage (W.leg i) from Or.inl ⟨_,⟨u,rfl⟩,rfl⟩)
  choose t ht using ex
  have hmono := D.drawing.graphPath_vertex_params_strictMono (W.leg i)
    (W.leg_edges_local i) f hf himg t ht
  have htab := hmono (show a < b from hab)
  have ha : t a = l ∨ t a = r := (hfC _).mp ((ht a).symm ▸
    ((W.cycles.circle k).mem_boundary_iff_vertex _).mpr ((hC a).mpr (Or.inl rfl)))
  have hb : t b = l ∨ t b = r := (hfC _).mp ((ht b).symm ▸
    ((W.cycles.circle k).mem_boundary_iff_vertex _).mpr ((hC b).mpr (Or.inr rfl)))
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha,hb] at htab
  · exact (lt_irrefl _ htab).elim
  · exact ⟨ha ▸ ht a,hb ▸ ht b⟩
  · exact (lt_irrefl _ (htab.trans hlr)).elim
  · exact (lt_irrefl _ htab).elim

#print axioms LocalDrawing.graphPath_vertex_params_strictMono
#print axioms DryWell.leg_contact_points_match_graph_indices
end Q23.Repair
