import RepairDryWellSideStrip
import RepairStripBoundaryOrder

open Set
namespace Q23.Repair

/-- Each of the two actual arms of a nested leg is a genuine crosscut of
the enclosing side strip, between fixed (not freely relabeled) circle
contacts. This is the geometric input to the subsequent order argument. -/
theorem DryWell.nested_leg_strips_are_crosscuts {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) {i j : Fin W.legCount}
    (hij : i ≠ j) (hsub : W.ordinarySide j ⊆ W.ordinarySide i)
    (a b : Fin w) (hia : (W.level i).val < a.val) (hja : (W.level j).val < a.val)
    (hab : a.val < b.val) :
    ∃ R : JordanDisk,
      R.openDisk = openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
        interior (W.ordinarySide i) ∧
      R.boundary =
        (((W.cycles.circle b).disk.boundary ∩ W.ordinarySide i) ∪
          ((W.cycles.circle a).disk.boundary ∩ W.ordinarySide i)) ∪
        (closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
          D.drawing.pathImage (W.leg i)) ∧
      ∃ f : Path (D.drawing.vertexPoint (W.leg j).start) (D.drawing.vertexPoint (W.leg j).finish),
        Function.Injective f ∧ range f = D.drawing.pathImage (W.leg j) ∧
        ∃ l₀ l₁ r₀ r₁ : UnitInterval,
          f l₀ ∈ (W.cycles.circle b).disk.boundary ∧ f l₁ ∈ (W.cycles.circle a).disk.boundary ∧
          f r₀ ∈ (W.cycles.circle a).disk.boundary ∧ f r₁ ∈ (W.cycles.circle b).disk.boundary ∧
          l₀ < l₁ ∧ r₀ < r₁ ∧
          Disjoint (f '' Icc l₀ l₁) (f '' Icc r₀ r₁) ∧
          Nonempty (ClosedDiskCrosscutSides R (f '' Icc l₀ l₁)) ∧
          Nonempty (ClosedDiskCrosscutSides R (f '' Icc r₀ r₁)) := by
  obtain ⟨R,hRo,hRb⟩ := W.side_strip_boundary_exact i a b hia hab
  obtain ⟨f,hf,himg,l,r,hc,hs⟩ := W.arm_strips_in_open_annuli j
  let hjb := hja.trans hab
  obtain ⟨hl,hr,hla,hra,hd⟩ := hs a b hja hjb hab
  obtain ⟨S,_,_,hS,hSB,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk j
  have hLeg : D.drawing.pathImage (W.leg j) ⊆ W.ordinarySide i := by
    have hleg : D.drawing.pathImage (W.leg j) ⊆ S.boundary := hSB ▸ subset_union_right
    have hb : S.boundary ⊆ S.closedDisk := by rw [S.boundary_eq_closed_sdiff_open]; exact sdiff_subset
    have hSi : S.closedDisk ⊆ W.ordinarySide i := by rw [← hS]; exact hsub
    exact hleg.trans (hb.trans hSi)
  have pLeg (t : UnitInterval) : f t ∈ D.drawing.pathImage (W.leg j) := himg ▸ ⟨t,rfl⟩
  have b₀ := (hc b hjb (l b hjb)).mpr (Or.inl rfl)
  have a₁ := (hc a hja (l a hja)).mpr (Or.inl rfl)
  have a₂ := (hc a hja (r a hja)).mpr (Or.inr rfl)
  have b₃ := (hc b hjb (r b hjb)).mpr (Or.inr rfl)
  have onRleft {z} (hz : z ∈ (W.cycles.circle b).disk.boundary)
      (h : z ∈ W.ordinarySide i) : z ∈ R.boundary := hRb.symm ▸ Or.inl (Or.inl ⟨hz,h⟩)
  have onRright {z} (hz : z ∈ (W.cycles.circle a).disk.boundary)
      (h : z ∈ W.ordinarySide i) : z ∈ R.boundary := hRb.symm ▸ Or.inl (Or.inr ⟨hz,h⟩)
  have proper {u v : UnitInterval}
      (h : f '' Ioo u v ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk) :
      f '' Ioo u v ⊆ R.openDisk := by
    rintro z ⟨t,ht,rfl⟩
    have hband := h ⟨t,ht,rfl⟩
    have hDin : f t ∈ D.disk.openDisk := by
      apply W.cycles_strictly_inside b
      obtain ⟨q,_,hq⟩ := hband.1
      exact ⟨q,hq⟩
    have hBD : f t ∉ D.disk.boundary := by
      rw [D.disk.boundary_eq_closed_sdiff_open]
      exact fun h => h.2 hDin
    have in_leg (o : Fin W.legCount) (h : f t ∈ D.drawing.pathImage (W.leg o)) :
        f t ∈ D.drawing.pathInterior (W.leg o) := by
      refine ⟨h,?_⟩
      rintro (h|h)
      · exact hBD ((show f t = _ from h).symm ▸ W.leg_start_on_boundary o)
      · exact hBD ((mem_singleton_iff.mp h).symm ▸ W.leg_finish_on_boundary o)
    have hnot : f t ∉ D.drawing.pathImage (W.leg i) :=
      fun h => disjoint_left.mp (W.legs_internally_disjoint i j hij) (in_leg i h) (in_leg j (pLeg t))
    rw [hRo]
    exact ⟨hband,W.interior_of_side_point_off_leg i hDin (hLeg (pLeg t)) hnot⟩
  refine ⟨R,hRo,hRb,f,hf,himg,l b hjb,l a hja,r a hja,r b hjb,b₀,a₁,a₂,b₃,hl,hr,hd,?_,?_⟩
  · exact R.cut_at_path_interval f hf hl (onRleft b₀ (hLeg (pLeg _)))
      (onRright a₁ (hLeg (pLeg _))) (proper hla)
  · exact R.cut_at_path_interval f hf hr (onRright a₂ (hLeg (pLeg _)))
      (onRleft b₃ (hLeg (pLeg _))) (proper hra)

#print axioms DryWell.nested_leg_strips_are_crosscuts
end Q23.Repair
