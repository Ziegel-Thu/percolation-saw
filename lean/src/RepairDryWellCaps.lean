import RepairNestedCrosscutCaps

open Set
namespace Q23.Repair

private theorem path_schoenflies_arc_cap {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) :
    Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' range f)
      (Q23.External.planeHomeomorph.symm x) (Q23.External.planeHomeomorph.symm y) := by
  let F := Q23.External.planeHomeomorph
  let proj := Set.projIcc (0 : ℝ) 1 (by norm_num)
  let g := F.symm ∘ f ∘ proj
  refine ⟨g,(F.symm.continuous.comp (f.continuous.comp continuous_projIcc)).continuousOn,?_,?_,?_,?_⟩
  · intro x hx y hy h
    have hh := hf (F.symm.injective h)
    change proj x = proj y at hh
    exact congrArg Subtype.val ((Set.projIcc_of_mem _ hx).symm.trans
      (hh.trans (Set.projIcc_of_mem _ hy)))
  · ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      change F (F.symm (f (proj t))) ∈ range f
      rw [F.apply_symm_apply]
      exact ⟨proj t,rfl⟩
    · intro hw
      obtain ⟨t,ht⟩ : F w ∈ range f := hw
      refine ⟨t.val,t.property,?_⟩
      change F.symm (f (Set.projIcc _ _ _ t.val)) = _
      rw [Set.projIcc_of_mem _ t.property,ht,F.symm_apply_apply]
  · change F.symm (f (proj 0)) = _
    rw [show proj 0 = 0 from Subtype.ext (by simp [proj]),f.source]
  · change F.symm (f (proj 1)) = _
    rw [show proj 1 = 1 from Subtype.ext (by simp [proj]),f.target]

private theorem injective_subpath_cap {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) {a b : UnitInterval} (hab : a < b) :
    Function.Injective (f.subpath a b) := by
  intro s t h
  change f (Icc.convexComb a b s) = f (Icc.convexComb a b t) at h
  have he := congrArg Subtype.val (hf h)
  change (1 - s.val) * a.val + s.val * b.val =
    (1 - t.val) * a.val + t.val * b.val at he
  have hp : 0 < b.val - a.val := sub_pos.mpr hab
  have hm : (s.val - t.val) * (b.val - a.val) = 0 := by linarith only [he]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hp.ne'))

/-- Cut a genuine Jordan disk by an actual trimmed injective path,
without making a polygonality assumption. -/
theorem JordanDisk.cut_at_path_interval (K : JordanDisk)
    {x y : Plane} (f : Path x y) (hf : Function.Injective f) {a b : UnitInterval}
    (hab : a < b) (ha : f a ∈ K.boundary) (hb : f b ∈ K.boundary)
    (hi : f '' Ioo a b ⊆ K.openDisk) :
    Nonempty (ClosedDiskCrosscutSides K (f '' Icc a b)) := by
  rw [← f.range_subpath_of_le a b hab.le]
  apply K.exists_closedCrosscutSides _ _ _ ha hb (fun h => hab.ne (hf h))
    (path_schoenflies_arc_cap (f.subpath a b) (injective_subpath_cap f hf hab))
  rw [f.range_subpath_of_le a b hab.le]
  rintro _ ⟨⟨s,hs,rfl⟩,hn⟩
  have hs₀ : s ≠ a := fun h => hn (Or.inl (congrArg (fun s : UnitInterval => f s) h))
  have hs₁ : s ≠ b := fun h => hn (Or.inr (congrArg (fun s : UnitInterval => f s) h))
  exact hi ⟨s,⟨lt_of_le_of_ne hs.1 hs₀.symm,lt_of_le_of_ne hs.2 hs₁⟩,rfl⟩

#print axioms JordanDisk.cut_at_path_interval
/-- The literal cap inside a circle strictly above a leg's top:
the intersection of the closed ordinary side with the actual closed
nested disk is a Jordan disk. Its boundary uses the exact row and the
part of the original leg inside that circle. -/
theorem DryWell.circle_high_cap {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) (k : Fin w)
    (hk : (W.level i).val < k.val) :
    ∃ A : JordanDisk,
      A.closedDisk = (W.cycles.circle k).disk.closedDisk ∩ W.ordinarySide i ∧
      A.boundary = ((W.cycles.circle k).disk.boundary ∩ W.ordinarySide i) ∪
        ((W.cycles.circle k).disk.closedDisk ∩ D.drawing.pathImage (W.leg i)) := by
  let K := (W.cycles.circle k).disk
  let P := D.drawing.pathImage (W.leg i)
  obtain ⟨f,hf,himg,t,ht,l,r,hc,_⟩ := W.arm_contact_parameters i
  let a := l k hk
  let b := r k hk
  have hlt : a < t := (hc k hk).1
  have htr : t < b := (hc k hk).2.1
  have hab : a < b := hlt.trans htr
  have htK : f t ∈ K.openDisk := by
    apply W.cycles.nesting _ _ hk
    rw [(W.cycles.circle (W.level i)).disk.boundary_eq_closed_sdiff_open] at ht
    exact ht.1
  have hEnds (z : Plane) (hz : z ∈ D.disk.boundary) : z ∉ K.closedDisk := by
    intro h
    rw [D.disk.boundary_eq_closed_sdiff_open] at hz
    exact hz.2 (W.cycles_strictly_inside k h)
  have hC (s : UnitInterval) : f s ∈ K.boundary ↔ s = a ∨ s = b := (hc k hk).2.2 s
  have profile := K.path_sides_of_two_contacts f a b t hlt htr
    (hEnds _ (W.leg_start_on_boundary i)) (hEnds _ (W.leg_finish_on_boundary i)) htK hC
  let Q := range (f.subpath a b)
  have hqi : Q = f '' Icc a b := f.range_subpath_of_le a b hab.le
  have hQP : K.closedDisk ∩ P = Q := by
    change K.closedDisk ∩ D.drawing.pathImage (W.leg i) = Q
    rw [← himg,hqi]
    ext z
    constructor
    · rintro ⟨hz,⟨s,rfl⟩⟩
      have h := mt ((profile.2 s).mpr) (not_not_intro hz)
      refine ⟨s,⟨?_,?_⟩,rfl⟩
      · exact le_of_not_gt (fun h' => h (Or.inl h'))
      · exact le_of_not_gt (fun h' => h (Or.inr h'))
    · rintro ⟨s,hs,rfl⟩
      refine ⟨?_,⟨s,rfl⟩⟩
      by_contra hn
      rcases (profile.2 s).mp hn with h|h
      · exact (not_lt_of_ge hs.1) h
      · exact (not_lt_of_ge hs.2) h
  have hQint : Q \ {f a,f b} ⊆ K.openDisk := by
    rw [hqi]
    rintro _ ⟨⟨s,hs,rfl⟩,hnot⟩
    have hsa : s ≠ a := fun h => hnot (Or.inl (congrArg (fun s : UnitInterval => f s) h))
    have hsb : s ≠ b := fun h => hnot (Or.inr (congrArg (fun s : UnitInterval => f s) h))
    exact (profile.1 s).mpr ⟨lt_of_le_of_ne hs.1 hsa.symm,lt_of_le_of_ne hs.2 hsb⟩
  obtain ⟨B⟩ := K.exists_closedCrosscutSides Q (f a) (f b)
    ((hC a).mpr (Or.inl rfl)) ((hC b).mpr (Or.inr rfl)) (fun h => hab.ne (hf h))
    (path_schoenflies_arc_cap (f.subpath a b) (injective_subpath_cap f hf hab)) hQint
  obtain ⟨S⟩ := D.drawing.exists_drawn_closedCrosscutSides D.disk (W.leg i)
    (W.leg_nontrivial i) (W.leg_edges_local i) (W.leg_start_on_boundary i)
    (W.leg_finish_on_boundary i) (W.leg_interior_inside i)
  have hvisit : (K.openDisk ∩ P).Nonempty := ⟨f t,htK,show f t ∈ D.drawing.pathImage (W.leg i) from himg ▸ ⟨t,rfl⟩⟩
  have hcaps := S.match_nested_caps B (W.cycles_strictly_inside k) hQP hvisit
  let I := (W.cycles.circle ⟨0,W.w_positive⟩).disk
  have hI : I.openDisk ⊆ D.disk.closedDisk \ P := by
    intro x hx
    have hIn := W.cycles_strictly_inside ⟨0,W.w_positive⟩
      (show x ∈ I.closedDisk by obtain ⟨u,_,rfl⟩ := hx; exact ⟨u,rfl⟩)
    refine ⟨?_,fun h => disjoint_left.mp (W.leg_avoids_innermost_openDisk i) h hx⟩
    obtain ⟨u,_,rfl⟩ := hIn
    exact ⟨u,rfl⟩
  have hord := S.awaySide_eq_either I.openDisk_isConnected hI
  have finish (A Z : JordanDisk) (Arc : Set Plane)
      (hord : W.ordinarySide i = Z.closedDisk)
      (hAZ : K.closedDisk ∩ Z.closedDisk = A.closedDisk)
      (hB : A.boundary = Arc ∪ Q) (hArc : Arc ⊆ K.boundary) :
      ∃ A : JordanDisk, A.closedDisk = K.closedDisk ∩ W.ordinarySide i ∧
        A.boundary = (K.boundary ∩ W.ordinarySide i) ∪ (K.closedDisk ∩ P) := by
    refine ⟨A,by rw [hord,hAZ],?_⟩
    rw [hord,hQP]
    have hc : K.boundary ⊆ K.closedDisk := by rw [K.boundary_eq_closed_sdiff_open]; exact sdiff_subset
    have hA : A.boundary ⊆ A.closedDisk := by rw [A.boundary_eq_closed_sdiff_open]; exact sdiff_subset
    have hAk : A.openDisk ⊆ K.openDisk := by
      rw [← A.interior_closedDisk_eq_openDisk,← K.interior_closedDisk_eq_openDisk]
      exact interior_mono (hAZ.symm ▸ inter_subset_left)
    apply Subset.antisymm
    · intro z hz
      rcases (show z ∈ Arc ∪ Q from hB ▸ hz) with h|h
      · have hr : z ∈ K.closedDisk ∩ Z.closedDisk := hAZ.symm ▸ hA hz
        exact Or.inl ⟨hArc h,hr.2⟩
      · exact Or.inr h
    · rintro z (⟨hk,hz⟩|hz)
      · rw [A.boundary_eq_closed_sdiff_open]
        refine ⟨hAZ ▸ ⟨hc hk,hz⟩,?_⟩
        rw [K.boundary_eq_closed_sdiff_open] at hk
        exact fun h => hk.2 (hAk h)
      · exact hB.symm ▸ Or.inr hz
  change ∃ A : JordanDisk, A.closedDisk = K.closedDisk ∩ W.ordinarySide i ∧
    A.boundary = (K.boundary ∩ W.ordinarySide i) ∪ (K.closedDisk ∩ P)
  rcases hcaps with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hord with ⟨_,hs⟩|⟨_,hs⟩
  · exact finish _ _ _ hs h₂ B.second_boundary (B.boundary_union ▸ subset_union_right)
  · exact finish _ _ _ hs h₁ B.first_boundary (B.boundary_union ▸ subset_union_left)
  · exact finish _ _ _ hs h₂ B.first_boundary (B.boundary_union ▸ subset_union_left)
  · exact finish _ _ _ hs h₁ B.second_boundary (B.boundary_union ▸ subset_union_right)

#print axioms DryWell.circle_high_cap
end Q23.Repair
