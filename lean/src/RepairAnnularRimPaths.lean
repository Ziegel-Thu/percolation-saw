import RepairAnnularBoundaryFrame
open Set
namespace Q23.Repair.AnnularSlit
noncomputable section
private abbrev F := Q23.External.planeHomeomorph

theorem original_arc_of_path {p q : Plane} (P : Path p q) (hP : Function.Injective P) :
    Schoenflies.IsArcBetween (F ⁻¹' range P) (F.symm p) (F.symm q) := by
  let k : ℝ → UnitInterval := fun x => ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hk : Continuous k := Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hki (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : k x = ⟨x,hx⟩ := by
    apply Subtype.ext
    simp [k, min_eq_right hx.2, max_eq_right hx.1]
  refine ⟨fun x => F.symm (P (k x)), (F.symm.continuous.comp (P.continuous.comp hk)).continuousOn, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h; change F.symm (P (k x)) = F.symm (P (k y)) at h; rw [hki x hx,hki y hy] at h; exact congrArg Subtype.val (hP (F.symm.injective h))
  · ext z; constructor
    · rintro ⟨x,hx,rfl⟩; change F (F.symm _) ∈ range P; rw [F.apply_symm_apply]; exact mem_range_self _
    · rintro ⟨t,ht⟩
      refine ⟨t.val,t.property,?_⟩
      change F.symm (P (k t.val)) = z
      rw [hki t.val t.property,ht,F.symm_apply_apply]
  · have e : k 0 = 0 := Subtype.ext (by norm_num [k])
    change F.symm (P (k 0)) = F.symm p
    rw [e,P.source]
  · have e : k 1 = 1 := Subtype.ext (by norm_num [k])
    change F.symm (P (k 1)) = F.symm q
    rw [e,P.target]

theorem two_physical_rim_paths (D : JordanDisk) {p q : Plane}
    (hp : p ∈ D.boundary) (hq : q ∈ D.boundary) (hpq : p ≠ q) :
    ∃ A B : Path p q, Function.Injective A ∧ Function.Injective B ∧
       range A ∪ range B = D.boundary ∧ range A ∩ range B = {p,q} := by
  have hp' : F.symm p ∈ F ⁻¹' D.boundary := by change F (F.symm p) ∈ D.boundary; rwa [F.apply_symm_apply]
  have hq' : F.symm q ∈ F ⁻¹' D.boundary := by change F (F.symm q) ∈ D.boundary; rwa [F.apply_symm_apply]
  obtain ⟨X,Y,hX,hY,hXY,hmeet⟩ := D.boundary_isJordanCurve.two_arcs hp' hq' (fun h => hpq (F.symm.injective h))
  have fX : F ⁻¹' (F.symm ⁻¹' X) = X := by ext x; change F.symm (F x) ∈ X ↔ _; rw [F.symm_apply_apply]
  have fY : F ⁻¹' (F.symm ⁻¹' Y) = Y := by ext x; change F.symm (F x) ∈ Y ↔ _; rw [F.symm_apply_apply]
  obtain ⟨A,hA,eA⟩ := path_of_original_arc (S := F.symm ⁻¹' X) (fX.symm ▸ hX)
  obtain ⟨B,hB,eB⟩ := path_of_original_arc (S := F.symm ⁻¹' Y) (fY.symm ▸ hY)
  refine ⟨A,B,hA,hB,?_,?_⟩
  · rw [eA,eB,← preimage_union,hXY,← preimage_comp]; simp [Function.comp_def]
  · rw [eA,eB,← preimage_inter,hmeet]; ext x; simp only [mem_preimage,mem_insert_iff,mem_singleton_iff,F.symm.injective.eq_iff]

theorem path_open_range_connected {p q : Plane} (P : Path p q) (hi : Function.Injective P) :
    IsConnected (range P \ {p,q}) := by
  rw [show range P \ {p,q} = P '' Ioo (0 : UnitInterval) 1 by
    ext x; constructor
    · rintro ⟨⟨t,rfl⟩,hne⟩
      refine ⟨t,⟨?_,?_⟩,rfl⟩
      · refine lt_of_le_of_ne t.property.1 ?_
        intro h
        exact hne (Or.inl ((congrArg (fun x => P x) h.symm).trans P.source))
      · refine lt_of_le_of_ne t.property.2 ?_
        intro h
        exact hne (Or.inr ((congrArg (fun x => P x) h).trans P.target))
    · rintro ⟨t,ht,rfl⟩
      refine ⟨mem_range_self t,?_⟩
      rintro (h|h)
      · exact (ne_of_gt ht.1) (hi (h.trans P.source.symm))
      · exact (ne_of_lt ht.2) (hi (h.trans P.target.symm))]
  have h : (0 : UnitInterval) < 1 := by change (0 : ℝ) < 1; norm_num
  exact (isConnected_Ioo h).image _ P.continuous.continuousOn

#print axioms original_arc_of_path
#print axioms two_physical_rim_paths
end
end Q23.Repair.AnnularSlit
