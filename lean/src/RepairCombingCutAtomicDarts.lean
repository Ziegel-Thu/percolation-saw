import RepairCombingCutSectorRotation

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

def AtomicIncident (full : List Piece) (x : GeoPlane) :=
  {P : Piece // P ∈ full ∧ (P.1 = x ∨ P.2 = x)}

noncomputable def AtomicIncident.farEnd {full : List Piece} {x : GeoPlane}
    (P : AtomicIncident full x) : GeoPlane := by
  classical
  exact if P.val.1 = x then P.val.2 else P.val.1

theorem AtomicIncident.farEnd_ne {full : List Piece} {x : GeoPlane}
    (clean : CleanAtomicOverlay full) (P : AtomicIncident full x) :
    P.farEnd ≠ x := by
  classical
  unfold AtomicIncident.farEnd
  split
  · rename_i h
    exact fun hn => clean.nondeg P.val P.property.1 (h.trans hn.symm)
  · assumption

theorem AtomicIncident.segment_eq {full : List Piece} {x : GeoPlane}
    (P : AtomicIncident full x) :
    segment ℝ x P.farEnd = P.val.seg := by
  classical
  unfold AtomicIncident.farEnd
  split
  · rename_i h
    exact congrArg (fun p => segment ℝ p P.val.2) h.symm
  · rename_i h
    exact (congrArg (fun p => segment ℝ p P.val.1) (P.property.2.resolve_left h).symm).trans
      (segment_symm ℝ _ _)

theorem AtomicIncident.openSegment_eq {full : List Piece} {x : GeoPlane}
    (P : AtomicIncident full x) :
    openSegment ℝ x P.farEnd = openSegment ℝ P.val.1 P.val.2 := by
  classical
  unfold AtomicIncident.farEnd
  split
  · rename_i h
    exact congrArg (fun p => openSegment ℝ p P.val.2) h.symm
  · rename_i h
    exact (congrArg (fun p => openSegment ℝ p P.val.1) (P.property.2.resolve_left h).symm).trans
      (openSegment_symm ℝ _ _)

theorem radial_point_in_openSegment {x z : GeoPlane} (hne : z ≠ x)
    {s : ℝ} (hs : 0 < s) (hL : s < dist x z) :
    x+s • dir (z-x) ∈ openSegment ℝ x z := by
  rw [openSegment_eq_image']
  let t := s / dist x z
  have hd : 0 < dist x z := dist_pos.2 hne.symm
  have hm := div_mul_cancel₀ s hd.ne'
  refine ⟨t,⟨div_pos hs hd,(div_lt_one hd).2 hL⟩,?_⟩
  have eq : z-x = dist x z • dir (z-x) := by
    rw [dist_eq_norm',smul_norm_dir (sub_ne_zero.2 hne)]
  calc
    x + t • (z-x) = x + t • (dist x z • dir (z-x)) := by rw [← eq]
    _ = x+s • dir (z-x) := by rw [smul_smul,show t * dist x z = s from hm]

theorem endpoint_or_interior {P : Piece} {x : GeoPlane} (h : x ∈ P.seg) :
    (P.1 = x ∨ P.2 = x) ∨ x ∈ openSegment ℝ P.1 P.2 := by
  obtain ⟨t,h0,h1,rfl,_⟩ := exists_param_of_mem_segment h
  rcases eq_or_lt_of_le h0 with hh | hh
  · exact Or.inl (Or.inl (by rw [← hh,AffineMap.lineMap_apply_zero]))
  · rcases eq_or_lt_of_le h1 with ht | ht
    · exact Or.inl (Or.inr (by rw [ht,AffineMap.lineMap_apply_one]))
    · exact Or.inr (by rw [openSegment_eq_image_lineMap]; exact ⟨t,⟨hh,ht⟩,rfl⟩)

theorem point_not_in_atomic_interior {full : List Piece} {x : GeoPlane}
    (clean : CleanAtomicOverlay full) (base : AtomicIncident full x) (P : Piece) (hP : P ∈ full) :
    x ∉ openSegment ℝ P.1 P.2 := by
  intro hX
  by_cases he : P = base.val
  · subst P
    rcases base.property.2 with h|h
    · exact clean.nondeg _ base.property.1 ((left_mem_openSegment_iff).mp
        (Eq.mpr (congrArg (fun y : GeoPlane => y ∈ openSegment ℝ base.val.1 base.val.2) h) hX))
    · exact clean.nondeg _ base.property.1 ((right_mem_openSegment_iff).mp
        (Eq.mpr (congrArg (fun y : GeoPlane => y ∈ openSegment ℝ base.val.1 base.val.2) h) hX))
  · apply Set.disjoint_left.mp (clean.interiors_avoid P hP base.val base.property.1 he) hX
    rcases base.property.2 with h|h
    · exact Eq.mp (congrArg (fun y : GeoPlane => y ∈ base.val.seg) h) (left_mem_segment ℝ _ _)
    · exact Eq.mp (congrArg (fun y : GeoPlane => y ∈ base.val.seg) h) (right_mem_segment ℝ _ _)

/-- At any actual endpoint in a clean atomic overlay, the original
incident pieces and the real outgoing directions are in bijection. -/
theorem atomicIncident_direction_bijective {full : List Piece} {x : GeoPlane}
    (clean : CleanAtomicOverlay full) (base : AtomicIncident full x) :
    ∃ f : AtomicIncident full x ≃ localDirs (cover full) x,
      ∀ P, (f P).val = dir (P.farEnd-x) := by
  classical
  have hS : cover full = (∅ : Set GeoPlane) ∪ cover full := by simp
  obtain ⟨r,hr,good,empty⟩ := exists_pos_goodRadius Set.finite_empty full x
  have hl := pieceDirs_subset_localDirs hS hr good
  have hr' := localDirs_subset_pieceDirs hS hr good empty
  have m (P : AtomicIncident full x) : dir (P.farEnd-x) ∈ pieceDirs full x := by
    refine ⟨P.val,P.property.1,?_ ,?_⟩
    · rw [← P.segment_eq]
      exact left_mem_segment ℝ _ _
    · unfold AtomicIncident.farEnd
      split
      · exact Or.inr ⟨by simpa only [AtomicIncident.farEnd,if_pos ‹_›] using P.farEnd_ne clean,rfl⟩
      · exact Or.inl ⟨‹_›,rfl⟩
  let f (P : AtomicIncident full x) : localDirs (cover full) x := ⟨dir (P.farEnd-x),hl (m P)⟩
  have hinj : Function.Injective f := by
    intro P Q he
    apply Subtype.ext
    by_contra h
    have he' : dir (P.farEnd-x) = dir (Q.farEnd-x) := congrArg Subtype.val he
    let s := min (dist x P.farEnd) (dist x Q.farEnd) / 2
    have hs : 0 < s := half_pos (lt_min (dist_pos.2 (P.farEnd_ne clean).symm)
      (dist_pos.2 (Q.farEnd_ne clean).symm))
    have hP : s < dist x P.farEnd := by have := min_le_left (dist x P.farEnd) (dist x Q.farEnd); dsimp [s] at hs ⊢; linarith
    have hQ : s < dist x Q.farEnd := by have := min_le_right (dist x P.farEnd) (dist x Q.farEnd); dsimp [s] at hs ⊢; linarith
    have p := radial_point_in_openSegment (P.farEnd_ne clean) hs hP
    have q := radial_point_in_openSegment (Q.farEnd_ne clean) hs hQ
    rw [P.openSegment_eq] at p
    rw [Q.openSegment_eq,← he'] at q
    exact Set.disjoint_left.mp (clean.interiors_avoid P.val P.property.1 Q.val Q.property.1 h)
      p (openSegment_subset_segment ℝ _ _ q)
  have hsurj : Function.Surjective f := by
    intro u
    obtain ⟨P,hP,hx,hdir⟩ := hr' u.property
    have hEnds := (endpoint_or_interior hx).resolve_right (point_not_in_atomic_interior clean base P hP)
    let Q : AtomicIncident full x := ⟨P,hP,hEnds⟩
    refine ⟨Q,Subtype.ext ?_⟩
    change dir (Q.farEnd-x) = u.val
    unfold AtomicIncident.farEnd
    rcases hdir with ⟨hA,h⟩|⟨hB,h⟩
    · simp [Q,hA,h]
    · have he : P.1 = x := hEnds.resolve_right hB
      simp [Q,he,h]
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun P => rfl⟩

end Q23.Repair
#print axioms Q23.Repair.atomicIncident_direction_bijective
