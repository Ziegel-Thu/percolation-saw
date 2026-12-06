import RepairAnnularMarkedBoundary
import RepairAnnularExactCrosscutSides

open Set
namespace Q23.Repair.AnnularSlit
noncomputable section

/-- Four literal oriented paths with named corners and no meetings
except at their endpoints yield exactly the square boundary identifications. -/
def FourArcBoundary.ofPaths (D : JordanDisk) (v : Fin 4 ↪ Plane)
    (P : ∀ i : Fin 4, Path (v i) (v (i+1)))
    (hi : ∀ i, Function.Injective (P i))
    (hc : (⋃ i, range (P i)) = D.boundary)
    (meet : ∀ i j : Fin 4, i ≠ j → ∀ t u : UnitInterval,
      P i t = P j u → (t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1)) :
    FourArcBoundary D where
  side := fun i => P i
  cont := fun i => (P i).continuous
  cover := hc
  fibers := by
    intro i j t u
    constructor
    · intro h
      by_cases hij : i = j
      · subst j
        exact Or.inl ⟨rfl,hi i h⟩
      · obtain ⟨ht,hu⟩ := meet i j hij t u h
        rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
        · rw [(P i).source,(P j).source] at h
          exact (hij (v.injective h)).elim
        · rw [(P i).source,(P j).target] at h
          exact Or.inr (Or.inr ⟨(v.injective h).symm,rfl,rfl⟩)
        · rw [(P i).target,(P j).source] at h
          exact Or.inr (Or.inl ⟨v.injective h,rfl,rfl⟩)
        · rw [(P i).target,(P j).target] at h
          exact (hij (add_right_cancel (v.injective h))).elim
    · rintro (⟨rfl,rfl⟩ | ⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩)
      · rfl
      · rw [(P i).target,(P j).source,h]
      · rw [(P i).source,(P j).target,h]

/-- For a plane arc, its given orientation can be represented by a
genuine injective Path, with the exact original range. -/
theorem path_of_original_arc {S : Set Plane} {p q : Plane}
    (h : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' S)
      (Q23.External.planeHomeomorph.symm p) (Q23.External.planeHomeomorph.symm q)) :
    ∃ P : Path p q, Function.Injective P ∧ range P = S := by
  let F := Q23.External.planeHomeomorph
  obtain ⟨f,hfc,hfi,hfr,hf0,hf1⟩ := h
  let P : Path p q :=
    ⟨⟨fun t => F (f t.val),F.continuous.comp (hfc.comp_continuous continuous_subtype_val
      (fun t => t.property))⟩,
      by change F (f 0) = p; rw [hf0,F.apply_symm_apply],
      by change F (f 1) = q; rw [hf1,F.apply_symm_apply]⟩
  refine ⟨P,?_,?_⟩
  · intro t u he
    exact Subtype.ext (hfi t.property u.property (F.injective he))
  · ext w
    constructor
    · rintro ⟨t,rfl⟩
      change F (f t.val) ∈ S
      have hh : f t.val ∈ f '' Set.Icc (0 : ℝ) 1 := ⟨t.val,t.property,rfl⟩
      rw [hfr] at hh
      exact hh
    · intro hw
      have hh : F.symm w ∈ F ⁻¹' S := by change F (F.symm w) ∈ S; rwa [F.apply_symm_apply]
      rw [← hfr] at hh
      obtain ⟨t,ht,he⟩ := hh
      exact ⟨⟨t,ht⟩,(congrArg F he).trans (F.apply_symm_apply _)⟩

#print axioms FourArcBoundary.ofPaths
#print axioms path_of_original_arc
end
end Q23.Repair.AnnularSlit
