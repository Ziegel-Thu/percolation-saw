import RepairCombingCutAtomicLeafFace

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- Every original vertex incidence of a clean labelled atomic drawing
has a real face rotation, including isolated vertices and leaves.
This certificate is a theorem of the geometry, not an input of the
planar decomposition. -/
theorem LabelledAtomicDrawing.atomic_rotation
    {G : FiniteMultigraph} {full : List Piece} (A : LabelledAtomicDrawing G full)
    (clean : CleanAtomicOverlay full)
    (left right : G.Edge → OverlayFace full)
    (correct : ∀ (e : G.Edge) (u : GeoPlane) (K : EdgeSideWindow full u),
      K.a = (A.labels e).val.1 → K.b = (A.labels e).val.2 →
      (OverlayFace.minus K = left e ∧ OverlayFace.plus K = right e) ∨
      (OverlayFace.minus K = right e ∧ OverlayFace.plus K = left e)) :
    ∀ v : G.Vertex, IsEmpty (PrimalIncidentDart G v) ∨ Nonempty (DualFaceRotation left right v) := by
  classical
  obtain ⟨u,hu,hlev⟩ := exists_direction_hgt_ne full clean.nondeg
  intro v
  rcases isEmpty_or_nonempty (PrimalIncidentDart G v) with h|h
  · exact Or.inl h
  · obtain ⟨k⟩ := h
    let e := A.dartEquiv clean v
    let P := e k
    let x := A.point v
    have hx : x ∈ cover full :=
      mem_cover P.property.1 (P.segment_eq ▸ left_mem_segment ℝ x P.farEnd)
    obtain ⟨radius,hR⟩ := exists_isLocalRadius Set.finite_empty (by simp : cover full = ∅ ∪ cover full) hx
    obtain ⟨map,hMap⟩ := atomicIncident_direction_bijective clean P
    let f := e.trans map
    have hMap' (j : PrimalIncidentDart G v) : (f j).val = dir ((e j).farEnd-x) := hMap (e j)
    have fi : (localDirs (cover full) x).Finite :=
      localDirs_finite Set.finite_empty (by simp : cover full = ∅ ∪ cover full) x
    letI : Finite (localDirs (cover full) x) := fi
    letI : Finite (PrimalIncidentDart G v) := Finite.of_injective f f.injective
    letI : Fintype (PrimalIncidentDart G v) := Fintype.ofFinite _
    let n := Fintype.card (PrimalIncidentDart G v)
    have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨k⟩
    have hc : Nat.card (localDirs (cover full) x) = n := by
      rw [← Nat.card_congr f,Nat.card_eq_fintype_card]
    by_cases hone : n = 1
    · let only : Fin 1 ≃ PrimalIncidentDart G v := (Fintype.equivFinOfCardEq hone).symm
      have hall (j : PrimalIncidentDart G v) : j = only 0 := by
        have hh : only.symm j = 0 := Subsingleton.elim _ _
        exact (only.apply_symm_apply j).symm.trans (congrArg only hh)
      let j := only 0
      let Q := e j
      let d := dir (Q.farEnd-x)
      have hj : (f j).val = d := hMap' j
      have hD : localDirs (cover full) x = {d} := by
        ext z
        constructor
        · intro hz
          obtain ⟨p,hp⟩ := f.surjective ⟨z,hz⟩
          rw [hall p] at hp
          exact (congrArg Subtype.val hp).symm.trans hj
        · rintro (rfl : z = d)
          exact hj ▸ (f j).property
      obtain ⟨s,W,hs,hsr,hA,hB,hpos,_,hdet⟩ := atomicIncident_short_window clean Q radius hR.pos u hu hlev
      have hray : IsDirection d := isDirection_of_mem_localDirs (hj ▸ (f j).property)
      have hsame := leaf_radial_window_faces_equal hR hD hray W hpos hs hsr hdet
      have hL := correct j.val.1 u W hA hB
      have lr : left j.val.1 = right j.val.1 := by
        rcases hL with h|h
        · exact h.1.symm.trans (hsame.trans h.2)
        · exact h.2.symm.trans (hsame.symm.trans h.1)
      refine Or.inr ⟨⟨0,only,fun _ => left j.val.1,?_⟩⟩
      intro i
      have hi : i = 0 := by apply Fin.ext; have := i.isLt; omega
      subst i
      exact Or.inl ⟨rfl,lr.symm⟩
    · have hcard : Nat.card (localDirs (cover full) x) = n-1+1 := by rw [hc]; omega
      have hgt : 0 < n-1 := by omega
      have make (j : PrimalIncidentDart G v) :
          ∃ D : DartSectorWindows full x (f j).val radius,
            (left j.val.1 = OverlayFace.plus D.cw ∧ right j.val.1 = OverlayFace.plus D.ccw) ∨
            (right j.val.1 = OverlayFace.plus D.cw ∧ left j.val.1 = OverlayFace.plus D.ccw) := by
        rw [hMap' j]
        exact atomicIncident_radial_windows clean (e j) radius hR.pos u hu hlev
          (left j.val.1) (right j.val.1) (correct j.val.1)
      choose W hW using make
      exact Or.inr (dualRotation_of_actual_radial_windows full v x radius hR fi (n-1) hgt hcard
        f W left right hW)

end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.atomic_rotation
