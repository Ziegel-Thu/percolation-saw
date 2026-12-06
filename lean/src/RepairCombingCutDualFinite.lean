import RepairCombingCutDualAtomicFaces

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- A finite actual polygonal overlay leaves a point in its exterior. -/
theorem exists_away_from_overlay (full : List Piece) : ∃ z : GeoPlane, z ∉ cover full := by
  obtain ⟨u,hu,_⟩ := Schoenflies.Plane.exists_isDirection_det_ne_zero (S := ∅) Set.finite_empty
  obtain ⟨R,hR⟩ := (isCompact_cover full).isBounded.subset_closedBall (0 : GeoPlane)
  refine ⟨(|R|+1) • u,?_⟩
  intro hm
  have hb := hR hm
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,hu,mul_one,
    abs_of_pos (by positivity : 0 < |R|+1)] at hb
  linarith [le_abs_self R]

theorem overlayFace_nonempty (full : List Piece) : Nonempty (OverlayFace full) := by
  obtain ⟨z,hz⟩ := exists_away_from_overlay full
  exact ⟨OverlayFace.atPoint z hz⟩

/-- Any nonbase face in the connected true dual is accounted for by a
window of one of the finitely many actual atomic pieces. The two
canonical sides per piece are enough, regardless of where the generic
two-leg proof happened to cross it. -/
theorem overlayFace_finite (full : List Piece) (clean : CleanAtomicOverlay full) :
    Finite (OverlayFace full) := by
  classical
  letI : Nonempty (OverlayFace full) := overlayFace_nonempty full
  let root : OverlayFace full := Classical.choice (overlayFace_nonempty full)
  obtain ⟨dir,hd,hlev⟩ := exists_direction_hgt_ne full clean.nondeg
  let P := {p : Piece // p ∈ full}
  have hPair (p : P) := atomic_facePair_all_windows clean dir hd hlev p.val p.property
  let L (p : P) : OverlayFace full := (hPair p).choose
  let R (p : P) : OverlayFace full := (hPair p).choose_spec.choose
  have putative (U : OverlayFace full) :
      U = root ∨ ∃ p : P, U = L p ∨ U = R p := by
    by_cases hu : U = root
    · exact Or.inl hu
    · obtain ⟨w⟩ := (overlay_dual_connected full clean) U root
      have hn : ¬ w.Nil := fun h => hu h.eq
      obtain ⟨_,dr,W,hW⟩ := w.adj_snd hn
      let p : P := ⟨(W.a,W.b),W.piece_mem⟩
      rcases (hPair p).choose_spec.choose_spec dr W rfl rfl with h|h
      · rcases hW with h'|h'
        · exact Or.inr ⟨p,Or.inl (h'.1.trans h.1)⟩
        · exact Or.inr ⟨p,Or.inr (h'.1.trans h.2)⟩
      · rcases hW with h'|h'
        · exact Or.inr ⟨p,Or.inr (h'.1.trans h.1)⟩
        · exact Or.inr ⟨p,Or.inl (h'.1.trans h.2)⟩
  haveI : Finite P := full.finite_toSet
  let f : Unit ⊕ (P × Bool) → OverlayFace full
    | .inl _ => root
    | .inr (p,e) => if e then L p else R p
  apply Finite.of_surjective f
  intro U
  rcases putative U with h | ⟨p,h|h⟩
  · exact ⟨.inl (),h.symm⟩
  · exact ⟨.inr (p,true),by simpa [f] using h.symm⟩
  · exact ⟨.inr (p,false),by simpa [f] using h.symm⟩

end Q23.Repair
#print axioms Q23.Repair.overlayFace_finite
