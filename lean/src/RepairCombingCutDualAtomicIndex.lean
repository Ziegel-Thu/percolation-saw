import RepairCombingCutDualFinite

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- Each exact atomic piece can be assigned its two genuine incident
face components, and these assignments generate exactly the actual
topological dual (rather than a larger relation). -/
theorem overlay_dual_indices_and_windows
    (full : List Piece) (clean : CleanAtomicOverlay full) :
    ∃ L R : {P : Piece // P ∈ full} → OverlayFace full,
      (∀ (P : {P : Piece // P ∈ full}) (d : GeoPlane) (W : EdgeSideWindow full d),
         W.a = P.val.1 → W.b = P.val.2 →
         (OverlayFace.minus W = L P ∧ OverlayFace.plus W = R P) ∨
         (OverlayFace.minus W = R P ∧ OverlayFace.plus W = L P)) ∧
      ∀ U V : OverlayFace full, (OverlayFace.dual full).Adj U V ↔
        U ≠ V ∧ ∃ P : {P : Piece // P ∈ full},
          (U = L P ∧ V = R P) ∨ (U = R P ∧ V = L P) := by
  classical
  obtain ⟨dir,hd,hlev⟩ := exists_direction_hgt_ne full clean.nondeg
  let P := {p : Piece // p ∈ full}
  have hp (p : P) := atomic_facePair_all_windows clean dir hd hlev p.val p.property
  let L (p : P) := (hp p).choose
  let R (p : P) := (hp p).choose_spec.choose
  refine ⟨L,R,(fun p => (hp p).choose_spec.choose_spec),?_⟩
  intro U V
  constructor
  · rintro ⟨hne,d,W,h⟩
    let p : P := ⟨(W.a,W.b),W.piece_mem⟩
    have spec := (hp p).choose_spec.choose_spec d W rfl rfl
    refine ⟨hne,p,?_⟩
    rcases spec with h1|h1 <;> rcases h with h2|h2
    · exact Or.inl ⟨h2.1.trans h1.1,h2.2.trans h1.2⟩
    · exact Or.inr ⟨h2.1.trans h1.2,h2.2.trans h1.1⟩
    · exact Or.inr ⟨h2.1.trans h1.1,h2.2.trans h1.2⟩
    · exact Or.inl ⟨h2.1.trans h1.2,h2.2.trans h1.1⟩
  · rintro ⟨hne,p,h⟩
    let x : openSegment ℝ p.val.1 p.val.2 :=
      ⟨midpoint ℝ p.val.1 p.val.2, midpoint_mem_openSegment _ _⟩
    let W := (atomicWindowAt clean dir hd hlev p.val p.property x).val
    have he : W.a = p.val.1 ∧ W.b = p.val.2 ∧ W.p = x.val :=
      (atomicWindowAt clean dir hd hlev p.val p.property x).property
    have spec := (hp p).choose_spec.choose_spec dir W he.1 he.2.1
    refine ⟨hne,dir,W,?_⟩
    rcases spec with h1|h1 <;> rcases h with h2|h2
    · exact Or.inl ⟨h2.1.trans h1.1.symm,h2.2.trans h1.2.symm⟩
    · exact Or.inr ⟨h2.1.trans h1.2.symm,h2.2.trans h1.1.symm⟩
    · exact Or.inr ⟨h2.1.trans h1.2.symm,h2.2.trans h1.1.symm⟩
    · exact Or.inl ⟨h2.1.trans h1.1.symm,h2.2.trans h1.2.symm⟩

theorem overlay_dual_has_exact_piece_indices
    (full : List Piece) (clean : CleanAtomicOverlay full) :
    ∃ L R : {P : Piece // P ∈ full} → OverlayFace full,
      ∀ U V : OverlayFace full, (OverlayFace.dual full).Adj U V ↔
        U ≠ V ∧ ∃ P : {P : Piece // P ∈ full},
          (U = L P ∧ V = R P) ∨ (U = R P ∧ V = L P) := by
  obtain ⟨L,R,_,h⟩ := overlay_dual_indices_and_windows full clean
  exact ⟨L,R,h⟩

end Q23.Repair
#print axioms Q23.Repair.overlay_dual_has_exact_piece_indices
