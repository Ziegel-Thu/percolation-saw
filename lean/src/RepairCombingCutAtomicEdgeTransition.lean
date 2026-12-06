import RepairCombingCutCotreeCornerParity

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- The signed-pair ray parity across a named atomic edge is precisely
its membership in the original closed separating frontier. This holds
for true face samples arbitrarily far from the local edge window. -/
theorem LabelledAtomicDrawing.edge_face_transition
    {G : FiniteMultigraph} {full : List Piece} (A : LabelledAtomicDrawing G full)
    (clean : CleanAtomicOverlay full)
    (left right : G.Edge → OverlayFace full)
    (correct : ∀ (e : G.Edge) (u : GeoPlane) (K : EdgeSideWindow full u),
      K.a = (A.labels e).val.1 → K.b = (A.labels e).val.2 →
      (OverlayFace.minus K = left e ∧ OverlayFace.plus K = right e) ∨
      (OverlayFace.minus K = right e ∧ OverlayFace.plus K = left e))
    (E : Finset G.Edge) (closed : IsClosedChain (A.atomicPieces E))
    (u : GeoPlane) (hu : Schoenflies.Plane.IsDirection u)
    (hlev : ∀ P ∈ full, hgt u P.1 ≠ hgt u P.2)
    (sample : OverlayFace full → GeoPlane) (hsample : ∀ F, sample F ∈ F.val)
    (e : G.Edge) [Decidable (e ∈ E)] :
    parity u (A.atomicPieces E) (sample (left e)) +
      parity u (A.atomicPieces E) (sample (right e)) = if e ∈ E then 1 else 0 := by
  classical
  let P := (A.labels e).val
  let x : openSegment ℝ P.1 P.2 := ⟨midpoint ℝ P.1 P.2, midpoint_mem_openSegment _ _⟩
  let W := (atomicWindowAt clean u hu hlev P (A.labels e).property x).val
  have hh := (atomicWindowAt clean u hu hlev P (A.labels e).property x).property
  have hw₁ : W.a = P.1 := hh.1
  have hw₂ : W.b = P.2 := hh.2.1
  have heq : (W.a,W.b) ∈ A.atomicPieces E ↔ e ∈ E := by
    rw [hw₁,hw₂]
    constructor
    · intro h
      obtain ⟨f,hf,he⟩ := A.mem_atomicPieces.mp h
      have eq : f = e := A.labels.injective (Subtype.ext he)
      exact eq ▸ hf
    · intro h
      exact A.mem_atomicPieces.mpr ⟨e,h,rfl⟩
  have hD (x y : GeoPlane) (hx : x ∈ W.minusFace) (hy : y ∈ W.plusFace) :
      parity u (A.atomicPieces E) x + parity u (A.atomicPieces E) y =
        if e ∈ E then 1 else 0 := by
    have h := (W.frontier_step (A.atomicPieces_subset_full E) (A.atomicPieces_nodup E) hx hy).parity_eq
      hu (fun P hp => hlev _ (A.atomicPieces_subset_full E hp)) closed
    by_cases he : e ∈ E
    · rw [decide_eq_true (heq.mpr he)] at h
      simpa [he] using h
    · rw [decide_eq_false (fun h => he (heq.mp h))] at h
      simpa [he] using h
  rcases correct e u W hw₁ hw₂ with h|h
  · apply hD
    · change sample (left e) ∈ (OverlayFace.minus W).val
      rw [h.1]; exact hsample _
    · change sample (right e) ∈ (OverlayFace.plus W).val
      rw [h.2]; exact hsample _
  · rw [add_comm]
    apply hD
    · change sample (right e) ∈ (OverlayFace.minus W).val
      rw [h.1]; exact hsample _
    · change sample (left e) ∈ (OverlayFace.plus W).val
      rw [h.2]; exact hsample _

end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.edge_face_transition
