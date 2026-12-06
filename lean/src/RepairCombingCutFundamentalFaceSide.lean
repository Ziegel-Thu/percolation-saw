import RepairCombingCutAtomicEdgeTransition
import RepairCombingCutCotreeParitySide
import RepairCombingCutDualLabelsFaithful

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

private theorem ParentDepth.eq_of_unoriented_parent_pair
    {F : Type*} (D : ParentDepth F) {a b : F}
    (h : s(a,D.p a) = s(b,D.p b)) : a = b := by
  rcases Sym2.eq_iff.mp h with h|h
  · exact h.1
  · have h1 : D.below a b := h.1.symm ▸ D.parent_below b
    have h2 : D.below b a := h.2 ▸ D.parent_below a
    exact D.below_eq_of_depth h1 (le_antisymm (D.below_depth h1) (D.below_depth h2))

open Classical in
/-- For an actual primal fundamental cycle, its ray parity cuts the
true rooted cotree across exactly the selected child edge. This is the
geometric side certificate required for the cotree-cut trace. -/
theorem LabelledAtomicDrawing.fundamentalCycle_face_side
    {G : FiniteMultigraph} {full : List Piece} (A : LabelledAtomicDrawing G full)
    (clean : CleanAtomicOverlay full)
    (left right : G.Edge → OverlayFace full)
    (correct : ∀ (e : G.Edge) (u : GeoPlane) (K : EdgeSideWindow full u),
      K.a = (A.labels e).val.1 → K.b = (A.labels e).val.2 →
      (OverlayFace.minus K = left e ∧ OverlayFace.plus K = right e) ∨
      (OverlayFace.minus K = right e ∧ OverlayFace.plus K = left e))
    (T : Set G.Edge) (e : G.Edge) (he : e ∉ T)
    (faithful : ∀ e f, e ∉ T → f ∉ T → s(left e,right e) = s(left f,right f) → e = f)
    (C : GraphCycle G) (hC : C.edgeSet ⊆ insert e T) (heC : e ∈ C.edgeFinset)
    (D : ParentDepth (OverlayFace full)) (j : OverlayFace full) (hj : j ≠ D.root)
    (hJ : s(j,D.p j) = s(left e,right e))
    (hparent : ∀ x, x ≠ D.root → (dualSelectedGraph left right Tᶜ).Adj x (D.p x))
    (u : GeoPlane) (hu : Schoenflies.Plane.IsDirection u)
    (hlev : ∀ P ∈ full, hgt u P.1 ≠ hgt u P.2)
    (sample : OverlayFace full → GeoPlane) (hsample : ∀ F, sample F ∈ F.val)
    (x : OverlayFace full) :
    parity u (A.atomicPieces C.edgeFinset) (sample x) =
      parity u (A.atomicPieces C.edgeFinset) (sample D.root) +
        (if D.below j x then 1 else 0) := by
  classical
  let ray (f : OverlayFace full) := parity u (A.atomicPieces C.edgeFinset) (sample f)
  change ray x = ray D.root + _
  apply D.rayParities_eq_descendant_side j hj ray _ x
  intro y hy
  obtain ⟨_,f,hf,hp⟩ := hparent y hy
  have hPair : s(y,D.p y) = s(left f,right f) := Sym2.eq_iff.mpr hp
  have hfE : f ∈ C.edgeFinset ↔ y = j := by
    constructor
    · intro h
      have hh := hC (C.mem_edgeFinset.mp h)
      have heq : f = e := hh.resolve_right hf
      exact D.eq_of_unoriented_parent_pair (hPair.trans (heq ▸ hJ.symm))
    · intro h
      have heq : f = e := faithful f e hf he (hPair.symm.trans (h ▸ hJ))
      exact heq.symm ▸ heC
  have trans := A.edge_face_transition clean left right correct C.edgeFinset
    (A.atomicPieces_closed_of_even C.edgeFinset C.even_incidence) u hu hlev sample hsample f
  have eq : ray (left f) + ray (right f) = if y = j then 1 else 0 := by
    by_cases h : y = j
    · simpa only [ray,if_pos h,if_pos (hfE.mpr h)] using trans
    · simpa only [ray,if_neg h,if_neg (fun e => h (hfE.mp e))] using trans
  rcases hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₂,h₁]
    rw [h₁] at eq
    exact eq
  · rw [h₂,h₁,add_comm]
    rw [h₁] at eq
    exact eq

end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.fundamentalCycle_face_side
