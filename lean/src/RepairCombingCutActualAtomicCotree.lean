import RepairCombingCutAtomicRotationComplete
import RepairCombingCutAtomicEulerBound
import RepairCombingCutTreeBridge
import RepairCombingCutDualLabelsFaithful

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

namespace LabelledAtomicDrawing

variable {G : FiniteMultigraph} {full : List Piece} (A : LabelledAtomicDrawing G full)

include A in
theorem graph_simple (clean : CleanAtomicOverlay full) : SimpleFiniteGraph G := by
  refine ⟨A.no_loop clean,?_⟩
  intro e f he
  rcases he with ⟨hs,ht⟩|⟨hs,ht⟩
  · apply A.labels.injective
    apply Subtype.ext
    rw [A.endpoints,A.endpoints,hs,ht]
  · by_contra h
    have hdiff : (A.labels e).val ≠ (A.labels f).val :=
      fun hh => h (A.labels.injective (Subtype.ext hh))
    have hd := clean.interiors_avoid (A.labels e).val (A.labels e).property
      (A.labels f).val (A.labels f).property hdiff
    rw [A.endpoints,A.endpoints,hs,ht] at hd
    have hm := midpoint_mem_openSegment (𝕜 := ℝ) (A.point (G.dst f)) (A.point (G.src f))
    have heq := openSegment_symm ℝ (A.point (G.dst f)) (A.point (G.src f))
    exact Set.disjoint_left.mp hd hm (openSegment_subset_segment ℝ _ _ (heq ▸ hm))

local instance : DecidableEq G.Edge := inferInstanceAs (DecidableEq (Fin G.edgeCount))
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))

theorem reachable_labelled_primal
    (T : SimpleGraph G.Vertex) (hT : T.Connected)
    (covered : ∀ ⦃x y : G.Vertex⦄, T.Adj x y → ∃ e, G.Incident e x y)
    (S : Finset G.Edge) (hS : ∀ e, e ∈ S ↔ T.Adj (G.src e) (G.dst e)) :
    ∀ u v : (univ : Set G.Vertex),
      (G.frontierConnectorGraph univ (↑S : Set G.Edge)).Reachable u v := by
  let f : T →g G.frontierConnectorGraph univ (↑S : Set G.Edge) :=
    { toFun := fun x => ⟨x,mem_univ _⟩
      map_rel' := by
        intro u v h
        obtain ⟨e,he⟩ := covered h
        have hh : T.Adj (G.src e) (G.dst e) := by
          rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact h
          · exact h.symm
        exact ⟨fun he' => h.ne (congrArg Subtype.val he'),e,(hS e).2 hh,he⟩ }
  intro u v
  exact (hT u.val v.val).map f

include A in
/-- With a true primal spanning tree in any clean labelled atomic
drawing, the exact complementary dual is a tree. Both the cyclic
rotations and the Euler count inequality are derived from the physical
drawing. This theorem contains no remaining combinatorial planarity
oracle; it does not yet bound the radii of separate annular bands. -/
theorem has_actual_atomic_cotree_data
    (clean : CleanAtomicOverlay full)
    (T : SimpleGraph G.Vertex) (htree : T.IsTree)
    (covered : ∀ ⦃x y : G.Vertex⦄, T.Adj x y → ∃ e, G.Incident e x y) :
    ∃ left right : G.Edge → OverlayFace full,
      (∀ (e : G.Edge) (u : GeoPlane) (K : EdgeSideWindow full u),
        K.a = (A.labels e).val.1 → K.b = (A.labels e).val.2 →
        (OverlayFace.minus K = left e ∧ OverlayFace.plus K = right e) ∨
        (OverlayFace.minus K = right e ∧ OverlayFace.plus K = left e)) ∧
      dualSelectedGraph left right univ = OverlayFace.dual full ∧
      (dualSelectedGraph left right {e | ¬ T.Adj (G.src e) (G.dst e)}).IsTree ∧
      (∀ e, ¬ T.Adj (G.src e) (G.dst e) → left e ≠ right e) ∧
      ∀ e f, ¬ T.Adj (G.src e) (G.dst e) → ¬ T.Adj (G.src f) (G.dst f) →
        s(left e,right e) = s(left f,right f) → e = f := by
  classical
  letI : Finite (OverlayFace full) := overlayFace_finite full clean
  letI : Nonempty (OverlayFace full) := overlayFace_nonempty full
  obtain ⟨L,R,hwin,hLR⟩ := overlay_dual_indices_and_windows full clean
  let left (e : G.Edge) := L (A.labels e)
  let right (e : G.Edge) := R (A.labels e)
  have heq : dualSelectedGraph left right univ = OverlayFace.dual full := by
    ext u v
    rw [hLR]
    constructor
    · rintro ⟨hne,e,_,h⟩
      exact ⟨hne,A.labels e,h⟩
    · rintro ⟨hne,p,h⟩
      obtain ⟨e,rfl⟩ := A.labels.surjective p
      exact ⟨hne,e,mem_univ _,h⟩
  have hfull : ∀ f g, (dualSelectedGraph left right univ).Reachable f g := by
    rw [heq]
    exact fun f g => overlay_dual_connected full clean f g
  have hrot := A.atomic_rotation clean left right (fun e => hwin (A.labels e))
  let S : Finset G.Edge := Finset.univ.filter (fun e => T.Adj (G.src e) (G.dst e))
  have he := A.atomic_euler_lower_of_connected_support clean S
    (reachable_labelled_primal T htree.connected covered S (by intro e; simp [S]))
  have hs : ((↑S : Set G.Edge)ᶜ : Set G.Edge) = {e | ¬ T.Adj (G.src e) (G.dst e)} := by
    ext e
    simp [S,Set.mem_setOf_eq]
    rfl
  rw [hs] at he
  let T₀ : Set G.Edge := {e | T.Adj (G.src e) (G.dst e)}
  have hCotree := exact_dual_cotree (A.graph_simple clean) T htree left right hfull hrot he
  have hfaithful := dual_complement_labels_faithful left right T₀ hCotree he
  exact ⟨left,right,(fun e => hwin (A.labels e)),heq,hCotree,hfaithful⟩

include A in
theorem has_actual_atomic_cotree
    (clean : CleanAtomicOverlay full)
    (T : SimpleGraph G.Vertex) (htree : T.IsTree)
    (covered : ∀ ⦃x y : G.Vertex⦄, T.Adj x y → ∃ e, G.Incident e x y) :
    ∃ left right : G.Edge → OverlayFace full,
      dualSelectedGraph left right univ = OverlayFace.dual full ∧
      (dualSelectedGraph left right {e | ¬ T.Adj (G.src e) (G.dst e)}).IsTree := by
  obtain ⟨left,right,_,heq,ht,_⟩ := A.has_actual_atomic_cotree_data clean T htree covered
  exact ⟨left,right,heq,ht⟩

end LabelledAtomicDrawing
end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.has_actual_atomic_cotree
