import RepairCombingCutNativeCotree
import RepairCombingCutNativeFarGapCycles
import RepairCombingCutGeometricFaceTrace
import RepairCombingCutFundamentalFaceSide

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : DecidableEq G.Edge := inferInstanceAs (DecidableEq (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)
local notation "F" => OverlayFace A.routes.full

include A in
private theorem original_link (e : G.Edge) :
    d.asPlaneGraph.IsLink e (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
  ⟨(A.edgeLabel e).property,Or.inl ⟨rfl,rfl⟩⟩

theorem cycle_support_geom_vertex (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (C : GraphCycle G) (v : G.Vertex) (on : d.planeVertex v ∈ cover (A.cycleAtoms C)) :
    v ∈ C.vertexSet := by
  rw [A.cycleAtoms_exact_cover] at on
  obtain ⟨e,he,hm⟩ := mem_iUnion₂.mp on
  have hv : d.planeVertex v ∈ V(d.asPlaneGraph) := mem_range_self _
  have h := drawn.vertex_mem_edgeArc (A.original_link e) hv hm
  have inc : d.asPlaneGraph.Inc e (d.planeVertex v) := by
    rcases h with h|h
    · exact h.symm ▸ (A.original_link e).inc_left
    · exact h.symm ▸ (A.original_link e).inc_right
  obtain ⟨x,hx,eq⟩ := vertex_point_on_cycle_of_inc he inc
  exact d.planeVertex_injective eq ▸ hx

theorem original_edge_parity_constant_off_cycle (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (C : GraphCycle G) (ray : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ p ∈ A.routes.full, hgt ray p.1 ≠ hgt ray p.2) (e : G.Edge)
    (hs : d.planeVertex (G.src e) ∉ cover (A.cycleAtoms C))
    (ht : d.planeVertex (G.dst e) ∉ cover (A.cycleAtoms C)) :
    parity ray (A.cycleAtoms C) (d.planeVertex (G.src e)) =
      parity ray (A.cycleAtoms C) (d.planeVertex (G.dst e)) := by
  have arc := drawn.edge_isArcBetween (A.original_link e)
  have avoid : Graph.edgeArc a e ⊆ (cover (A.cycleAtoms C))ᶜ := by
    intro x hx h
    rw [A.cycleAtoms_exact_cover] at h
    obtain ⟨f,hf,hy⟩ := mem_iUnion₂.mp h
    by_cases eq : e = f
    · subst f
      exact hs (by
        rw [A.cycleAtoms_exact_cover]
        exact mem_iUnion₂.mpr ⟨e,hf,arc.left_mem⟩)
    · have hV := (drawn.edge_inter (A.edgeLabel e).property (A.edgeLabel f).property eq hx hy).1
      rcases drawn.vertex_mem_edgeArc (A.original_link e) hV hx with h|h
      · exact hs (by rw [A.cycleAtoms_exact_cover]; exact mem_iUnion₂.mpr ⟨f,hf,h ▸ hy⟩)
      · exact ht (by rw [A.cycleAtoms_exact_cover]; exact mem_iUnion₂.mpr ⟨f,hf,h ▸ hy⟩)
  exact parity_eq_of_isPreconnected hRay (fun p hp => gen p (A.cycleAtoms_subset C hp))
    (A.cycleAtoms_closed C) arc.isArc.isConnected.isPreconnected (fun _ h => avoid h)
    arc.left_mem arc.right_mem

/-- Parity across a whole old edge is its inclusion in a selected
closed chain. At a bend the atomic witness does not alter the result. -/
theorem old_edge_face_transition (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (S : Finset G.Edge) (closed : IsClosedChain (A.atomsOf S))
    (ray : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ p ∈ A.routes.full, hgt ray p.1 ≠ hgt ray p.2) (e : G.Edge) :
    parity ray (A.atomsOf S) (A.z (A.left e)) +
      parity ray (A.atomsOf S) (A.z (A.right e)) = if e ∈ S then 1 else 0 := by
  classical
  obtain ⟨P,hP⟩ := A.oldAtoms_nonempty drawn e
  have pf : P ∈ A.routes.full := (A.routes.mem_full P).mpr ⟨A.edgeLabel e,hP⟩
  let p : {P : Piece // P ∈ A.routes.full} := ⟨P,pf⟩
  let z : openSegment ℝ P.1 P.2 := ⟨midpoint ℝ P.1 P.2,midpoint_mem_openSegment _ _⟩
  let W := (atomicWindowAt (A.routes.full_clean drawn) ray hRay gen P pf z).val
  have sp := (atomicWindowAt (A.routes.full_clean drawn) ray hRay gen P pf z).property
  have hw : (W.a,W.b) = P := by rw [sp.1,sp.2.1,Prod.eta]
  have pair := A.atomic_pairs (A.edgeLabel e) p hP
  have canon : s(OverlayFace.minus W, OverlayFace.plus W) = s(A.left e,A.right e) := by
    have w := A.atomic_windows p ray W sp.1 sp.2.1
    exact (Sym2.eq_iff.mpr w).trans pair
  have picked : (W.a,W.b) ∈ A.atomsOf S ↔ e ∈ S := by
    rw [hw,A.mem_atomsOf]
    constructor
    · rintro ⟨f,hf,h⟩
      have eq : f = e := congrArg Subtype.val (A.routes.piece_unique_owner drawn h hP)
      exact eq ▸ hf
    · exact fun h => ⟨e,h,hP⟩
  have move (x y : E) (hx : x ∈ W.minusFace) (hy : y ∈ W.plusFace) :
      parity ray (A.atomsOf S) x + parity ray (A.atomsOf S) y = if e ∈ S then 1 else 0 := by
    have h := (W.frontier_step (A.atomsOf_subset_full S) (A.atomsOf_clean drawn S).nodup hx hy).parity_eq
      hRay (fun p hp => gen p (A.atomsOf_subset_full S hp)) closed
    by_cases he : e ∈ S
    · rw [decide_eq_true (picked.mpr he)] at h
      simpa [he] using h
    · rw [decide_eq_false (fun t => he (picked.mp t))] at h
      simpa [he] using h
  rcases Sym2.eq_iff.mp canon with h|h
  · apply move
    · change A.z (A.left e) ∈ (OverlayFace.minus W).val
      rw [h.1]; exact A.samples_in_face _
    · change A.z (A.right e) ∈ (OverlayFace.plus W).val
      rw [h.2]; exact A.samples_in_face _
  · rw [add_comm]
    apply move
    · change A.z (A.right e) ∈ (OverlayFace.minus W).val
      rw [h.1]; exact A.samples_in_face _
    · change A.z (A.left e) ∈ (OverlayFace.plus W).val
      rw [h.2]; exact A.samples_in_face _

private theorem native_parent_eq_of_pair
    {ι : Type*} (D : ParentDepth ι) {a b : ι}
    (h : s(a,D.p a) = s(b,D.p b)) : a = b := by
  rcases Sym2.eq_iff.mp h with h|h
  · exact h.1
  · have h1 : D.below a b := h.1.symm ▸ D.parent_below b
    have h2 : D.below b a := h.2 ▸ D.parent_below a
    exact D.below_eq_of_depth h1 (le_antisymm (D.below_depth h1) (D.below_depth h2))

/-- The true geometry of the primal fundamental cycle separates the
two subtrees of the complementary native dual tree. -/
theorem fundamental_native_cycle_face_side (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (T : Set G.Edge) (e : G.Edge) (he : e ∉ T)
    (faithful : ∀ e f, e ∉ T → f ∉ T → s(A.left e,A.right e) = s(A.left f,A.right f) → e = f)
    (C : GraphCycle G) (hC : C.edgeSet ⊆ insert e T) (heC : e ∈ C.edgeFinset)
    (D : ParentDepth F) (j : F) (hj : j ≠ D.root)
    (hJ : s(j,D.p j) = s(A.left e,A.right e))
    (hparent : ∀ x, x ≠ D.root → (dualSelectedGraph A.left A.right Tᶜ).Adj x (D.p x))
    (u : E) (hu : Schoenflies.Plane.IsDirection u)
    (hlev : ∀ P ∈ A.routes.full, hgt u P.1 ≠ hgt u P.2) (x : F) :
    parity u (A.cycleAtoms C) (A.z x) =
      parity u (A.cycleAtoms C) (A.z D.root) +
        (@ite (ZMod 2) (D.below j x) (Classical.propDecidable _) 1 0) := by
  classical
  let ray (f : F) := parity u (A.cycleAtoms C) (A.z f)
  change ray x = ray D.root + _
  apply D.rayParities_eq_descendant_side j hj ray _ x
  intro y hy
  obtain ⟨_,f,hf,hp⟩ := hparent y hy
  have hPair : s(y,D.p y) = s(A.left f,A.right f) := Sym2.eq_iff.mpr hp
  have hfE : f ∈ C.edgeFinset ↔ y = j := by
    constructor
    · intro h
      have hh := hC (C.mem_edgeFinset.mp h)
      have heq : f = e := hh.resolve_right hf
      exact native_parent_eq_of_pair D (hPair.trans (heq ▸ hJ.symm))
    · intro h
      have heq : f = e := faithful f e hf he (hPair.symm.trans (h ▸ hJ))
      exact heq.symm ▸ heC
  have tr := A.old_edge_face_transition drawn C.edgeFinset
    (A.atomsOf_closed C.edgeFinset C.even_incidence) u hu hlev f
  have eq : ray (A.left f) + ray (A.right f) = if y = j then 1 else 0 := by
    by_cases h : y = j
    · simpa only [ray,atomsOf,cycleAtoms,if_pos h,if_pos (hfE.mpr h)] using tr
    · simpa only [ray,atomsOf,cycleAtoms,if_neg h,if_neg (fun e => h (hfE.mp e))] using tr
  rcases hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₂,h₁]
    rw [h₁] at eq
    exact eq
  · rw [h₂,h₁,add_comm]
    rw [h₁] at eq
    exact eq

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.old_edge_face_transition
#print axioms Q23.Repair.NativeAtomicFaces.fundamental_native_cycle_face_side


open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane
namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → GeoPlane}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)
local notation "F" => OverlayFace A.routes.full

/-- Native polygonal version of the exact cotree separator. Face
membership uses closures of the actual old faces, and an entire curved
edge avoids a separator whenever both its old endpoints avoid it. -/
noncomputable def faceTraceSeparator_of_native_ray_sides
    (drawn : Graph.IsDrawing d.asPlaneGraph a) (C : GraphCycle G)
    (u : GeoPlane) (hu : Schoenflies.Plane.IsDirection u)
    (hlev : ∀ P ∈ A.routes.full, hgt u P.1 ≠ hgt u P.2)
    {H : SimpleGraph G.Vertex}
    (edges : ∀ ⦃v w⦄, H.Adj v w → ∃ e, G.Incident e v w)
    (D : ParentDepth F) (j : F)
    (corner : F → G.Vertex → Prop)
    (closureCorner : ∀ ⦃f v⦄, corner f v → d.planeVertex v ∈ closure f.val)
    (base : ZMod 2)
    (hSide : ∀ f, parity u (A.cycleAtoms C) (A.z f) = base + (@ite (ZMod 2) (D.below j f) (Classical.propDecidable _) 1 0))
    (desc : G.Vertex → G.Vertex → Prop) (fixed : Set G.Vertex)
    (descTrans : ∀ ⦃a b c⦄, desc a b → desc b c → desc a c)
    (fixDown : ∀ ⦃a b⦄, b ∈ fixed → desc a b → a ∈ fixed)
    (conn : ∀ a (v w : {v // desc a v}), (H.induce {v | desc a v}).Reachable v w)
    (l r : G.Vertex)
    (cL : corner j l) (cR : corner j r)
    (pL : corner (D.p j) l) (pR : corner (D.p j) r)
    (onSep : ∀ ⦃v⦄, d.planeVertex v ∈ cover (A.cycleAtoms C) → v ∈ fixed ∨ desc v l ∨ desc v r) :
    letI := D.order
    FaceTraceSeparator D.p j corner desc fixed := by
  classical
  letI := D.order
  have hE := A.cycleAtoms_subset C
  have hC := A.cycleAtoms_closed C
  have gen (P : Piece) (h : P ∈ A.cycleAtoms C) := hlev P (hE h)
  let S : Set G.Vertex := {v | d.planeVertex v ∈ cover (A.cycleAtoms C)}
  let I : Set G.Vertex := {v | v ∈ S ∨ parity u (A.cycleAtoms C) (d.planeVertex v) = base+1}
  let O : Set G.Vertex := {v | v ∈ S ∨ parity u (A.cycleAtoms C) (d.planeVertex v) = base}
  let b (v : G.Vertex) : Bool := decide (parity u (A.cycleAtoms C) (d.planeVertex v) = base+1)
  have hneq : base ≠ base+1 := by intro h; exact zero_ne_one (add_left_cancel ((add_zero base).trans h))
  have hI : ∀ ⦃v⦄, v ∈ I → v ∉ S → b v = true := fun _ hv h =>
    decide_eq_true (hv.resolve_left h)
  have hO : ∀ ⦃v⦄, v ∈ O → v ∉ S → b v = false := by
    intro v hv hno
    apply decide_eq_false
    rw [hv.resolve_left hno]
    exact hneq
  refine
    { inside := I
      outside := O
      sep := S
      lhs := l
      rhs := r
      childL := cL
      childR := cR
      parentL := pL
      parentR := pR
      inside_corner := ?_
      outside_corner := ?_
      separator_trace := onSep
      fixed_down := fixDown
      desc_trans := descTrans
      descendants_cross := ?_ }
  · intro f v hf hv
    change D.below j f at hf
    by_cases hz : v ∈ S
    · exact Or.inl hz
    · apply Or.inr
      have he := OverlayFace.corner_ray_parity_of_closure hE hu gen hC f
        (closureCorner hv) hz (A.samples_in_face f)
      exact he.trans (by simpa only [if_pos hf] using hSide f)
  · intro f v hf hv
    change ¬D.below j f at hf
    by_cases hz : v ∈ S
    · exact Or.inl hz
    · apply Or.inr
      have he := OverlayFace.corner_ray_parity_of_closure hE hu gen hC f
        (closureCorner hv) hz (A.samples_in_face f)
      exact he.trans (by simpa only [if_neg hf,add_zero] using hSide f)
  · intro a v w hv hw hi ho
    apply induced_reachable_meets_separator H {v | desc a v} I O S b hI hO ?_
      (x := ⟨v,hv⟩) (y := ⟨w,hw⟩) hi ho (conn a ⟨v,hv⟩ ⟨w,hw⟩)
    intro a' b' he ha hb
    obtain ⟨e,he⟩ := edges he
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · have hp := A.original_edge_parity_constant_off_cycle drawn C u hu hlev e
        (by rwa [h1]) (by rwa [h2])
      rw [h1,h2] at hp
      simp only [b,hp]
    · have hp := A.original_edge_parity_constant_off_cycle drawn C u hu hlev e
        (by rwa [h1]) (by rwa [h2])
      rw [h1,h2] at hp
      simp only [b,hp]

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.faceTraceSeparator_of_native_ray_sides
