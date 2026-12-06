import RepairCombingCutFundamentalFaceSide
import RepairCombingCutFaceTraceWalk

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- A true planar primal separator validates the running-intersection
cut certificate. Every face corner is approached from its actual face;
connected primal descendants cannot switch sides without hitting the
actual separating support. -/
noncomputable def LabelledAtomicDrawing.faceTraceSeparator_of_ray_sides
    {G : FiniteMultigraph} {full E : List Piece} (A : LabelledAtomicDrawing G full)
    (clean : CleanAtomicOverlay full) (hE : E ⊆ full)
    (u : GeoPlane) (hu : Schoenflies.Plane.IsDirection u)
    (hlev : ∀ P ∈ E, hgt u P.1 ≠ hgt u P.2) (hC : IsClosedChain E)
    {H : SimpleGraph G.Vertex}
    (edges : ∀ ⦃v w⦄, H.Adj v w → ∃ e, G.Incident e v w)
    (D : ParentDepth (OverlayFace full)) (j : OverlayFace full)
    (corner : OverlayFace full → G.Vertex → Prop)
    (closureCorner : ∀ ⦃f v⦄, corner f v → A.point v ∈ closure f.val)
    (sample : OverlayFace full → GeoPlane) (hsample : ∀ f, sample f ∈ f.val)
    (base : ZMod 2)
    (hSide : ∀ f, parity u E (sample f) = base + (@ite (ZMod 2) (D.below j f) (Classical.propDecidable _) 1 0))
    (desc : G.Vertex → G.Vertex → Prop) (fixed : Set G.Vertex)
    (descTrans : ∀ ⦃a b c⦄, desc a b → desc b c → desc a c)
    (fixDown : ∀ ⦃a b⦄, b ∈ fixed → desc a b → a ∈ fixed)
    (conn : ∀ a (v w : {v // desc a v}), (H.induce {v | desc a v}).Reachable v w)
    (l r : G.Vertex)
    (cL : corner j l) (cR : corner j r)
    (pL : corner (D.p j) l) (pR : corner (D.p j) r)
    (onSep : ∀ ⦃v⦄, A.point v ∈ cover E → v ∈ fixed ∨ desc v l ∨ desc v r) :
    letI := D.order
    FaceTraceSeparator D.p j corner desc fixed := by
  classical
  letI := D.order
  let S : Set G.Vertex := {v | A.point v ∈ cover E}
  let I : Set G.Vertex := {v | v ∈ S ∨ parity u E (A.point v) = base+1}
  let O : Set G.Vertex := {v | v ∈ S ∨ parity u E (A.point v) = base}
  let b (v : G.Vertex) : Bool := decide (parity u E (A.point v) = base+1)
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
      have he := OverlayFace.corner_ray_parity_of_closure hE hu hlev hC f
        (closureCorner hv) hz (hsample f)
      exact he.trans (by simpa only [if_pos hf] using hSide f)
  · intro f v hf hv
    change ¬D.below j f at hf
    by_cases hz : v ∈ S
    · exact Or.inl hz
    · apply Or.inr
      have he := OverlayFace.corner_ray_parity_of_closure hE hu hlev hC f
        (closureCorner hv) hz (hsample f)
      exact he.trans (by simpa only [if_neg hf,add_zero] using hSide f)
  · intro a v w hv hw hi ho
    apply induced_reachable_meets_separator H {v | desc a v} I O S b hI hO ?_
      (x := ⟨v,hv⟩) (y := ⟨w,hw⟩) hi ho (conn a ⟨v,hv⟩ ⟨w,hw⟩)
    intro a' b' he ha hb
    obtain ⟨e,he⟩ := edges he
    have hP := (A.labels e).property
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · have hp := atomic_endpoints_preserve_ray_parity clean hE hu hlev hC hP
        (by rwa [A.endpoints,h1]) (by rwa [A.endpoints,h2])
      rw [A.endpoints,h1,h2] at hp
      simp only [b,hp]
    · have hp := atomic_endpoints_preserve_ray_parity clean hE hu hlev hC hP
        (by rwa [A.endpoints,h1]) (by rwa [A.endpoints,h2])
      rw [A.endpoints,h1,h2] at hp
      simp only [b,hp]

end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.faceTraceSeparator_of_ray_sides
