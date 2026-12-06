import RepairCombingCutNativeFullRedraw
import RepairCombingCutExteriorSpokes

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph

/-- The two actual cap fans lie in the deleted disk and in the deleted
exterior respectively. Their tips are exactly the labelled seam
vertices. This has no phantom intersection or assumed straight-line
planarity at the cap. -/
structure DrawnBandCapFans {V : Type*} {H : SimpleGraph V} (P : PlanePolylineLabelling H)
    {u v : V} (p : H.Walk u u) (q : H.Walk v v) (D B : JordanDisk) where
  inner : D.InteriorSpokes (fun x : {x : V // x ∈ p.support} => eucl (P.point x.val))
  outer : OpenRegionSpokes B.closedDiskᶜ (fun x : {x : V // x ∈ q.support} => eucl (P.point x.val))
  inner_meets_band : ∀ i t, inner.arc i t ∈ closedAnnulus B D ↔ t = intervalOne
  outer_meets_band : ∀ i t, outer.arc i t ∈ closedAnnulus B D ↔ t = intervalOne
  capArcs_disjoint : ∀ i j t s, inner.arc i t ≠ outer.arc j s

theorem PolylineEmbedded.exists_drawnBandCapFans
    {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H} (R : PolylineEmbedded P)
    {u v : V} (p : H.Walk u u) (q : H.Walk v v) (pc : p.IsCycle) (qc : q.IsCycle)
    (D B : JordanDisk) (nest : D.closedDisk ⊆ B.openDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q)) :
    Nonempty (DrawnBandCapFans P p q D B) := by
  have pOn (x : {x : V // x ∈ p.support}) : eucl (P.point x.val) ∈ D.boundary := by
    rw [hD]
    exact ⟨_,R.point_in_walk_carrier_of_support p (Walk.not_nil_iff_lt_length.mp pc.not_nil) x.property,rfl⟩
  have qOn (x : {x : V // x ∈ q.support}) : eucl (P.point x.val) ∈ B.boundary := by
    rw [hB]
    exact ⟨_,R.point_in_walk_carrier_of_support q (Walk.not_nil_iff_lt_length.mp qc.not_nil) x.property,rfl⟩
  haveI : Finite {x : V // x ∈ q.support} := q.support.finite_toSet
  obtain ⟨α⟩ := D.exists_interiorSpokes _ (Q23.External.planeHomeomorph.injective.comp
    (R.inj.comp Subtype.val_injective)) pOn
  obtain ⟨β⟩ := B.exists_exteriorSpokes _ (Q23.External.planeHomeomorph.injective.comp
    (R.inj.comp Subtype.val_injective)) qOn
  have Dcl : D.openDisk ⊆ D.closedDisk := by rw [← D.closure_openDisk]; exact subset_closure
  have Bcl : B.openDisk ⊆ B.closedDisk := by rw [← B.closure_openDisk]; exact subset_closure
  refine ⟨⟨α,β,?_,?_,?_⟩⟩
  · intro i t
    constructor
    · intro h
      by_contra ne
      exact h.2 (α.inside _ _ ne)
    · rintro rfl
      rw [α.finish]
      have hp := pOn i
      rw [D.boundary_eq_closed_sdiff_open] at hp
      exact ⟨Bcl (nest hp.1),hp.2⟩
  · intro i t
    constructor
    · intro h
      by_contra ne
      exact β.inside _ _ ne h.1
    · rintro rfl
      rw [β.finish]
      have hp := qOn i
      rw [B.boundary_eq_closed_sdiff_open] at hp
      exact ⟨hp.1,fun h => hp.2 (nest (Dcl h))⟩
  · intro i j t s eq
    have hi : α.arc i t ∈ B.openDisk := by
      apply nest
      by_cases h : t = intervalOne
      · rw [h,α.finish]
        have hp := pOn i
        rw [D.boundary_eq_closed_sdiff_open] at hp
        exact hp.1
      · exact Dcl (α.inside _ _ h)
    have hj : β.arc j s ∉ B.openDisk := by
      by_cases h : s = intervalOne
      · rw [h,β.finish]
        have hp := qOn j
        rw [B.boundary_eq_closed_sdiff_open] at hp
        exact hp.2
      · exact fun m => β.inside _ _ h (Bcl m)
    exact hj (eq ▸ hi)

end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.exists_drawnBandCapFans

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace PlanePolylineLabelling
variable {V : Type*} {H : SimpleGraph V} (P : PlanePolylineLabelling H)

/-- Combinatorial cap joins corresponding exactly to the two actual
fans. It leaves the original in-band edges unchanged. -/
def cappedBandGraph (B D : JordanDisk) (lower upper : Set V) : SimpleGraph (V ⊕ Bool) where
  Adj x y := match x,y with
    | .inl v,.inl w => (P.closedBandGraph B D).Adj v w
    | .inl v,.inr u => v ∈ if u then upper else lower
    | .inr u,.inl v => v ∈ if u then upper else lower
    | .inr _,.inr _ => False
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    rintro (x|x) h
    · exact (P.closedBandGraph B D).loopless.irrefl _ h
    · exact h

def closedBandIntoCaps (B D : JordanDisk) (lower upper : Set V) :
    P.closedBandGraph B D →g P.cappedBandGraph B D lower upper where
  toFun := Sum.inl
  map_rel' := fun h => h

end PlanePolylineLabelling
namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable (R : PolylineEmbedded P)
include R

private theorem of_point_on_walk_carrier {x v : V} {w : H.Walk v v}
    (h : P.point x ∈ cover (P.walkPieces w)) : x ∈ w.support := by
  obtain ⟨a,b,adj,ha,hb,hm⟩ := PolylineEmbedded.walk_carrier_mem_support_edge w h
  exact (R.vertexOnly adj hm).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

theorem on_bounding_support_of_closed_not_open {x u v : V} (p : H.Walk u u) (q : H.Walk v v)
    (B D : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q))
    (hcl : eucl (P.point x) ∈ closedAnnulus B D)
    (hop : eucl (P.point x) ∉ openAnnulus B D) :
    x ∈ p.support ∨ x ∈ q.support := by
  classical
  by_cases hb : eucl (P.point x) ∈ B.openDisk
  · left
    have hd : eucl (P.point x) ∈ D.closedDisk := by
      by_contra h
      exact hop ⟨hb,h⟩
    have hh : eucl (P.point x) ∈ D.boundary := by
      rw [D.boundary_eq_closed_sdiff_open]
      exact ⟨hd,hcl.2⟩
    rw [hD] at hh
    obtain ⟨e,he,hx⟩ := hh
    exact R.of_point_on_walk_carrier (Q23.External.planeHomeomorph.injective hx ▸ he)
  · right
    have hh : eucl (P.point x) ∈ B.boundary := by
      rw [B.boundary_eq_closed_sdiff_open]
      exact ⟨hcl.1,hb⟩
    rw [hB] at hh
    obtain ⟨e,he,hx⟩ := hh
    exact R.of_point_on_walk_carrier (Q23.External.planeHomeomorph.injective hx ▸ he)

end PolylineEmbedded

local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

/-- A face radius 2(r+1) in a true consecutive band gives at most
2r+4 steps from every original charged vertex to an actual cap, in
the genuine closed-band graph plus its cap joins. -/
theorem original_vertices_twoCap_radius
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (emb : PolylineEmbedded R.label)
    {s t : ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Walk s s)
    (q : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Walk t t)
    (pc : p.IsCycle) (qc : q.IsCycle) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (R.label.walkPieces p))
    (hB : B.boundary = eucl '' cover (R.label.walkPieces q))
    (nest : D.closedDisk ⊆ B.openDisk) (r : ℕ)
    (rad : ∀ f, eucl (A.z f) ∈ openAnnulus B D →
      ∃ x, (x ∈ p.support ∨ x ∈ q.support) ∧
        ∃ w : (R.label.closedBandGraph B D).Walk (Sum.inl (.inl f)) x, w.length ≤ 2*(r+1))
    (v : G.Vertex) (inBand : eucl (d.planeVertex v) ∈ closedAnnulus B D) :
    ∃ c : Bool, ∃ w : (R.label.cappedBandGraph B D {x | x ∈ p.support} {x | x ∈ q.support}).Walk
      (Sum.inl (Sum.inr v)) (Sum.inr c), w.length ≤ 2*r+4 := by
  classical
  let x : ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex) := Sum.inr v
  let I := nativeFaceIncidence d a A.z
  let P := R.label
  let U := P.cappedBandGraph B D {x | x ∈ p.support} {x | x ∈ q.support}
  have inBand' : eucl (P.point x) ∈ closedAnnulus B D := by simpa only [P,x,R.oldVertex] using inBand
  have attach {y} (w : (P.closedBandGraph B D).Walk x y)
      (hy : y ∈ p.support ∨ y ∈ q.support) (hr : w.length ≤ 2*(r+1)+1) :
      ∃ c : Bool, ∃ w : U.Walk (Sum.inl x) (Sum.inr c), w.length ≤ 2*r+4 := by
    let k : P.closedBandGraph B D →g U := P.closedBandIntoCaps B D {x | x ∈ p.support} {x | x ∈ q.support}
    have bnd : (w.map k).length + 1 ≤ 2*r+4 := by rw [Walk.length_map]; omega
    rcases hy with hlo|hhi
    · have cap : U.Adj (k y) (Sum.inr false) := hlo
      refine ⟨false,(w.map k).concat cap,?_⟩
      exact (Walk.length_concat (w.map k) cap).le.trans bnd
    · have cap : U.Adj (k y) (Sum.inr true) := hhi
      refine ⟨true,(w.map k).concat cap,?_⟩
      exact (Walk.length_concat (w.map k) cap).le.trans bnd
  by_cases inside : eucl (P.point x) ∈ openAnnulus B D
  · obtain ⟨f,hf⟩ := A.exists_incident_native_face ha v
    have e : (hybridRadialGraph I).Adj x (Sum.inl (.inl f)) := hf
    obtain ⟨y,hy,w,hw⟩ := emb.closedBand_radius_extend_one e p q pc qc D B hD hB nest inside
      (2*(r+1)) (by simpa only [R.facePoint] using rad f)
    exact attach w hy hw
  · exact attach Walk.nil (emb.on_bounding_support_of_closed_not_open p q B D hD hB inBand' inside) (by simp)

end Q23.Repair
#print axioms Q23.Repair.original_vertices_twoCap_radius
