import RepairCombingCutLiftPhysicalBand
import RepairCombingCutActualInteriorWithComponents

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H} (R : PolylineEmbedded P)
include R in
theorem vertex_on_seam_iff {u x : V} (p : H.Walk u u) (pc : p.IsCycle) (D : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p)) :
    x ∈ p.support ↔ eucl (P.point x) ∈ D.boundary := by
  rw [hD]
  constructor
  · intro h
    exact ⟨_,R.point_in_walk_carrier_of_support p (Walk.not_nil_iff_lt_length.mp pc.not_nil) h,rfl⟩
  · rintro ⟨x',hx',eq⟩
    have e := Q23.External.planeHomeomorph.injective eq
    rw [e] at hx'
    obtain ⟨a,b,adj,ha,hb,hp⟩ := PolylineEmbedded.walk_carrier_mem_support_edge p hx'
    rcases R.vertexOnly adj hp with h|h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb

end PolylineEmbedded

/-- Actual interior band, including separated caps: give partial bags on the
original geometric edge labels, with both exact physical adhesions in
every bag and all outside vertices absent. -/
theorem actual_placed_interior_band_bags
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
    (nest : D.closedDisk ⊆ B.openDisk) (r : ℕ) (hr : 4 ≤ r)
    (lenp : p.darts.countP (fun e => hybridOriginalColor (nativeFaceIncidence d a A.z) e.fst) ≤ 2*(r+1))
    (lenq : q.darts.countP (fun e => hybridOriginalColor (nativeFaceIncidence d a A.z) e.fst) ≤ 2*(r+1))
    (rad : ∀ f, eucl (A.z f) ∈ openAnnulus B D →
      ∃ x, (x ∈ p.support ∨ x ∈ q.support) ∧
        ∃ w : (R.label.closedBandGraph B D).Walk (Sum.inl (.inl f)) x, w.length ≤ 2*(r+1))
    [Finite (OverlayFace A.routes.full)]
    (fans : DrawnBandCapFans R.label p q D B) :
    ∃ (J : Type) (order : PartialOrder J)
      (X : @PlacedBandBags G (R.label.physicalBandEdges B D) (18*(r+1)+1) J order),
      (∀ j v, v ∈ X.bag j → eucl (d.planeVertex v) ∈ closedAnnulus B D) ∧
      (∀ j v, eucl (d.planeVertex v) ∈ D.boundary ∪ B.boundary → v ∈ X.bag j) ∧
      (∀ v, eucl (d.planeVertex v) ∈ closedAnnulus B D → {j | v ∈ X.bag j}.Nonempty) := by
  classical
  let P := fans.physicalHalfModel emb nest
  let K := P.model
  let seam := K.physicalSeam p q
  have hseam : seam.card ≤ 4*(r+1) := (K.physicalSeam_capacity_charged p q pc qc).trans (by omega)
  let root := (fans.finiteCappedBand emb nest).vertexLabel.symm (.inr false)
  obtain ⟨J,ord,X,hS,hV,_⟩ := actual_interior_capped_band_with_components
    A R ha emb p q pc qc D B hD hB nest r hr rad fans P.projection seam hseam root
  letI := ord
  refine ⟨J,ord,K.liftBags X,?_,?_,?_⟩
  · intro j v h
    have e : v ∈ R.label.physicalBandVertices B D := K.liftBags_vertices X j h
    simpa only [PlanePolylineLabelling.physicalBandVertices,mem_setOf_eq,R.oldVertex] using e
  · intro j v h
    have e : v ∈ R.label.physicalBandVertices B D := by
      simpa only [PlanePolylineLabelling.physicalBandVertices,mem_setOf_eq,R.oldVertex] using
        JordanDisk.boundary_mem_closedAnnulus nest h
    apply K.liftBags_has_vertex X j e
    apply hS j
    apply (K.physicalSeam_mem p q _).mpr
    have hv : (K.vl (K.vl.symm ⟨v,e⟩)).val = v :=
      congrArg Subtype.val (K.vl.apply_symm_apply ⟨v,e⟩)
    rw [hv]
    rcases h with h|h
    · exact Or.inl ((emb.vertex_on_seam_iff p pc D hD).mpr (R.oldVertex v ▸ h))
    · exact Or.inr ((emb.vertex_on_seam_iff q qc B hB).mpr (R.oldVertex v ▸ h))
  · intro v h
    have e : v ∈ R.label.physicalBandVertices B D := by
      simpa only [PlanePolylineLabelling.physicalBandVertices,mem_setOf_eq,R.oldVertex] using h
    obtain ⟨j,hj⟩ := hV (K.vl.symm ⟨v,e⟩)
    exact ⟨j,K.liftBags_has_vertex X j e hj⟩

end Q23.Repair
#print axioms Q23.Repair.actual_placed_interior_band_bags
