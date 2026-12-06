import RepairCombingCutPlacedBandChain
import RepairCombingCutPlacedInterior

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph
local notation "E" => Schoenflies.Plane
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

theorem closedAnnulus_union_nested {P Q R : JordanDisk}
    (hPQ : P.closedDisk ⊆ Q.openDisk) (hQR : Q.closedDisk ⊆ R.openDisk) :
    closedAnnulus Q P ∪ closedAnnulus R Q = closedAnnulus R P := by
  have qa : Q.openDisk ⊆ Q.closedDisk := Q.closure_openDisk ▸ subset_closure
  have ra : R.openDisk ⊆ R.closedDisk := R.closure_openDisk ▸ subset_closure
  have pa : P.openDisk ⊆ P.closedDisk := P.closure_openDisk ▸ subset_closure
  ext x
  constructor
  · rintro (h|h)
    · exact ⟨ra (hQR h.1),h.2⟩
    · exact ⟨h.1,fun ha => h.2 (hPQ (pa ha))⟩
  · intro h
    by_cases hQ : x ∈ Q.closedDisk
    · exact Or.inl ⟨hQ,h.2⟩
    · exact Or.inr ⟨h.1,fun hx => hQ (qa hx)⟩

theorem closedAnnulus_adjacent_inter_subset_boundary {P Q R : JordanDisk} :
    closedAnnulus Q P ∩ closedAnnulus R Q ⊆ Q.boundary := by
  intro x h
  rw [Q.boundary_eq_closed_sdiff_open]
  exact ⟨h.1.1,h.2.2⟩

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {F : Type*} {d : LocalDrawing G}
variable {a : G.Edge → ℝ → Schoenflies.Plane} {z : F → Schoenflies.Plane}
variable {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → Schoenflies.Plane}
variable (R : ActualHybridLabels d S b) (emb : PolylineEmbedded R.label)

include emb in
theorem physical_band_edge_midpoint_iff
    {s t : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph (nativeFaceIncidence d a z)).Walk s s)
    (q : (hybridRadialGraph (nativeFaceIncidence d a z)).Walk t t)
    (pc : p.IsCycle) (qc : q.IsCycle) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (R.label.walkPieces p))
    (hB : B.boundary = eucl '' cover (R.label.walkPieces q))
    (nest : D.closedDisk ⊆ B.openDisk) (e : G.Edge) :
    e ∈ R.label.physicalBandEdges B D ↔
      eucl (R.label.point (.inl (.inr e))) ∈ closedAnnulus B D :=
  ⟨fun h => (R.label.vertex_in_band_from_link emb h.1).2,
    fun h => R.whole_edge_of_midpoint_in_closed_band emb p q pc qc D B hD hB nest e h⟩

end ActualHybridLabels

/-- Join actual consecutive segments once their scopes are represented
by locations of original vertices and edge midpoints. Each intersection
is in the physical middle boundary, not a combinatorial proxy. -/
theorem append_geometric_band_segments {G : FiniteMultigraph} {cap : ℕ}
    (A B : PlacedBandChain G cap)
    (vertex : G.Vertex → Q23.Repair.Plane) (midpoint : G.Edge → Q23.Repair.Plane)
    {P Q R : JordanDisk} (hPQ : P.closedDisk ⊆ Q.openDisk) (hQR : Q.closedDisk ⊆ R.openDisk)
    (vA : A.scope = vertex ⁻¹' closedAnnulus Q P)
    (vB : B.scope = vertex ⁻¹' closedAnnulus R Q)
    (eA : A.E = midpoint ⁻¹' closedAnnulus Q P)
    (eB : B.E = midpoint ⁻¹' closedAnnulus R Q)
    (sA : A.exit = vertex ⁻¹' Q.boundary)
    (sB : B.entry = vertex ⁻¹' Q.boundary) :
    ∃ C : PlacedBandChain G cap,
      C.scope = vertex ⁻¹' closedAnnulus R P ∧ C.E = midpoint ⁻¹' closedAnnulus R P ∧
      C.entry = A.entry ∧ C.exit = B.exit := by
  have ov : A.scope ∩ B.scope ⊆ A.exit ∩ B.entry := by
    rw [vA,vB,sA,sB]
    intro x h
    have hb := closedAnnulus_adjacent_inter_subset_boundary (show vertex x ∈
      closedAnnulus Q P ∩ closedAnnulus R Q from h)
    exact ⟨hb,hb⟩
  have f := A.append_fields B ov
  refine ⟨A.append B ov,?_,?_,f.2.2.1,f.2.2.2⟩
  · rw [f.2.1,vA,vB,← preimage_union,closedAnnulus_union_nested hPQ hQR]
  · rw [f.1,eA,eB,← preimage_union,closedAnnulus_union_nested hPQ hQR]


local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

/-- Produce one fully specified interior segment between two packed
consecutive seams: actual edge/vertex scopes, physical entry and exit
sets, and quantitative placed bags. Actual caps are constructed here. -/
theorem actual_ordered_interior_segment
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
    :
    ∃ C : PlacedBandChain G (18*(r+1)+1),
      C.scope = (fun v => eucl (d.planeVertex v)) ⁻¹' closedAnnulus B D ∧
      C.E = (fun e => eucl (R.label.point (.inl (.inr e)))) ⁻¹' closedAnnulus B D ∧
      C.entry = (fun v => eucl (d.planeVertex v)) ⁻¹' D.boundary ∧
      C.exit = (fun v => eucl (d.planeVertex v)) ⁻¹' B.boundary := by
  classical
  letI := A.finiteFaces
  obtain ⟨fans⟩ := emb.exists_drawnBandCapFans p q pc qc D B nest hD hB
  obtain ⟨J,ord,X,hX,hS,hC⟩ := actual_placed_interior_band_bags A R ha emb p q pc qc D B hD hB
    nest r hr lenp lenq rad fans
  let scope : Set G.Vertex := (fun v => eucl (d.planeVertex v)) ⁻¹' closedAnnulus B D
  let en : Set G.Vertex := (fun v => eucl (d.planeVertex v)) ⁻¹' D.boundary
  let ex : Set G.Vertex := (fun v => eucl (d.planeVertex v)) ⁻¹' B.boundary
  let C : PlacedBandChain G (18*(r+1)+1) :=
    ⟨R.label.physicalBandEdges B D,scope,en,ex,J,ord,X,X.root.root,hX,hC,
      (fun v h => hS _ v (Or.inl h)),(fun v h => hS _ v (Or.inr h))⟩
  refine ⟨C,rfl,?_,rfl,rfl⟩
  ext e
  exact R.physical_band_edge_midpoint_iff emb p q pc qc D B hD hB nest e

end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.physical_band_edge_midpoint_iff
#print axioms Q23.Repair.append_geometric_band_segments
#print axioms Q23.Repair.actual_ordered_interior_segment
