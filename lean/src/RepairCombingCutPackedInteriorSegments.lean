import RepairCombingCutGeometricBandChain

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- The real consecutive-band certificate is now produced directly
from the original maximal-packing radius alternative. A marked nest
is not ruled out or replaced by a synthetic witness. -/
theorem actual_packed_interior_segments
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (hole : OverlayFace A.routes.full) (r : ℕ) (hr : 4 ≤ r)
    (h : NativePackedTwoSidedRadius A hole r) :
    Nonempty (AnnularMarkedNestedFamily d r (eucl (A.z hole))) ∨
    ∃ (S : ActualFaceStarSystem d.asPlaneGraph a A.z)
      (b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E)
      (R : ActualHybridLabels d S b) (o : E)
      (Q : Finset (Finset ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)))
      (W : (s : Q) → ActualShortSeam R.label
        (hybridOriginalColor (nativeFaceIncidence d a A.z)) (2*(r+1))
        (eucl (R.label.point (.inl (.inl hole)))) (eucl o) s.val),
      Graph.IsDrawing S.augmentedGraph b ∧ PolylineEmbedded R.label ∧
      Pairwise (fun i j => Disjoint (W i).disk.boundary (W j).disk.boundary) ∧
      ∀ i j : Q, (W i).disk.closedDisk ⊆ (W j).disk.openDisk →
        (∀ l : Q, (W l).disk.closedDisk ⊆ (W i).disk.closedDisk ∨
          (W j).disk.closedDisk ⊆ (W l).disk.closedDisk) →
        ∃ C : PlacedBandChain G (18*(r+1)+1),
          C.scope = (fun v => eucl (d.planeVertex v)) ⁻¹' closedAnnulus (W j).disk (W i).disk ∧
          C.E = (fun e => eucl (R.label.point (.inl (.inr e)))) ⁻¹' closedAnnulus (W j).disk (W i).disk ∧
          C.entry = (fun v => eucl (d.planeVertex v)) ⁻¹' (W i).disk.boundary ∧
          C.exit = (fun v => eucl (d.planeVertex v)) ⁻¹' (W j).disk.boundary := by
  classical
  by_cases nh : Nonempty (AnnularMarkedNestedFamily d r (eucl (A.z hole)))
  · exact Or.inl nh
  obtain ⟨S,b,R,o,Q,W,hd,emb,dis,rad⟩ := h
  refine Or.inr ⟨S,b,R,o,Q,W,hd,emb,dis,?_⟩
  intro i j nest consecutive
  apply actual_ordered_interior_segment A R ha emb (W i).walk (W j).walk
    (W i).cycle (W j).cycle (W i).disk (W j).disk
    (W i).boundary_eq (W j).boundary_eq nest r hr (W i).charged (W j).charged
  intro f hf
  obtain ⟨x,hx,w,hw⟩ := (rad i j nest consecutive f hf).resolve_left nh
  exact ⟨x,hx.imp ((W i).support_eq x).mp ((W j).support_eq x).mp,w,hw⟩

end Q23.Repair
#print axioms Q23.Repair.actual_packed_interior_segments
