import RepairCombingCutPackedInteriorSegments
import RepairCombingCutTerminalFaceRoutes

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- Retain the ambient radius alternative for the *same* actual maximal
packing that produces the prior two-sided radius. This is proof data
for the low-width alternative, not a different treewidth theorem. -/
def NativePackedWithAmbientRadius
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (hole : OverlayFace A.routes.full) (r : ℕ) : Prop :=
    let F := OverlayFace A.routes.full
    let V := ((F ⊕ G.Edge) ⊕ G.Vertex)
    let I := nativeFaceIncidence d a A.z
    let H := hybridRadialGraph I
    ∃ (S : ActualFaceStarSystem d.asPlaneGraph a A.z)
      (b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E)
      (R : ActualHybridLabels d S b) (o : E) (Q : Finset (Finset V))
      (W : (s : Q) → ActualShortSeam R.label (hybridOriginalColor I) (2*(r+1))
        (eucl (R.label.point (Sum.inl (.inl hole)))) (eucl o) s.val),
      Graph.IsDrawing S.augmentedGraph b ∧ PolylineEmbedded R.label ∧
      Pairwise (fun i j => Disjoint (W i).disk.boundary (W j).disk.boundary) ∧
      (∀ i j : Q, (W i).disk.closedDisk ⊆ (W j).disk.openDisk →
        (∀ l : Q, (W l).disk.closedDisk ⊆ (W i).disk.closedDisk ∨
          (W j).disk.closedDisk ⊆ (W l).disk.closedDisk) →
        ∀ f : F, eucl (A.z f) ∈ openAnnulus (W j).disk (W i).disk →
          (Nonempty (AnnularMarkedNestedFamily d r (eucl (A.z hole)))) ∨
          ∃ x, (x ∈ i.val ∨ x ∈ j.val) ∧
            ∃ p : (R.label.closedBandGraph (W j).disk (W i).disk).Walk (.inl (.inl f)) x,
              p.length ≤ 2*(r+1)) ∧
      (∀ f : F,
        (∃ j : Q, ∃ v ∈ frontierBall H (Sum.inl (.inl f)) (2*(r+1)), v ∈ j.val) ∨
        Sum.inl (.inl hole) ∈ frontierBall H (Sum.inl (.inl f)) (2*(r+1)) ∨
        Nonempty (AnnularMarkedNestedFamily d r (eucl (A.z hole))))

theorem NativePackedWithAmbientRadius.interior_radius
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    {A : NativeAtomicFaces d a} {hole : OverlayFace A.routes.full} {r : ℕ}
    (h : NativePackedWithAmbientRadius A hole r) : NativePackedTwoSidedRadius A hole r := by
  obtain ⟨S,b,R,o,Q,W,draw,emb,dis,inter,_⟩ := h
  exact ⟨S,b,R,o,Q,W,draw,emb,dis,inter⟩

/-- The proof-side obligation to produce the shared certificate. Its
source hypotheses match the established interior-radius producer. -/
def SharedNativePackingRadiusProof : Prop :=
  ∀ {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected)
    (hole : OverlayFace A.routes.full) (r : ℕ)
    (reflect : NativeNestReflection A (eucl (A.z hole)) r),
    NativePackedWithAmbientRadius A hole r

/-- Composition check for the established interior branch: the new
certificate is consumed with the actual placed-band chains and without
weakening any names, endpoints or old-edge membership statements. -/
theorem interior_radius_from_shared_native_radius
    (proveRadius : SharedNativePackingRadiusProof)
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected)
    (hole : OverlayFace A.routes.full) (r : ℕ)
    (reflect : NativeNestReflection A (eucl (A.z hole)) r) :
    NativePackedTwoSidedRadius A hole r :=
  (proveRadius A ha simple poly two hole r reflect).interior_radius

/-- Composition check for the terminal branch, directly on the same
specified packing. A cap is not assumed here. -/
theorem terminal_and_empty_routes_from_ambient
    {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
    (emb : PolylineEmbedded P) {charge : V → Bool} {budget : ℕ} {outside : Q23.Repair.Plane}
    (hole : V) (Q : Finset (Finset V))
    (W : (s : Q) → ActualShortSeam P charge budget (eucl (P.point hole)) outside s.val)
    (n : ℕ) (Other : Prop)
    (ambient : ∀ root : V,
      (∃ j : Q, ∃ v ∈ frontierBall H root n, v ∈ j.val) ∨ hole ∈ frontierBall H root n ∨ Other) :
    (∀ (i : Q) (root : V) (side : Bool), eucl (P.point root) ∈ (W i).disk.strictSide side →
      (if side then ∀ j : Q, (W i).disk.closedDisk ⊆ (W j).disk.closedDisk
       else ∀ j : Q, (W j).disk.closedDisk ⊆ (W i).disk.closedDisk) →
      eucl (P.point hole) ∈ (W i).disk.openDisk →
      (∃ y, (y ∈ (W i).walk.support ∨ (side = true ∧ y = hole)) ∧
        ∃ p : (P.closedSideGraph (W i).disk side).Walk root y, p.length ≤ n) ∨ Other) ∧
    (Q = ∅ → ∀ root : V, hole ∈ frontierBall H root n ∨ Other) := by
  constructor
  · intro i root side start extreme inside
    exact emb.terminal_side_route_or_other hole root Q W i n side Other start extreme inside (ambient root)
  · intro empty root
    obtain ⟨j,_,_,_⟩ | hh := ambient root
    · exact (Finset.notMem_empty j.val (by simpa only [empty] using j.property)).elim
    · exact hh

/-- The shared certificate consumes the established native redraw of
the exact original local drawing, anchored at the actual off-graph
marker, not an arbitrary point in the same face. -/
theorem original_section_shared_radius_from_producer
    (produce : SharedNativePackingRadiusProof)
    {G : FiniteMultigraph} (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (two : d.asPlaneGraph.IsTwoConnected)
    (u : Q23.Repair.Plane) (off : u ∉ d.graphImage univ d.localEdges) (r : ℕ) :
    ∃ (a : G.Edge → ℝ → E) (B : NativeAtomicFaces d a) (hole : OverlayFace B.routes.full),
      eucl (B.z hole) = u ∧ NativePackedWithAmbientRadius B hole r := by
  obtain ⟨N⟩ := d.exists_nativeNestingRedraw simple full u off
  obtain ⟨A⟩ := exists_nativeAtomicFaces d full N.drawing N.drawn N.polygonal two
  obtain ⟨B,hole,anchor⟩ := A.exists_anchor_face _ N.markerOff
  have eq : eucl (B.z hole) = u := by rw [anchor,Q23.External.planeHomeomorph.apply_symm_apply]
  refine ⟨N.drawing,B,hole,eq,?_⟩
  apply produce B N.drawn simple N.polygonal two hole r
  rw [eq]
  exact N.reflection B simple r

end Q23.Repair
#print axioms Q23.Repair.interior_radius_from_shared_native_radius
#print axioms Q23.Repair.terminal_and_empty_routes_from_ambient
#print axioms Q23.Repair.original_section_shared_radius_from_producer
