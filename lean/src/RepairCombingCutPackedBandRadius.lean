import RepairCombingCutBandFirstContact

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}

theorem exists_incident_native_face (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (v : G.Vertex) : ∃ f, v ∈ nativeFaceIncidence d a A.z f := by
  have hV : d.planeVertex v ∈ V(d.asPlaneGraph) := mem_range_self _
  have h : d.planeVertex v ∈ Graph.pointSet d.asPlaneGraph a :=
    Graph.vertexSet_subset_pointSet hV
  rw [← A.cover_eq,A.routes.full_cover] at h
  obtain ⟨e,he⟩ := mem_iUnion.mp h
  have hl : d.asPlaneGraph.IsLink e.val (d.planeVertex (G.src e.val)) (d.planeVertex (G.dst e.val)) :=
    ⟨e.property,Or.inl ⟨rfl,rfl⟩⟩
  have inc : G.IncidentAt e.val v :=
    (ha.vertex_mem_edgeArc hl hV he).imp
      (fun h => (d.planeVertex_injective h).symm) (fun h => (d.planeVertex_injective h).symm)
  exact ⟨A.left e.val,(A.incident e.val v inc).1⟩

end NativeAtomicFaces

def NativePackedTwoSidedRadius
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
            ∃ p : (R.label.closedBandGraph (W j).disk (W i).disk).Walk (Sum.inl (.inl f)) x,
              p.length ≤ 2*(r+1))

def NativeNestReflection
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (u : Q23.Repair.Plane) (r : ℕ) : Prop :=
  ∀ (C : Fin (r+1) → GraphCycle G) (D : Fin (r+1) → JordanDisk),
    (∀ i, (D i).boundary = eucl '' cover (A.cycleAtoms (C i))) →
    (∃ m : Q23.Repair.Plane, ∀ i, m ∈ (D i).openDisk) →
    (∀ i, u ∉ (D i).closedDisk) →
    Pairwise (fun i j => Disjoint (C i).vertexSet (C j).vertexSet) →
    Nonempty (AnnularMarkedNestedFamily d r u)

/-- Construct a single actual packed short-seam model and discharge the
two-sided band radius alternative on the exact original carrier. In
the absence of K= r+1 real contractible surrounding cycles, every face
point of an interior consecutive band has a length at most 2K *within
that band* to one of its two seams. -/
theorem exists_packed_hybrid_with_twoSided_band_radius_of_reflection
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a)
    (ha : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected)
    (hole : OverlayFace A.routes.full) (r : ℕ)
    (reflect : NativeNestReflection A (eucl (A.z hole)) r) :
    NativePackedTwoSidedRadius A hole r
 := by
  classical
  let F := OverlayFace A.routes.full
  let V := ((F ⊕ G.Edge) ⊕ G.Vertex)
  let I := nativeFaceIncidence d a A.z
  let H := hybridRadialGraph I
  let K := r+1
  letI : Finite F := A.finiteFaces
  letI : Finite V := inferInstance
  let marks : Set E := Set.range A.z
  have hF : Function.Injective (fun f => Graph.face d.asPlaneGraph a (A.z f)) := by
    intro f g he
    exact Subtype.ext ((A.actual f).2.trans (he.trans (A.actual g).2.symm))
  have off : Disjoint (Graph.pointSet d.asPlaneGraph a) marks := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨f,rfl⟩
    exact (A.actual f).1 hx
  obtain ⟨S,b,R,hb,emb,offNew,side⟩ := exists_actual_marked_hybrid_model d simple A.allEdges
    a ha poly two A.z (fun f => (A.actual f).1) hF marks (finite_range _) off
  let all := A.routes.full ++ R.label.edgePieces
  have nd : ∀ p ∈ all, p.Nondeg := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact (A.routes.full_clean ha).nondeg p h
    · exact R.label.edgePieces_nondeg R.pieces_nondeg p h
  obtain ⟨ray,hRay,g⟩ := exists_direction_hgt_ne all nd
  have genA (p : Piece) (hp : p ∈ A.routes.full) : hgt ray p.1 ≠ hgt ray p.2 :=
    g p (List.mem_append_left _ hp)
  have genB (p : Piece) (hp : p ∈ R.label.edgePieces) : hgt ray p.1 ≠ hgt ray p.2 :=
    g p (List.mem_append_right _ hp)
  obtain ⟨o,_,ext⟩ := exists_exterior_outside_every_supported_disk
    (isCompact_cover R.label.edgePieces).isBounded hRay
  let m := eucl (R.label.point (Sum.inl (.inl hole)))
  obtain ⟨Q,W,_,dis,hit⟩ := emb.exists_maximal_actual_short_seams
    (hybridOriginalColor I) (2*K) m (eucl o)
  refine ⟨S,b,R,o,Q,W,hb,emb,dis,?_⟩
  intro i j nest consec f start
  let U := frontierBall H (Sum.inl (.inl f)) (2*K)
  have clip {y : V} (hy : y ∈ U) (hp : y ∈ i.val ∨ y ∈ j.val) :
      ∃ x, (x ∈ i.val ∨ x ∈ j.val) ∧
        ∃ p : (R.label.closedBandGraph (W j).disk (W i).disk).Walk (Sum.inl (.inl f)) x,
          p.length ≤ 2*K := by
    obtain ⟨w,hw⟩ := hy
    have last := hp.imp (fun h => ((W i).support_eq _).mp h) (fun h => ((W j).support_eq _).mp h)
    obtain ⟨x,hx,p,hp'⟩ := emb.exists_short_first_hit_walk_in_closedBand w (W i).walk (W j).walk
      (W i).cycle (W j).cycle (W i).disk (W j).disk (W i).boundary_eq (W j).boundary_eq nest
      (by simpa only [R.facePoint] using start) last
    refine ⟨x,hx.imp (fun h => ((W i).support_eq _).mpr h)
      (fun h => ((W j).support_eq _).mpr h),p,hp'.trans hw⟩
  by_cases near : ∃ x ∈ U, x ∈ i.val ∨ x ∈ j.val
  · obtain ⟨x,hx,hm⟩ := near
    exact Or.inr (clip hx hm)
  have lo : Disjoint U (↑i.val : Set V) :=
    Set.disjoint_left.mpr fun x hx hy => near ⟨x,hx,Or.inl hy⟩
  have hi : Disjoint U (↑j.val : Set V) :=
    Set.disjoint_left.mpr fun x hx hy => near ⟨x,hx,Or.inr hy⟩
  obtain ⟨C,D,hd,vertexDis⟩ := native_nonessential_cycles_of_far_consecutive_hybrid_gap
    A R ha hb simple marks off offNew side ray o hRay genA genB ext f hole K
    (mem_range_self _) (mem_range_self _) Q W hit i j consec start lo hi
  exact Or.inl (reflect C D (fun i => (hd i).1) ⟨eucl (A.z f),fun i => (hd i).2.1⟩
    (fun i => (hd i).2.2) vertexDis)

theorem exists_packed_hybrid_with_twoSided_band_radius
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected)
    (faithful : ∀ e, Graph.edgeArc a e = Graph.edgeArc d.asPlaneArc e)
    (hole : OverlayFace A.routes.full) (r : ℕ) :
    NativePackedTwoSidedRadius A hole r := by
  apply exists_packed_hybrid_with_twoSided_band_radius_of_reflection A ha simple poly two hole r
  intro C D tr centers ho vertexDis
  obtain ⟨m,hm⟩ := centers
  exact A.marked_nestedFamily_of_native_jordan_rings ha simple faithful r C D tr _ _ hm ho vertexDis

end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.exists_incident_native_face
#print axioms Q23.Repair.exists_packed_hybrid_with_twoSided_band_radius
