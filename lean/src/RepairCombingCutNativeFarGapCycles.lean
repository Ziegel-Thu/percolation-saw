import RepairCombingCutHybridExteriorGuard
import RepairCombingCutMarkedNestsOfParity
import RepairCombingCutDrawnNooseDisjoint

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

private theorem zmod2_add_eq_zero_iff' (x y : ZMod 2) : x+y = 0 ↔ x = y := by
  revert x y
  decide

private theorem native_cycle_cover_of_labels {G : FiniteMultigraph} {d : LocalDrawing G}
    {a : G.Edge → ℝ → E} (A : NativeAtomicFaces d a) (C : GraphCycle G) (L : List G.Edge)
    (eq : ∀ q, q ∈ L ↔ q ∈ C.edgeSet) :
    cover (A.cycleAtoms C) = Graph.edgesCover a L := by
  rw [A.cycleAtoms_exact_cover]
  ext x
  rw [mem_iUnion₂,Graph.mem_edgesCover_iff]
  exact ⟨fun ⟨q,h,hp⟩ => ⟨q,(eq _).mpr h,hp⟩,fun ⟨q,h,hp⟩ => ⟨q,(eq _).mp h,hp⟩⟩

/-- When a full ball misses all packed seams and the hole, every tested
old frontier yields a genuine nonessential ring. -/
theorem native_nonessential_cycles_of_avoiding_hybrid_ball
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) [Finite (OverlayFace A.routes.full)]
    {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (hb : Graph.IsDrawing S.augmentedGraph b) (simple : SimpleFiniteGraph G)
    (marks : Set E) (off : Disjoint (Graph.pointSet d.asPlaneGraph a) marks)
    (offNew : ∀ e, Disjoint (cover (R.oldPiece e)) marks)
    (side : ∀ ⦃e u v L⦄, d.asPlaneGraph.IsCycleThrough e u v L → ∀ D : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover a (e::L) →
        ∃ D' : JordanDisk, D'.boundary = eucl '' Graph.edgesCover b ((e::L).map Sum.inl) ∧
          ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ D'.openDisk)
    (ray o : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (genA : ∀ p ∈ A.routes.full, hgt ray p.1 ≠ hgt ray p.2)
    (genB : ∀ p ∈ R.label.edgePieces, hgt ray p.1 ≠ hgt ray p.2)
    (extGuard : ∀ (D : JordanDisk) (T : Set E), T ⊆ cover R.label.edgePieces →
      D.boundary = eucl '' T → eucl o ∉ D.closedDisk)
    (root hole : OverlayFace A.routes.full) (K : ℕ)
    (rootMark : A.z root ∈ marks) (holeMark : A.z hole ∈ marks)
    (Q : Finset (Finset ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)))
    (hit : ∀ s, ActualShortSeam R.label (hybridOriginalColor (nativeFaceIncidence d a A.z))
        (2*K) (eucl (R.label.point (Sum.inl (.inl hole)))) (eucl o) s →
      ∃ t ∈ Q, ¬ Disjoint s t)
    (far : K ≤ (faceContactGraph (nativeFaceIncidence d a A.z)).dist root hole)
    (hHole : Sum.inl (.inl hole) ∉ frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z)) (Sum.inl (.inl root)) (2*K))
    (avoid : ∀ t ∈ Q, Disjoint (frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z)) (Sum.inl (.inl root)) (2*K)) (↑t : Set _)) :
    ∃ C : Fin K → GraphCycle G, ∃ D : Fin K → JordanDisk,
      (∀ l, (D l).boundary = eucl '' cover (A.cycleAtoms (C l)) ∧
        eucl (A.z root) ∈ (D l).openDisk ∧ eucl (A.z hole) ∉ (D l).closedDisk) ∧
      Pairwise (fun u v => Disjoint (C u).vertexSet (C v).vertexSet) := by
  classical
  let I := nativeFaceIncidence d a A.z
  let H := hybridRadialGraph I
  have g2 : ∀ ⦃u v⦄, H.Adj u v → ∀ p ∈ R.label.pieces u v, hgt ray p.1 ≠ hgt ray p.2 :=
    fun _ _ h p hp => genB p (R.label.mem_edgePieces_of_adj h hp)
  have oldGen (e : G.Edge) (p : Piece) (hp : p ∈ R.oldPiece e) :
      hgt ray p.1 ≠ hgt ray p.2 := genB p (R.mem_edgePieces_of_oldPiece e hp)
  obtain ⟨C,layer,odd,vertexDis⟩ := A.radial_layers_have_disjoint_odd_original_cycles
    ha ray hRay genA root hole K far
  have even (k : ℕ) (hk : k ≤ K) (C : GraphCycle G)
      (front : C.edgeSet ⊆ radialLayerFrontier A.left A.right ((faceContactGraph I).dist root) k) :
      (∑ e ∈ C.edgeFinset, (parity ray (R.oldPiece e) (R.label.point (Sum.inl (.inl hole))) +
          parity ray (R.oldPiece e) o)) = 0 := by
    have n : 2*k ≤ 2*K := Nat.mul_le_mul_left _ hk
    have sub := @frontierBall_mono_radius _ H (Sum.inl (.inl root)) _ _ n
    exact R.no_essential_frontier_in_avoiding_ball hb A.allEdges A.left A.right root k (2*K)
      C (A.reachable root) A.incident front ray o (Sum.inl (.inl hole)) hRay g2 Q hit n
      (fun h => hHole (sub h))
      (fun t ht => Set.disjoint_left.mpr fun x hx hm => Set.disjoint_left.mp (avoid t ht) (sub hx) hm)
      (fun w D hD => extGuard D _ (R.label.induced_walkCover_subset_edgePieces w) hD)
  have plus (l : Fin K) : ∃ D : JordanDisk, D.boundary = eucl '' cover (A.cycleAtoms (C l)) ∧
      eucl (A.z root) ∈ D.openDisk ∧ eucl (A.z hole) ∉ D.closedDisk := by
    let C' := C l
    obtain ⟨e,x,y,L,cyc,labels,_⟩ := d.graphCycle_asPlaneGraph simple C'
      (A.allEdges.symm ▸ subset_univ _)
    have aCov := native_cycle_cover_of_labels A C' (e::L) labels
    have bCov := R.oldCyclePieces_cover_of_labels C' (e::L) labels
    obtain ⟨D,hD⟩ := A.exists_cycleAtoms_disk ha simple C'
    obtain ⟨D',hD',preserve⟩ := side cyc D (by rwa [aCov] at hD)
    have hbCov : D'.boundary = eucl '' cover (R.oldCyclePieces C') := by rwa [bCov]
    let U := R.oldCyclePieces C'
    have pre : cover U = eucl ⁻¹' D'.boundary := by
      change cover (R.oldCyclePieces C') = _
      rw [hbCov,Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective]
    have outside := extGuard D' (cover U) (R.oldCycleCover_subset_edgePieces C') hbCov
    have parityRoot := native_cycle_parity_transfers_to_actual_hybrid A R ha hb simple
      marks off offNew side C' ray (A.z root) hRay genA oldGen rootMark
    have parityHole := native_cycle_parity_transfers_to_actual_hybrid A R ha hb simple
      marks off offNew side C' ray (A.z hole) hRay genA oldGen holeMark
    have diff : parity ray U (A.z root) ≠ parity ray U (A.z hole) := by
      have h := odd l
      rw [Finset.sum_add_distrib,← frontier_parity_flatMap,← frontier_parity_flatMap] at h
      change parity ray (A.cycleAtoms C') (A.z root) +
        parity ray (A.cycleAtoms C') (A.z hole) ≠ 0 at h
      rw [parityRoot,parityHole] at h
      exact fun he => h ((zmod2_add_eq_zero_iff' _ _).mpr he)
    have same : parity ray U (A.z hole) = parity ray U o := by
      have h := even (l.val+1) (Nat.succ_le_of_lt l.isLt) C' (layer l)
      rw [R.facePoint,Finset.sum_add_distrib,← frontier_parity_flatMap,← frontier_parity_flatMap] at h
      exact (zmod2_add_eq_zero_iff' _ _).mp h
    have newClear (m : E) (hm : m ∈ marks) : m ∉ cover U := by
      intro h
      change m ∈ cover (R.oldCyclePieces C') at h
      rw [R.oldCyclePieces_exact_cover] at h
      obtain ⟨e,he,hm'⟩ := mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (offNew e) ((R.oldCarrier e).symm ▸ hm') hm
    have newDirection (p : Piece) (hp : p ∈ U) : hgt ray p.1 ≠ hgt ray p.2 := by
      obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hp
      exact oldGen e p he
    have positions := D'.parity_pair_places_marked_ring U pre (R.oldCyclePieces_closed C')
      ray (A.z root) (A.z hole) o hRay newDirection (newClear _ rootMark)
      (newClear _ holeMark) outside (same ▸ diff) same
    have holeNotIn : eucl (A.z hole) ∉ D.openDisk := fun h =>
      positions.2 (by rw [← D'.closure_openDisk]; exact subset_closure ((preserve _ holeMark).mp h))
    have holeNotClosed : eucl (A.z hole) ∉ D.closedDisk := by
      intro h
      have ob : eucl (A.z hole) ∈ D.boundary := by
        rw [D.boundary_eq_closed_sdiff_open]
        exact ⟨h,holeNotIn⟩
      rw [hD] at ob
      obtain ⟨x,hx,heq⟩ := ob
      have hh := Q23.External.planeHomeomorph.injective heq
      rw [hh,aCov] at hx
      obtain ⟨g,hg,hy⟩ := Graph.mem_edgesCover_iff.mp hx
      exact Set.disjoint_left.mp off (Graph.edgeArc_subset_pointSet (A.edgeLabel g).property hy) holeMark
    exact ⟨D,hD,(preserve _ rootMark).mpr positions.1,holeNotClosed⟩
  choose D hD using plus
  exact ⟨C,D,hD,vertexDis⟩

/-- A genuine band too far from either bounding short seam contains K
distinct original face-frontier rings. They enclose the root but not the
hole. This does not assume that the arbitrary exterior-face sample is
geometrically outside every hybrid seam. -/
theorem native_nonessential_cycles_of_far_consecutive_hybrid_gap
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) [Finite (OverlayFace A.routes.full)]
    {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (hb : Graph.IsDrawing S.augmentedGraph b) (simple : SimpleFiniteGraph G)
    (marks : Set E) (off : Disjoint (Graph.pointSet d.asPlaneGraph a) marks)
    (offNew : ∀ e, Disjoint (cover (R.oldPiece e)) marks)
    (side : ∀ ⦃e u v L⦄, d.asPlaneGraph.IsCycleThrough e u v L → ∀ D : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover a (e::L) →
        ∃ D' : JordanDisk, D'.boundary = eucl '' Graph.edgesCover b ((e::L).map Sum.inl) ∧
          ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ D'.openDisk)
    (ray o : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (genA : ∀ p ∈ A.routes.full, hgt ray p.1 ≠ hgt ray p.2)
    (genB : ∀ p ∈ R.label.edgePieces, hgt ray p.1 ≠ hgt ray p.2)
    (extGuard : ∀ (D : JordanDisk) (T : Set E), T ⊆ cover R.label.edgePieces →
      D.boundary = eucl '' T → eucl o ∉ D.closedDisk)
    (root hole : OverlayFace A.routes.full) (K : ℕ)
    (rootMark : A.z root ∈ marks) (holeMark : A.z hole ∈ marks)
    (Q : Finset (Finset ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)))
    (W : (s : Q) → ActualShortSeam R.label (hybridOriginalColor (nativeFaceIncidence d a A.z))
        (2*K) (eucl (R.label.point (Sum.inl (.inl hole)))) (eucl o) s.val)
    (hit : ∀ s, ActualShortSeam R.label (hybridOriginalColor (nativeFaceIncidence d a A.z))
        (2*K) (eucl (R.label.point (Sum.inl (.inl hole)))) (eucl o) s →
      ∃ t ∈ Q, ¬ Disjoint s t)
    (i j : Q)
    (consec : ∀ l : Q, (W l).disk.closedDisk ⊆ (W i).disk.closedDisk ∨
        (W j).disk.closedDisk ⊆ (W l).disk.closedDisk)
    (start : eucl (A.z root) ∈ openAnnulus (W j).disk (W i).disk)
    (lo : Disjoint (frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z))
        (Sum.inl (.inl root)) (2*K)) (↑i.val : Set _))
    (hi : Disjoint (frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z))
        (Sum.inl (.inl root)) (2*K)) (↑j.val : Set _)) :
    ∃ C : Fin K → GraphCycle G, ∃ D : Fin K → JordanDisk,
      (∀ l, (D l).boundary = eucl '' cover (A.cycleAtoms (C l)) ∧
        eucl (A.z root) ∈ (D l).openDisk ∧ eucl (A.z hole) ∉ (D l).closedDisk) ∧
      Pairwise (fun u v => Disjoint (C u).vertexSet (C v).vertexSet) := by
  let I := nativeFaceIncidence d a A.z
  let H := hybridRadialGraph I
  have emb := R.polylineEmbedded hb A.allEdges
  have far := R.hole_face_dist_gt_of_avoiding_band emb (W i) (W j)
    root hole (by rw [R.facePoint]) (A.reachable root hole) lo hi start
  have hHole : Sum.inl (.inl hole) ∉ frontierBall H (Sum.inl (.inl root)) (2*K) := by
    intro h
    have allBand := emb.frontierBall_points_in_gap (2*K) (W i).walk (W j).walk
      (W i).disk (W j).disk (W i).boundary_eq (W j).boundary_eq
      (Set.disjoint_left.mpr fun x hx h' => Set.disjoint_left.mp lo hx (((W i).support_eq x).2 h'))
      (Set.disjoint_left.mpr fun x hx h' => Set.disjoint_left.mp hi hx (((W j).support_eq x).2 h'))
      (by simpa only [R.facePoint] using start)
    have bad := (allBand _ h).2
    rw [← (W i).disk.closure_openDisk] at bad
    exact bad (subset_closure (W i).inside)
  have avoid := emb.frontierBall_avoids_packing_between_consecutive Q W i j
    (Sum.inl (.inl root)) (2*K) consec lo hi (by simpa only [R.facePoint] using start)
  exact native_nonessential_cycles_of_avoiding_hybrid_ball
    A R ha hb simple marks off offNew side ray o hRay genA genB extGuard root hole K
    rootMark holeMark Q hit far.le hHole avoid

end Q23.Repair
#print axioms Q23.Repair.native_nonessential_cycles_of_far_consecutive_hybrid_gap

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
variable (A : NativeAtomicFaces d a)

theorem vertex_point_on_cycle_of_inc {C : GraphCycle G} {e : G.Edge} {x : E}
    (he : e ∈ C.edgeSet) (inc : d.asPlaneGraph.Inc e x) :
    x ∈ d.planeVertex '' C.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  obtain ⟨y,h⟩ := inc
  have either : x = d.planeVertex (G.src (C.edge i)) ∨ x = d.planeVertex (G.dst (C.edge i)) :=
    h.2.imp And.left And.left
  let j := cycleNext C.length (by have := C.length_ge_two; omega) i
  rcases C.incidence i with ⟨p,q⟩|⟨p,q⟩ <;> rcases either with h|h
  · exact ⟨C.vertex i,⟨i,rfl⟩,(congrArg d.planeVertex p).symm.trans h.symm⟩
  · exact ⟨C.vertex j,⟨j,rfl⟩,(congrArg d.planeVertex q).symm.trans h.symm⟩
  · exact ⟨C.vertex j,⟨j,rfl⟩,(congrArg d.planeVertex p).symm.trans h.symm⟩
  · exact ⟨C.vertex i,⟨i,rfl⟩,(congrArg d.planeVertex q).symm.trans h.symm⟩

theorem cycleAtoms_disjoint_of_vertex_disjoint (drawn : Graph.IsDrawing d.asPlaneGraph a)
    {C K : GraphCycle G} (hDis : Disjoint C.vertexSet K.vertexSet) :
    Disjoint (cover (A.cycleAtoms C)) (cover (A.cycleAtoms K)) := by
  rw [A.cycleAtoms_exact_cover,A.cycleAtoms_exact_cover]
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨e,he,hpe⟩ := mem_iUnion₂.mp hp
  obtain ⟨f,hf,hpf⟩ := mem_iUnion₂.mp hq
  have Cdis := hDis.image d.planeVertex_injective.injOn (subset_univ _) (subset_univ _)
  by_cases eq : e = f
  · subst f
    have hlink : d.asPlaneGraph.IsLink e (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
      ⟨(A.edgeLabel e).property,Or.inl ⟨rfl,rfl⟩⟩
    exact Set.disjoint_left.mp Cdis (vertex_point_on_cycle_of_inc he hlink.inc_left)
      (vertex_point_on_cycle_of_inc hf hlink.inc_left)
  · obtain ⟨_,hc,hk⟩ := drawn.edge_inter (A.edgeLabel e).property (A.edgeLabel f).property eq hpe hpf
    exact Set.disjoint_left.mp Cdis (vertex_point_on_cycle_of_inc he hc) (vertex_point_on_cycle_of_inc hf hk)

theorem cycleAtoms_cover_eq_original (simple : SimpleFiniteGraph G)
    (faithful : ∀ e, Graph.edgeArc a e = Graph.edgeArc d.asPlaneArc e)
    (C : GraphCycle G) :
    cover (A.cycleAtoms C) = eucl ⁻¹' d.cycleImage C := by
  obtain ⟨e,x,y,L,hC,labels,hTrace⟩ := d.graphCycle_asPlaneGraph simple C
    (A.allEdges.symm ▸ subset_univ _)
  rw [native_cycle_cover_of_labels A C (e::L) labels,← hTrace]
  simp [Graph.edgesCover,faithful]

/-- Return the exact production marked nested annular family when the
native carrier is the same physical carrier as the original section. -/
theorem marked_nestedFamily_of_native_jordan_rings (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G)
    (faithful : ∀ e, Graph.edgeArc a e = Graph.edgeArc d.asPlaneArc e)
    (r : ℕ) (C : Fin (r+1) → GraphCycle G) (D : Fin (r+1) → JordanDisk)
    (trace : ∀ i, (D i).boundary = eucl '' cover (A.cycleAtoms (C i)))
    (center hole : Q23.Repair.Plane) (contains : ∀ i, center ∈ (D i).openDisk)
    (excludes : ∀ i, hole ∉ (D i).closedDisk)
    (vertexDis : Pairwise (fun i j => Disjoint (C i).vertexSet (C j).vertexSet)) :
    Nonempty (AnnularMarkedNestedFamily d r hole) := by
  have dis : Pairwise (fun i j => Disjoint (D i).boundary (D j).boundary) := by
    intro i j hn
    rw [trace i,trace j]
    exact (A.cycleAtoms_disjoint_of_vertex_disjoint drawn (vertexDis hn)).image
      Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨σ,order⟩ := exists_strictly_sorted_essential_seams (r+1) D center contains dis
  let embed (i : Fin (r+1)) : EmbeddedJordanCycle d := {
    cycle := C i
    disk := D i
    edges_local := A.allEdges.symm ▸ subset_univ _
    image_eq_boundary := by
      rw [trace i,A.cycleAtoms_cover_eq_original simple faithful]
      exact (Q23.External.planeHomeomorph.surjective.image_preimage _).symm }
  exact ⟨⟨fun i => embed (σ i),fun i j h => order i j h,
    fun i j ne => vertexDis (fun h => ne (σ.injective h)),excludes (σ (Fin.last r))⟩⟩

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.marked_nestedFamily_of_native_jordan_rings

#print axioms Q23.Repair.native_nonessential_cycles_of_avoiding_hybrid_ball
