import RepairCombingCutPackedBandRadius
import RepairTightenFiniteCycles
import Schoenflies.ArcComplementPrep
import Mathlib.Topology.Baire.Lemmas

open Set Schoenflies Metric
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- A planar arc cannot contain a Jordan subcurve: the two distinct
subarcs cut from that subcurve would violate uniqueness of subarcs in
the containing arc. Thus this fact also covers wild source arcs. -/
theorem planar_arc_interior_empty {A : Set E} (arc : IsArc A) : interior A = ∅ := by
  obtain ⟨f,hc,hi,im⟩ := arc
  have arc' : IsArcBetween A (f 0) (f 1) := ⟨f,hc,hi,im,rfl,rfl⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let C := frontier (Schoenflies.Plane.closedSquare x (s/2))
  have cj : IsJordanCurve C := Schoenflies.isJordanCurve_frontier_closedSquare x (half_pos hs)
  have cSub : C ⊆ A := by
    have hClosed := Schoenflies.Plane.isClosed_closedSquare x (s/2)
    have h : C ⊆ Schoenflies.Plane.closedSquare x (s/2) :=
      hClosed.closure_eq ▸ frontier_subset_closure
    exact h.trans ((Schoenflies.Plane.closedSquare_subset_ball hs).trans (sub.trans interior_subset))
  obtain ⟨u,hu,v,hv,ne⟩ := cj.exists_ne
  obtain ⟨L,R,hLR⟩ := exists_isCutPair cj hu hv ne
  exact hLR.ne (hLR.fst.eq_of_subset_arc hLR.snd arc'
    (hLR.fst_subset.trans cSub) (hLR.snd_subset.trans cSub))

/-- A finite embedded graph has dense exterior even before any
polygonal approximation. Thus open witnesses can be protected without
accidentally asking the redraw to avoid a point on an old arc. -/
theorem Graph.IsDrawing.dense_original_exterior {B : Type*} {G : Graph E B}
    [G.Finite] {a : B → ℝ → E} (h : Graph.IsDrawing G a) :
    Dense (Graph.exterior G a) := by
  have edgeDense (e : B) (he : e ∈ E(G)) : Dense (Graph.edgeArc a e)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (planar_arc_interior_empty (h.isArc_edgeArc he))
  have es : Dense (⋂ e ∈ E(G), (Graph.edgeArc a e)ᶜ) :=
    dense_biInter_of_isOpen (fun e he => (h.isCompact_edgeArc he).isClosed.isOpen_compl)
      (Graph.finite_edgeSet (G := G)).countable edgeDense
  have vs : Dense (V(G)ᶜ : Set E) := Set.Countable.dense_compl ℝ (Graph.finite_vertexSet (G := G)).countable
  have hs := vs.inter_of_isOpen_left es (Graph.finite_vertexSet (G := G)).isClosed.isOpen_compl
  convert hs using 1
  ext x
  simp [Graph.exterior,Graph.pointSet,not_or]

private theorem originalDisk_not_included_has_free_mark {G : FiniteMultigraph}
    (d : LocalDrawing G) (simple : SimpleFiniteGraph G) (A B : JordanDisk)
    (notInc : ¬ A.closedDisk ⊆ B.closedDisk) :
    ∃ x ∈ A.openDisk, x ∉ B.closedDisk ∧ x ∉ d.graphImage univ d.localEdges := by
  have desired : (A.openDisk \ B.closedDisk).Nonempty := by
    by_contra! absent
    apply notInc
    have sub : A.openDisk ⊆ B.closedDisk := by
      intro x hx
      by_contra h
      have bad : x ∈ A.openDisk \ B.closedDisk := ⟨hx,h⟩
      rw [absent] at bad
      exact bad.elim
    rw [← A.closure_openDisk]
    exact closure_minimal sub B.closedDisk_isClosed
  have dist := Graph.IsDrawing.dense_original_exterior (d.isDrawing_asPlaneGraph simple)
  let openSet : Set E := eucl ⁻¹' (A.openDisk \ B.closedDisk)
  have ho : IsOpen openSet :=
    (A.openDisk_isOpen.sdiff B.closedDisk_isClosed).preimage Q23.External.planeHomeomorph.continuous
  have hn : openSet.Nonempty := by
    obtain ⟨p,hp⟩ := desired
    obtain ⟨x,rfl⟩ := Q23.External.planeHomeomorph.surjective p
    exact ⟨x,hp⟩
  obtain ⟨x,hx,hy⟩ := dist.exists_mem_open ho hn
  have hy' : eucl x ∉ d.graphImage univ d.localEdges := by
    change x ∉ Graph.pointSet d.asPlaneGraph d.asPlaneArc at hx
    rw [d.asPlaneGraph_pointSet] at hx
    exact hx
  exact ⟨eucl x,hy.1,hy.2,hy'⟩

end Q23.Repair
#print axioms Q23.Repair.planar_arc_interior_empty
#print axioms Q23.Repair.Graph.IsDrawing.dense_original_exterior

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

def nativeCycleCarrier {G : FiniteMultigraph} (a : G.Edge → ℝ → E) (C : GraphCycle G) : Set E :=
  ⋃ e ∈ C.edgeSet, Graph.edgeArc a e

/-- A polygonal redraw can reflect containment for *all* original
cycles simultaneously. The initial redrawing need not know the face
root or which cycles a later quantitative argument will select. -/
structure NativeNestingRedraw {G : FiniteMultigraph} (d : LocalDrawing G) (u : Q23.Repair.Plane) where
  drawing : G.Edge → ℝ → E
  drawn : Graph.IsDrawing d.asPlaneGraph drawing
  polygonal : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc drawing e)
  oldDisks : GraphCycle G → JordanDisk
  oldBoundary : ∀ C, (oldDisks C).boundary = d.cycleImage C
  markerOff : Q23.External.planeHomeomorph.symm u ∈ Graph.exterior d.asPlaneGraph drawing
  reflectsContainment : ∀ C K (D J : JordanDisk),
    D.boundary = eucl '' nativeCycleCarrier drawing C →
    J.boundary = eucl '' nativeCycleCarrier drawing K →
    D.closedDisk ⊆ J.closedDisk → (oldDisks C).closedDisk ⊆ (oldDisks K).closedDisk
  reflectsMarkerOutside : ∀ C (D : JordanDisk),
    D.boundary = eucl '' nativeCycleCarrier drawing C →
    u ∉ D.closedDisk → u ∉ (oldDisks C).closedDisk

private theorem nativeCycleCarrier_edgesCover {G : FiniteMultigraph} (a : G.Edge → ℝ → E)
    (C : GraphCycle G) (L : List G.Edge) (lab : ∀ e, e ∈ L ↔ e ∈ C.edgeSet) :
    nativeCycleCarrier a C = Graph.edgesCover a L := by
  ext x
  rw [nativeCycleCarrier,mem_iUnion₂,Graph.mem_edgesCover_iff]
  exact ⟨fun ⟨e,h,p⟩ => ⟨e,(lab e).mpr h,p⟩,fun ⟨e,h,p⟩ => ⟨e,(lab e).mp h,p⟩⟩

theorem LocalDrawing.exists_nativeNestingRedraw {G : FiniteMultigraph} (d : LocalDrawing G)
    (simple : SimpleFiniteGraph G) (full : d.localEdges = univ) (u : Q23.Repair.Plane)
    (offU : u ∉ d.graphImage univ d.localEdges) :
    Nonempty (NativeNestingRedraw d u) := by
  classical
  letI : Finite (GraphCycle G) := GraphCycle.finite G
  have disks (C : GraphCycle G) : ∃ D : JordanDisk, D.boundary = d.cycleImage C :=
    d.exists_cycleJordanDisk C (full.symm ▸ subset_univ _)
  choose D hD using disks
  let bad := {p : GraphCycle G × GraphCycle G // ¬ (D p.1).closedDisk ⊆ (D p.2).closedDisk}
  letI : Finite bad := inferInstance
  have hMarker (p : bad) :
      ∃ x ∈ (D p.val.1).openDisk, x ∉ (D p.val.2).closedDisk ∧ x ∉ d.graphImage univ d.localEdges :=
    originalDisk_not_included_has_free_mark d simple _ _ p.property
  choose z zInside zOutside zOff using hMarker
  let marks : Set Q23.Repair.Plane := insert u (Set.range z)
  have hmarks : marks.Finite := (finite_range z).insert _
  have markOff (x : Q23.Repair.Plane) (hx : x ∈ marks) : x ∉ d.graphImage univ d.localEdges := by
    rcases Set.mem_insert_iff.mp hx with rfl|h
    · exact offU
    · obtain ⟨p,rfl⟩ := h
      exact zOff p
  let M := eucl ⁻¹' marks
  have hM : M.Finite := hmarks.preimage Q23.External.planeHomeomorph.injective.injOn
  have hOff : Disjoint (Graph.pointSet d.asPlaneGraph d.asPlaneArc) M := by
    rw [d.asPlaneGraph_pointSet]
    exact Set.disjoint_left.mpr fun p hp hm => markOff _ hm hp
  obtain ⟨a,ha,poly,avoid,side⟩ := exists_selected_cycle_polygonal_redraw
    (d.isDrawing_asPlaneGraph simple) E(d.asPlaneGraph) subset_rfl M hM
    (hOff.mono_left (fun x hx => Or.inr hx))
  have markerOff : Q23.External.planeHomeomorph.symm u ∈ Graph.exterior d.asPlaneGraph a := by
    have memM : Q23.External.planeHomeomorph.symm u ∈ M := by
      change eucl (Q23.External.planeHomeomorph.symm u) ∈ marks
      rw [Q23.External.planeHomeomorph.apply_symm_apply]
      exact Set.mem_insert _ _
    intro hx
    rcases hx with hv|hc
    · exact Set.disjoint_left.mp hOff (Or.inl hv) memM
    · obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hc
      exact Set.disjoint_left.mp (avoid e he) hp memM
  have preserve (C : GraphCycle G) (B : JordanDisk)
      (hB : B.boundary = eucl '' nativeCycleCarrier a C)
      (m : Q23.Repair.Plane) (hm : m ∈ marks) : m ∈ (D C).openDisk ↔ m ∈ B.openDisk := by
    obtain ⟨e,x,y,L,cyc,lab,cov⟩ := d.graphCycle_asPlaneGraph simple C (full.symm ▸ subset_univ _)
    have hAll : ∀ e' ∈ e::L, e' ∈ E(d.asPlaneGraph) := by
      intro e' he
      rcases List.mem_cons.mp he with rfl|he
      · exact cyc.isLink.edge_mem
      · exact cyc.isPath.edge_mem he
    have hNative : (D C).boundary = eucl '' Graph.edgesCover d.asPlaneArc (e::L) := by
      rw [hD C,cov,Q23.External.planeHomeomorph.surjective.image_preimage]
    obtain ⟨D',hD',s⟩ := side cyc hAll (D C) hNative
    have eq : D'.boundary = B.boundary := by
      rw [hB,nativeCycleCarrier_edgesCover a C (e::L) lab,hD']
    have eqOpen : D'.openDisk = B.openDisk := by
      have hs := D'.schoenflies_inside_eq
      rw [eq,B.schoenflies_inside_eq] at hs
      exact (Set.preimage_injective.mpr Q23.External.planeHomeomorph.surjective) hs.symm
    have hmM : Q23.External.planeHomeomorph.symm m ∈ M := by
      change eucl (Q23.External.planeHomeomorph.symm m) ∈ marks
      rwa [Q23.External.planeHomeomorph.apply_symm_apply]
    have out := s (Q23.External.planeHomeomorph.symm m) hmM
    rwa [Q23.External.planeHomeomorph.apply_symm_apply,eqOpen] at out
  refine ⟨⟨a,ha,poly,D,hD,markerOff,?_,?_⟩⟩
  · intro C K B B' hB hB' h
    by_contra contrary
    let p : bad := ⟨(C,K),contrary⟩
    have hm : z p ∈ marks := Set.mem_insert_of_mem _ (mem_range_self _)
    have h1 := (preserve C B hB _ hm).mp (zInside p)
    have h2 : z p ∈ B'.openDisk := JordanDisk.openDisk_subset_of_closedDisk_subset h h1
    have bad := (preserve K B' hB' _ hm).mpr h2
    exact zOutside p (by rw [← (D K).closure_openDisk]; exact subset_closure bad)
  · intro C B hB h
    intro hC
    have notOpen : u ∉ (D C).openDisk := by
      intro ho
      have hOpen := (preserve C B hB u (Set.mem_insert _ _)).mp ho
      exact h (by rw [← B.closure_openDisk]; exact subset_closure hOpen)
    have boundary : u ∈ (D C).boundary := by
      rw [(D C).boundary_eq_closed_sdiff_open]
      exact ⟨hC,notOpen⟩
    rw [hD C] at boundary
    apply offU
    rcases boundary with h|h
    · exact Or.inl (Set.image_mono (subset_univ _) h)
    · obtain ⟨e,he,hn⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_iUnion₂.mpr ⟨e,full.symm ▸ mem_univ _,hn⟩)

end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.exists_nativeNestingRedraw

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

/-- Fix the representative of the actual face containing the marked
physical hole without changing any native face, edge-side label,
rotation or contact metric. -/
theorem NativeAtomicFaces.exists_anchor_face {G : FiniteMultigraph} {d : LocalDrawing G}
    {a : G.Edge → ℝ → E} (A : NativeAtomicFaces d a) (p : E)
    (off : p ∈ Graph.exterior d.asPlaneGraph a) :
    ∃ B : NativeAtomicFaces d a, ∃ hole : OverlayFace B.routes.full, B.z hole = p := by
  classical
  let F := OverlayFace A.routes.full
  have non : p ∉ cover A.routes.full := by rwa [A.cover_eq]
  let f := OverlayFace.atPoint p non
  let z (g : F) : E := if g = f then p else A.z g
  have actual (g : F) : z g ∈ Graph.exterior d.asPlaneGraph a ∧
      g.val = Graph.face d.asPlaneGraph a (z g) := by
    by_cases h : g = f
    · subst g
      rw [show z f = p from if_pos rfl]
      refine ⟨off,?_⟩
      change connectedComponentIn (cover A.routes.full)ᶜ p =
        connectedComponentIn (Graph.pointSet d.asPlaneGraph a)ᶜ p
      rw [A.cover_eq]
    · simpa [z,h] using A.actual g
  have face (g : F) :
      Graph.face d.asPlaneGraph a (z g) = Graph.face d.asPlaneGraph a (A.z g) :=
    (actual g).2.symm.trans (A.actual g).2
  have inc : nativeFaceIncidence d a z = nativeFaceIncidence d a A.z := by
    funext f
    unfold nativeFaceIncidence
    rw [face f]
  let B : NativeAtomicFaces d a := {
    allEdges := A.allEdges
    routes := A.routes
    cover_eq := A.cover_eq
    finiteFaces := A.finiteFaces
    z := z
    actual := actual
    left := A.left
    right := A.right
    exactDual := A.exactDual
    boundary := fun e => by simp only [face]; exact A.boundary e
    incident := fun e v hv => by rw [inc]; exact A.incident e v hv
    atomL := A.atomL
    atomR := A.atomR
    atomic_windows := A.atomic_windows
    atomic_pairs := A.atomic_pairs
    rotation := A.rotation
    reachable := fun f g => by rw [inc]; exact A.reachable f g }
  exact ⟨B,f,if_pos rfl⟩

private theorem original_cycle_images_disjoint {G : FiniteMultigraph} (d : LocalDrawing G)
    (simple : SimpleFiniteGraph G) (full : d.localEdges = univ)
    {C K : GraphCycle G} (dis : Disjoint C.vertexSet K.vertexSet) :
    Disjoint (d.cycleImage C) (d.cycleImage K) := by
  obtain ⟨e,x,y,L,cC,labC,covC⟩ := d.graphCycle_asPlaneGraph simple C (full.symm ▸ subset_univ _)
  obtain ⟨f,u,v,Q,cK,labK,covK⟩ := d.graphCycle_asPlaneGraph simple K (full.symm ▸ subset_univ _)
  have vd := dis.image d.planeVertex_injective.injOn (subset_univ _) (subset_univ _)
  have hd : Disjoint (d.asPlaneGraph.coveredVertices (e::L)) (d.asPlaneGraph.coveredVertices (f::Q)) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨e',he,pe⟩ ⟨f',hf,pf⟩
    exact Set.disjoint_left.mp vd
      (NativeAtomicFaces.vertex_point_on_cycle_of_inc (d := d) ((labC _).mp he) pe)
      (NativeAtomicFaces.vertex_point_on_cycle_of_inc (d := d) ((labK _).mp hf) pf)
  have hd' := drawn_edge_carriers_disjoint_of_incident_vertices_disjoint
    (d.isDrawing_asPlaneGraph simple) (e::L) (f::Q)
    (fun g _ => show g ∈ d.localEdges from full.symm ▸ mem_univ g)
    (fun g _ => show g ∈ d.localEdges from full.symm ▸ mem_univ g) hd
  rw [covC,covK] at hd'
  have hi := hd'.image Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
  simpa only [Q23.External.planeHomeomorph.surjective.image_preimage] using hi

/-- Convert a sorted native nest back to the physical original graph,
without assuming its original arcs were polygonal or that a root
chosen later was one of the markers. -/
theorem NativeNestingRedraw.reflection {G : FiniteMultigraph} {d : LocalDrawing G}
    {u : Q23.Repair.Plane} (N : NativeNestingRedraw d u)
    (A : NativeAtomicFaces d N.drawing) (simple : SimpleFiniteGraph G) (r : ℕ) :
    NativeNestReflection A u r := by
  intro C D tr center hole vertexDis
  obtain ⟨m,hm⟩ := center
  have nDis : Pairwise (fun i j => Disjoint (D i).boundary (D j).boundary) := by
    intro i j h
    rw [tr i,tr j]
    exact (A.cycleAtoms_disjoint_of_vertex_disjoint N.drawn (vertexDis h)).image
      Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨σ,hs⟩ := exists_strictly_sorted_essential_seams (r+1) D m hm nDis
  have trace (i : Fin (r+1)) : (D i).boundary = eucl '' nativeCycleCarrier N.drawing (C i) := by
    rw [tr i,nativeCycleCarrier,A.cycleAtoms_exact_cover]
  let embed (i : Fin (r+1)) : EmbeddedJordanCycle d := {
    cycle := C (σ i)
    disk := N.oldDisks (C (σ i))
    edges_local := A.allEdges.symm ▸ subset_univ _
    image_eq_boundary := (N.oldBoundary (C (σ i))).symm }
  refine ⟨⟨embed,?_,?_,?_⟩⟩
  · intro i j h
    let X := N.oldDisks (C (σ i))
    let Y := N.oldDisks (C (σ j))
    have inc : X.closedDisk ⊆ Y.closedDisk :=
      N.reflectsContainment (C (σ i)) (C (σ j)) (D (σ i)) (D (σ j)) (trace _) (trace _)
        ((hs i j h).trans (by rw [← (D (σ j)).closure_openDisk]; exact subset_closure))
    have bd : Disjoint X.boundary Y.boundary := by
      change Disjoint (N.oldDisks (C (σ i))).boundary (N.oldDisks (C (σ j))).boundary
      rw [N.oldBoundary,N.oldBoundary]
      exact original_cycle_images_disjoint d simple A.allEdges
        (vertexDis (fun e => (Nat.ne_of_lt h) (congrArg Fin.val (σ.injective e))))
    intro p hp
    by_contra hn
    have bY : p ∈ Y.boundary := by
      rw [Y.boundary_eq_closed_sdiff_open]
      exact ⟨inc hp,hn⟩
    have xn : p ∉ X.openDisk := fun h => hn (JordanDisk.openDisk_subset_of_closedDisk_subset inc h)
    have bX : p ∈ X.boundary := by
      rw [X.boundary_eq_closed_sdiff_open]
      exact ⟨hp,xn⟩
    exact Set.disjoint_left.mp bd bX bY
  · intro i j h
    exact vertexDis (fun e => h (σ.injective e))
  · exact N.reflectsMarkerOutside _ _ (trace _) (hole _)

/-- End-to-end interior-band radius on the original continuous section.
The marked polygonal intermediary and hole-face anchor are constructed
inside this statement, not supplied as assumptions. -/
theorem exists_original_section_twoSided_band_radius {G : FiniteMultigraph}
    (d : LocalDrawing G) (simple : SimpleFiniteGraph G) (full : d.localEdges = univ)
    (two : d.asPlaneGraph.IsTwoConnected) (u : Q23.Repair.Plane)
    (off : u ∉ d.graphImage univ d.localEdges) (r : ℕ) :
    ∃ (a : G.Edge → ℝ → E) (B : NativeAtomicFaces d a) (hole : OverlayFace B.routes.full),
      eucl (B.z hole) = u ∧ NativePackedTwoSidedRadius B hole r := by
  obtain ⟨N⟩ := d.exists_nativeNestingRedraw simple full u off
  obtain ⟨A⟩ := exists_nativeAtomicFaces d full N.drawing N.drawn N.polygonal two
  obtain ⟨B,hole,anchor⟩ := A.exists_anchor_face _ N.markerOff
  have eq : eucl (B.z hole) = u := by rw [anchor,Q23.External.planeHomeomorph.apply_symm_apply]
  refine ⟨N.drawing,B,hole,eq,?_⟩
  apply exists_packed_hybrid_with_twoSided_band_radius_of_reflection B N.drawn simple N.polygonal two hole r
  rw [eq]
  exact N.reflection B simple r

end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.exists_anchor_face
#print axioms Q23.Repair.NativeNestingRedraw.reflection
#print axioms Q23.Repair.exists_original_section_twoSided_band_radius
