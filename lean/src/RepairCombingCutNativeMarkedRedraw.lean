import RepairCombingCutPlaneGraph
import RepairCombingCutNumberedPlanePath
import RepairCombingCutReassembledMarkedSides

open Set
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

private theorem native_link_as_plane {G : FiniteMultigraph} (d : LocalDrawing G)
    {e : G.Edge} {u v : G.Vertex} (hl : G.Incident e u v) (he : e ∈ d.localEdges) :
    d.asPlaneGraph.IsLink e (d.planeVertex u) (d.planeVertex v) := by
  refine ⟨he,?_⟩
  rcases hl with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨congrArg d.planeVertex h1.symm,congrArg d.planeVertex h2.symm⟩
  · exact Or.inr ⟨congrArg d.planeVertex h2.symm,congrArg d.planeVertex h1.symm⟩

/-- An actual Q23 indexed cycle is the same physical curve in the native
plane graph, including its exact labels and closing edge. -/
theorem LocalDrawing.graphCycle_asPlaneGraph {G : FiniteMultigraph} (d : LocalDrawing G)
    (simple : SimpleFiniteGraph G) (C : GraphCycle G) (localC : C.edgeSet ⊆ d.localEdges) :
    ∃ (e : G.Edge) (x y : E) (L : List G.Edge),
      d.asPlaneGraph.IsCycleThrough e x y L ∧
      (∀ q, q ∈ e::L ↔ q ∈ C.edgeSet) ∧
      Graph.edgesCover d.asPlaneArc (e::L) = eucl ⁻¹' d.cycleImage C := by
  let n := C.length-1
  have hn : n+1 = C.length := by have := C.length_ge_two; dsimp [n]; omega
  let w (i : Fin (n+1)) := d.planeVertex (C.vertex (Fin.cast hn i))
  let a (i : Fin n) := C.edge (Fin.cast hn i.castSucc)
  let e := C.edge (Fin.cast hn (Fin.last n))
  have link (i : Fin n) : d.asPlaneGraph.IsLink (a i) (w i.castSucc) (w i.succ) := by
    have hh : cycleNext C.length (by have := C.length_ge_two; omega) (Fin.cast hn i.castSucc) =
        Fin.cast hn i.succ := by
      apply Fin.ext
      change (i.val+1) % C.length = i.val+1
      apply Nat.mod_eq_of_lt
      omega
    have h := C.incidence (Fin.cast hn i.castSucc)
    rw [hh] at h
    exact native_link_as_plane d h (localC ⟨_,rfl⟩)
  have inj : Function.Injective w :=
    d.planeVertex_injective.comp (C.vertex_injective.comp (Fin.cast_injective _))
  obtain ⟨P,PV⟩ := numbered_graph_path d.asPlaneGraph w a inj (fun i => ⟨_,rfl⟩) link
  have lastNext : cycleNext C.length (by have := C.length_ge_two; omega)
      (Fin.cast hn (Fin.last n)) = Fin.cast hn (0:Fin (n+1)) := by
    apply Fin.ext
    change (n+1) % C.length = 0
    rw [hn,Nat.mod_self]
  have close : d.asPlaneGraph.IsLink e (w 0) (w (Fin.last n)) := by
    have h := C.incidence (Fin.cast hn (Fin.last n))
    rw [lastNext] at h
    exact (native_link_as_plane d h (localC ⟨_,rfl⟩)).symm
  have fresh : e ∉ List.ofFn a := by
    intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have hh := C.edge_injective hi
    have eq := congrArg Fin.val hh
    change i.val = n at eq
    omega
  have label (q : G.Edge) : q ∈ e :: List.ofFn a ↔ q ∈ C.edgeSet := by
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨_,rfl⟩
      · obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
        exact ⟨Fin.cast hn i.castSucc,hi⟩
    · rintro ⟨i,rfl⟩
      let j : Fin (n+1) := Fin.cast hn.symm i
      have eq : Fin.cast hn j = i := by apply Fin.ext; rfl
      rw [← eq]
      refine Fin.lastCases ?_ ?_ j
      · exact List.mem_cons_self
      · intro k
        exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
  refine ⟨e,w 0,w (Fin.last n),List.ofFn a,⟨close,P,fresh⟩,label,?_⟩
  have hdraw := d.isDrawing_asPlaneGraph simple
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,hp'⟩ := Graph.mem_edgesCover_iff.mp hp
    have hqc := (label q).1 hq
    have hh := d.asPlaneArc_image q (localC hqc) ▸ hp'
    exact Or.inr (mem_iUnion₂.mpr ⟨q,hqc,hh⟩)
  · rintro (⟨z,hz,eq⟩|hz)
    · obtain ⟨i,rfl⟩ := hz
      have e0 := native_link_as_plane d (C.incidence i) (localC ⟨i,rfl⟩)
      have hp : p = d.planeVertex (C.vertex i) :=
        Q23.External.planeHomeomorph.injective (eq.symm.trans (Q23.External.planeHomeomorph.apply_symm_apply _).symm)
      rw [hp]
      exact Graph.mem_edgesCover ((label (C.edge i)).2 ⟨i,rfl⟩) (hdraw.edge_isArcBetween e0).left_mem
    · obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp hz
      exact Graph.mem_edgesCover ((label q).2 hq) ((d.asPlaneArc_image q (localC hq)).symm ▸ hq')

/-- The exact continuous Q23 drawing can be made polygonal on the
*unchanged* native labelled graph while retaining every protected point's
side for each of its original Q23 cycles. -/
theorem LocalDrawing.exists_native_polygonal_marked_redraw {G : FiniteMultigraph}
    (d : LocalDrawing G) (simple : SimpleFiniteGraph G) (marks : Set Plane) (finite : marks.Finite)
    (off : Disjoint (d.graphImage univ d.localEdges) marks) :
    ∃ a : G.Edge → ℝ → E, Graph.IsDrawing d.asPlaneGraph a ∧
      (∀ e ∈ d.localEdges, Schoenflies.IsPolygonal (Graph.edgeArc a e)) ∧
      ∀ (C : GraphCycle G), C.edgeSet ⊆ d.localEdges → ∀ D : JordanDisk,
        D.boundary = d.cycleImage C →
        ∃ (e : G.Edge) (x y : E) (L : List G.Edge) (B : JordanDisk),
          d.asPlaneGraph.IsCycleThrough e x y L ∧
          (∀ q, q ∈ e::L ↔ q ∈ C.edgeSet) ∧
          B.boundary = eucl '' Graph.edgesCover a (e::L) ∧
          ∀ m ∈ marks, m ∈ D.openDisk ↔ m ∈ B.openDisk := by
  let M := eucl ⁻¹' marks
  have hM : M.Finite := finite.preimage Q23.External.planeHomeomorph.injective.injOn
  have hOff : Disjoint (Graph.pointSet d.asPlaneGraph d.asPlaneArc) M := by
    rw [d.asPlaneGraph_pointSet]
    exact disjoint_left.mpr (fun x ha hb => disjoint_left.mp off ha hb)
  obtain ⟨a,da,hPoly,hside⟩ := exists_original_graph_polygonal_marked_redraw
    (d.isDrawing_asPlaneGraph simple) M hM hOff
  refine ⟨a,da,hPoly,?_⟩
  intro C hC D hD
  obtain ⟨e,x,y,L,P,lab,cover⟩ := d.graphCycle_asPlaneGraph simple C hC
  have h : D.boundary = eucl '' Graph.edgesCover d.asPlaneArc (e::L) := by
    rw [cover,Q23.External.planeHomeomorph.surjective.image_preimage,hD]
  obtain ⟨B,bound,side⟩ := hside P D h
  refine ⟨e,x,y,L,B,P,lab,bound,?_⟩
  intro m hm
  have hpre : Q23.External.planeHomeomorph.symm m ∈ M := by
    change eucl (Q23.External.planeHomeomorph.symm m) ∈ marks
    rwa [Q23.External.planeHomeomorph.apply_symm_apply]
  simpa only [Q23.External.planeHomeomorph.apply_symm_apply] using side _ hpre

end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.exists_native_polygonal_marked_redraw
