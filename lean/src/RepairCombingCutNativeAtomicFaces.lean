import RepairCombingCutWholeAtomicDrawing
import RepairCombingCutActualHybridLabels
import RepairCombingCutActualFaceSpokes

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

private theorem twoConn_every_vertex_incident {B : Type*} {G : Graph E B}
    (hG : G.IsTwoConnected) {x : E} (hx : x ∈ V(G)) :
    ∃ e : E(G), G.Inc e.val x := by
  obtain ⟨y,hy,yx,_⟩ := hG.hasThreeVertices.exists_ne_ne x x
  obtain ⟨P,hP⟩ := hG.connected.exists_isPath hx hy
  cases hP with
  | nil => exact (yx rfl).elim
  | cons e p q => exact ⟨⟨_,e.edge_mem⟩,e.inc_left⟩

theorem WholeAtomicRoutes.cover_eq_original_graph {B : Type*} [Finite B]
    {G : Graph E B} {a : B → ℝ → E} (R : WholeAtomicRoutes G a)
    (drawn : Graph.IsDrawing G a) (two : G.IsTwoConnected) :
    cover R.full = Graph.pointSet G a := by
  rw [R.full_cover]
  ext x
  constructor
  · intro h
    obtain ⟨e,he⟩ := mem_iUnion.mp h
    exact Graph.edgeArc_subset_pointSet e.property he
  · intro h
    rcases h with hx|hx
    · obtain ⟨e,y,l⟩ := twoConn_every_vertex_incident two hx
      exact mem_iUnion.mpr ⟨e,(drawn.edge_isArcBetween l).left_mem⟩
    · obtain ⟨e,he,hax⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨e,he⟩,hax⟩

private noncomputable def nativeDartEquiv {G : FiniteMultigraph} (d : LocalDrawing G)
    (full : d.localEdges = univ) {a : G.Edge → ℝ → E}
    (drawn : Graph.IsDrawing d.asPlaneGraph a) (v : G.Vertex) :
    PrimalIncidentDart G v ≃ {e : E(d.asPlaneGraph) // d.asPlaneGraph.Inc e.val (d.planeVertex v)} := by
  classical
  let forAll (e : G.Edge) : E(d.asPlaneGraph) :=
    ⟨e, show e ∈ d.localEdges from full.symm ▸ mem_univ e⟩
  have base (e : G.Edge) : d.asPlaneGraph.IsLink e (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
    ⟨(forAll e).property,Or.inl ⟨rfl,rfl⟩⟩
  have noLoop (e : G.Edge) : G.src e ≠ G.dst e :=
    fun h => drawn.ne_of_isLink (base e) (congrArg d.planeVertex h)
  let toF (k : PrimalIncidentDart G v) :
      {e : E(d.asPlaneGraph) // d.asPlaneGraph.Inc e.val (d.planeVertex v)} := by
    refine ⟨forAll k.val.1,?_⟩
    have hk := k.property
    cases h : k.val.2
    · have he : G.dst k.val.1 = v := by rw [dartEndpoint,h] at hk; exact hk
      exact Eq.mp (congrArg (fun x : G.Vertex => d.asPlaneGraph.Inc k.val.1 (d.planeVertex x)) he) (base k.val.1).inc_right
    · have he : G.src k.val.1 = v := by rw [dartEndpoint,h] at hk; exact hk
      exact Eq.mp (congrArg (fun x : G.Vertex => d.asPlaneGraph.Inc k.val.1 (d.planeVertex x)) he) (base k.val.1).inc_left
  refine Equiv.ofBijective toF ⟨?_,?_⟩
  · intro k l h
    have edge : k.val.1 = l.val.1 := congrArg (fun z => z.val.val) h
    apply Subtype.ext
    apply Prod.ext edge
    have hk := k.property
    have hl := l.property
    cases bk : k.val.2 <;> cases bl : l.val.2 <;> try rfl
    · have h1 : G.dst k.val.1 = v := by rw [dartEndpoint,bk] at hk; exact hk
      have h2 : G.src l.val.1 = v := by rw [dartEndpoint,bl] at hl; exact hl
      exact (noLoop _ ((congrArg G.src edge).trans (h2.trans h1.symm))).elim
    · have h1 : G.src k.val.1 = v := by rw [dartEndpoint,bk] at hk; exact hk
      have h2 : G.dst l.val.1 = v := by rw [dartEndpoint,bl] at hl; exact hl
      exact (noLoop _ (h1.trans (h2.symm.trans (congrArg G.dst edge).symm))).elim
  · intro s
    obtain ⟨y,hl⟩ := s.property
    rcases hl.inc_left.eq_or_eq_of_isLink (base s.val.val) with hs|ht
    · have h : G.src s.val.val = v := d.planeVertex_injective hs.symm
      exact ⟨⟨(s.val.val,true),h⟩,Subtype.ext (Subtype.ext rfl)⟩
    · have h : G.dst s.val.val = v := d.planeVertex_injective ht.symm
      exact ⟨⟨(s.val.val,false),h⟩,Subtype.ext (Subtype.ext rfl)⟩

private theorem nativeDartEquiv_edge {G : FiniteMultigraph} (d : LocalDrawing G)
    (full : d.localEdges = univ) {a : G.Edge → ℝ → E}
    (drawn : Graph.IsDrawing d.asPlaneGraph a) (v : G.Vertex)
    (k : PrimalIncidentDart G v) :
    (nativeDartEquiv d full drawn v k).val.val = k.val.1 := rfl

/-- A simultaneous physical face indexing of the un-subdivided graph,
with exact dual adjacency through its old edges and a connected native
face-contact graph. No midpoint or bend is charged as an old vertex. -/
local instance nativeFiniteEdge (G : FiniteMultigraph) : Finite G.Edge :=
  inferInstanceAs (Finite (Fin G.edgeCount))

structure NativeAtomicFaces {G : FiniteMultigraph} (d : LocalDrawing G)
    (a : G.Edge → ℝ → E) where
  allEdges : d.localEdges = univ
  routes : WholeAtomicRoutes d.asPlaneGraph a
  cover_eq : cover routes.full = Graph.pointSet d.asPlaneGraph a
  finiteFaces : Finite (OverlayFace routes.full)
  z : OverlayFace routes.full → E
  actual : ∀ f, z f ∈ Graph.exterior d.asPlaneGraph a ∧
    f.val = Graph.face d.asPlaneGraph a (z f)
  left : G.Edge → OverlayFace routes.full
  right : G.Edge → OverlayFace routes.full
  exactDual : ∀ f g, (OverlayFace.dual routes.full).Adj f g ↔
    f ≠ g ∧ ∃ e : G.Edge, (f = left e ∧ g = right e) ∨ (f = right e ∧ g = left e)
  boundary : ∀ e, Graph.edgeArc a e ⊆
    frontier (Graph.face d.asPlaneGraph a (z (left e))) ∩
    frontier (Graph.face d.asPlaneGraph a (z (right e)))
  incident : ∀ e v, G.IncidentAt e v →
    v ∈ nativeFaceIncidence d a z (left e) ∧ v ∈ nativeFaceIncidence d a z (right e)
  atomL : {P : Piece // P ∈ routes.full} → OverlayFace routes.full
  atomR : {P : Piece // P ∈ routes.full} → OverlayFace routes.full
  atomic_windows : ∀ (P : {P : Piece // P ∈ routes.full}) (u : E) (W : EdgeSideWindow routes.full u),
    W.a = P.val.1 → W.b = P.val.2 →
      (OverlayFace.minus W = atomL P ∧ OverlayFace.plus W = atomR P) ∨
      (OverlayFace.minus W = atomR P ∧ OverlayFace.plus W = atomL P)
  atomic_pairs : ∀ (e : E(d.asPlaneGraph)) (P : {P : Piece // P ∈ routes.full}),
    P.val ∈ (routes.route e).W → s(atomL P,atomR P) = s(left e.val,right e.val)
  rotation : ∀ v, IsEmpty (PrimalIncidentDart G v) ∨ Nonempty (DualFaceRotation left right v)
  reachable : ∀ f g, (faceContactGraph (nativeFaceIncidence d a z)).Reachable f g

theorem exists_nativeAtomicFaces {G : FiniteMultigraph} (d : LocalDrawing G)
    (full : d.localEdges = univ)
    (a : G.Edge → ℝ → E) (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected) :
    Nonempty (NativeAtomicFaces d a) := by
  classical
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  obtain ⟨R⟩ := WholeAtomicRoutes.exists_of_polygonal drawn poly
  have cov := R.cover_eq_original_graph drawn two
  obtain ⟨LL,RR,dual,cl,AL,AR,pair,corners,windows⟩ := R.dual_indices_descend_to_old_edges drawn
  let forAll (e : G.Edge) : E(d.asPlaneGraph) :=
    ⟨e, show e ∈ d.localEdges from full.symm ▸ mem_univ e⟩
  let L (e : G.Edge) := LL (forAll e)
  let F (e : G.Edge) := RR (forAll e)
  let F' := OverlayFace R.full
  have actual (f : F') : ∃ z, z ∈ Graph.exterior d.asPlaneGraph a ∧
      f.val = Graph.face d.asPlaneGraph a z := by
    obtain ⟨z,hz,hf⟩ := f.property
    exact ⟨z,by simpa [Graph.exterior,← cov] using hz,
      by simpa [Graph.face,Graph.exterior,← cov] using hf⟩
  choose z off eq using actual
  have eqdual (f g : F') : (OverlayFace.dual R.full).Adj f g ↔
      f ≠ g ∧ ∃ e : G.Edge, (f = L e ∧ g = F e) ∨ (f = F e ∧ g = L e) := by
    rw [dual]
    constructor
    · rintro ⟨ne,e,h⟩
      exact ⟨ne,e.val,h⟩
    · rintro ⟨ne,e,h⟩
      exact ⟨ne,forAll e,h⟩
  have boundary (e : G.Edge) : Graph.edgeArc a e ⊆
      frontier (Graph.face d.asPlaneGraph a (z (L e))) ∩
      frontier (Graph.face d.asPlaneGraph a (z (F e))) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := cl (forAll e) hx
    have hpoint := Graph.edgeArc_subset_pointSet (forAll e).property hx
    have b (face : F') (hf : x ∈ closure face.val) :
        x ∈ frontier (Graph.face d.asPlaneGraph a (z face)) := by
      rw [(drawn.isOpen_face (z face)).frontier_eq]
      exact ⟨eq face ▸ hf,fun h => (Graph.face_subset_exterior _ _ _ h) hpoint⟩
    exact ⟨b _ h₁,b _ h₂⟩
  have hl (e : G.Edge) : d.asPlaneGraph.IsLink e
      (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
    ⟨(forAll e).property,Or.inl ⟨rfl,rfl⟩⟩
  have inc (e : G.Edge) (v : G.Vertex) (hv : G.IncidentAt e v) :
      v ∈ nativeFaceIncidence d a z (L e) ∧ v ∈ nativeFaceIncidence d a z (F e) := by
    apply boundary e
    rcases hv with h|h
    · exact h ▸ (drawn.edge_isArcBetween (hl e)).left_mem
    · exact h ▸ (drawn.edge_isArcBetween (hl e)).right_mem
  let H := faceContactGraph (nativeFaceIncidence d a z)
  let hm : OverlayFace.dual R.full →g H := {
    toFun := id
    map_rel' := by
      intro f g h
      obtain ⟨ne,e,m⟩ := (eqdual f g).mp h
      have p := inc e (G.src e) (Or.inl rfl)
      rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨ne,G.src e,p.1,p.2⟩
      · exact ⟨ne,G.src e,p.2,p.1⟩ }
  have rot (v : G.Vertex) : IsEmpty (PrimalIncidentDart G v) ∨ Nonempty (DualFaceRotation L F v) := by
    let AA := R.oldIncidenceEquiv drawn (mem_range_self v : d.planeVertex v ∈ V(d.asPlaneGraph))
    let DD := nativeDartEquiv d full drawn v
    let equiv := AA.trans DD.symm
    rcases corners (d.planeVertex v) with ha|ha
    · exact Or.inl ⟨fun k => ha.false (equiv.symm k)⟩
    obtain ⟨c⟩ := ha
    refine Or.inr ⟨⟨c.n,c.dart.trans equiv,c.corner,?_⟩⟩
    intro i
    let p := c.dart i
    let k := equiv p
    let old := R.oldOwner ⟨p.val,p.property.1⟩
    have own : old = forAll k.val.1 := by
      apply Subtype.ext
      calc
        old.val = (AA p).val.val := rfl
        _ = (DD k).val.val := congrArg (fun q => q.val.val) (DD.apply_symm_apply (AA p)).symm
        _ = k.val.1 := nativeDartEquiv_edge d full drawn v k
    have hp : p.val ∈ (R.route (forAll k.val.1)).W := own ▸ R.oldOwner_mem ⟨p.val,p.property.1⟩
    have e := (pair (forAll k.val.1) ⟨p.val,p.property.1⟩ hp).symm.trans (c.adjacent i)
    exact (Sym2.eq_iff.mp e).imp id (fun g => ⟨g.2,g.1⟩)
  refine ⟨⟨full,R,cov,overlayFace_finite _ (R.full_clean drawn),z,
    fun f => ⟨off f,eq f⟩,L,F,eqdual,boundary,inc,AL,AR,windows,pair,rot,?_⟩⟩
  intro f g
  letI : Nonempty (OverlayFace R.full) := overlayFace_nonempty R.full
  obtain ⟨w⟩ := overlay_dual_connected _ (R.full_clean drawn) f g
  exact ⟨w.map hm⟩

end Q23.Repair
#print axioms Q23.Repair.WholeAtomicRoutes.cover_eq_original_graph
#print axioms Q23.Repair.exists_nativeAtomicFaces
