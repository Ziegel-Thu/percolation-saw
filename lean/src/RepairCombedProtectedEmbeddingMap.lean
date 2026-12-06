import RepairCombedProtectedEmbeddingDrawing
import RepairCombedProtectedEmbeddingSpec

open Set
namespace Q23.Repair
noncomputable section

variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v}
variable {e : Edge} {C : CombedBandChoice ω A n v P e}
variable (K : CombedProtectedGraph C)

private theorem band_trace (f : C.B.graph.Edge) :
    C.B.annulus.drawing.edgeImage f = endpointEdgeTrace (C.B.edge f) := by
  rw [PhysicalBand.edge,endpoint_edge_trace_adjacent,C.B.edgeImage_eq]
  rfl

private theorem band_trace_in (f : C.B.graph.Edge) :
    endpointEdgeTrace (C.B.edge f) ⊆ C.B.annulus.closedRegion := by
  rw [← band_trace]
  apply C.B.annulus.edges_in_annulus
  rw [C.B.all_edges_drawn]
  trivial

private theorem band_src_box (f : C.B.graph.Edge) : C.B.vertex (C.B.graph.src f) ∈ protectedBox A n e :=
  combed_band_bond_inside_support C f _ (Sym2.mem_iff.mpr (Or.inl rfl))

private theorem band_dst_box (f : C.B.graph.Edge) : C.B.vertex (C.B.graph.dst f) ∈ protectedBox A n e :=
  combed_band_bond_inside_support C f _ (Sym2.mem_iff.mpr (Or.inr rfl))

private theorem vertex_map_exists (x : C.B.graph.Vertex) (h : C.B.vertex x ∈ protectedBox A n e) :
    ∃ y ∈ K.encoding.physical, K.encoding.point y = C.B.vertex x :=
  K.physical_complete _ (Or.inl h)

private def vertexMap (x : C.B.graph.Vertex) (h : C.B.vertex x ∈ protectedBox A n e) :
    K.G.Vertex := Classical.choose (vertex_map_exists K x h)

private theorem vertexMap_physical (x : C.B.graph.Vertex) (h : C.B.vertex x ∈ protectedBox A n e) :
    vertexMap K x h ∈ K.encoding.physical :=
  (Classical.choose_spec (vertex_map_exists K x h)).1

private theorem vertexMap_point (x : C.B.graph.Vertex) (h : C.B.vertex x ∈ protectedBox A n e) :
    K.encoding.point (vertexMap K x h) = C.B.vertex x :=
  (Classical.choose_spec (vertex_map_exists K x h)).2

private theorem vertexMap_eq_iff {x y : C.B.graph.Vertex}
    {hx : C.B.vertex x ∈ protectedBox A n e} {hy : C.B.vertex y ∈ protectedBox A n e} :
    vertexMap K x hx = vertexMap K y hy ↔ x = y := by
  constructor
  · intro h
    exact C.B.vertex_injective ((vertexMap_point K x hx).symm.trans
      (congrArg K.encoding.point h |>.trans (vertexMap_point K y hy)))
  · rintro rfl
    rfl

private theorem vertexMap_draws (x : C.B.graph.Vertex) (h : C.B.vertex x ∈ protectedBox A n e) :
    K.localAnnulus.drawing.vertexPoint (vertexMap K x h) = C.B.annulus.drawing.vertexPoint x := by
  change K.realizes _ = _
  rw [K.physical_realizes _ (vertexMap_physical K x h),vertexMap_point,C.B.vertexPoint_eq]

private theorem edge_map_exists (f : C.B.graph.Edge) :
    ∃ g ∈ K.ordinary, K.encoding.label g = some (C.B.edge f) :=
  K.all_open_inner _ (combed_band_bond_inside_support C f) (C.openBand f)

private def edgeMap (f : C.B.graph.Edge) : K.G.Edge := Classical.choose (edge_map_exists K f)

private theorem edgeMap_ordinary (f : C.B.graph.Edge) : edgeMap K f ∈ K.ordinary :=
  (Classical.choose_spec (edge_map_exists K f)).1

private theorem edgeMap_label (f : C.B.graph.Edge) :
    K.encoding.label (edgeMap K f) = some (C.B.edge f) :=
  (Classical.choose_spec (edge_map_exists K f)).2

private theorem edgeMap_local (f : C.B.graph.Edge) :
    edgeMap K f ∈ K.localAnnulus.drawing.localEdges :=
  K.localAnnulus_local_of_label _ _ (edgeMap_ordinary K f)
    (edgeMap_label K f) (band_trace_in f)

private theorem edgeMap_draws (f : C.B.graph.Edge) :
    K.localAnnulus.drawing.edgeImage (edgeMap K f) = C.B.annulus.drawing.edgeImage f :=
  (K.localAnnulus_edge_trace _ _ (edgeMap_local K f) (edgeMap_label K f)).trans (band_trace f).symm

private theorem edgeMap_inj : Function.Injective (edgeMap K) := by
  intro f g h
  apply C.B.edge_injective
  exact Option.some.inj ((edgeMap_label K f).symm.trans
    (congrArg K.encoding.label h |>.trans (edgeMap_label K g)))

private theorem edgeMap_incidence (f : C.B.graph.Edge) (x y : C.B.graph.Vertex)
    (h : C.B.graph.Incident f x y) (hx : C.B.vertex x ∈ protectedBox A n e)
    (hy : C.B.vertex y ∈ protectedBox A n e) :
    K.G.Incident (edgeMap K f) (vertexMap K x hx) (vertexMap K y hy) := by
  have hh := K.encoding.label_endpoints _ _ (edgeMap_label K f)
  change s(C.B.vertex (C.B.graph.src f),C.B.vertex (C.B.graph.dst f)) =
    s(K.encoding.point (K.G.src (edgeMap K f)),K.encoding.point (K.G.dst (edgeMap K f))) at hh
  have hf := (K.ordinary_exact _).mp (edgeMap_ordinary K f)
  have hc (g : K.G.Vertex) (hg : g ∈ K.encoding.physical) (z : C.B.graph.Vertex)
      (hz : C.B.vertex z ∈ protectedBox A n e) (hpt : C.B.vertex z = K.encoding.point g) :
      g = vertexMap K z hz :=
    K.encoding.point_inj hg (vertexMap_physical K z hz)
      (hpt.symm.trans (vertexMap_point K z hz).symm)
  rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases h with ⟨h3,h4⟩|⟨h3,h4⟩ <;> subst x <;> subst y
  · exact Or.inl ⟨hc _ hf.1 _ _ h1,hc _ hf.2 _ _ h2⟩
  · exact Or.inr ⟨hc _ hf.1 _ _ h1,hc _ hf.2 _ _ h2⟩
  · exact Or.inr ⟨hc _ hf.1 _ _ h2,hc _ hf.2 _ _ h1⟩
  · exact Or.inl ⟨hc _ hf.1 _ _ h2,hc _ hf.2 _ _ h1⟩

private theorem in_box_of_incidence (f : C.B.graph.Edge) (x : C.B.graph.Vertex)
    (h : C.B.graph.IncidentAt f x) : C.B.vertex x ∈ protectedBox A n e :=
  h.elim (fun h => h ▸ band_src_box f) (fun h => h ▸ band_dst_box f)

private theorem cycle_vertex_box (p : GraphCycle C.B.graph) (i : Fin p.length) :
    C.B.vertex (p.vertex i) ∈ protectedBox A n e :=
  in_box_of_incidence (p.edge i) (p.vertex i)
    ((p.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))

private theorem path_vertex_box (p : GraphPath C.B.graph) (hp : 0 < p.length)
    (i : Fin (p.length+1)) : C.B.vertex (p.vertex i) ∈ protectedBox A n e := by
  by_cases h : i.val < p.length
  · let j : Fin p.length := ⟨i.val,h⟩
    have hj : j.castSucc = i := Fin.ext rfl
    exact in_box_of_incidence (p.edge j) (p.vertex i)
      ((p.incidence j).elim (fun h => Or.inl (hj ▸ h.1)) (fun h => Or.inr (hj ▸ h.2)))
  · let j : Fin p.length := ⟨p.length-1,by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; have := i.isLt; omega)
    exact in_box_of_incidence (p.edge j) (p.vertex i)
      ((p.incidence j).elim (fun h => Or.inr (hj ▸ h.2)) (fun h => Or.inl (hj ▸ h.1)))

private def mappedCycle (p : GraphCycle C.B.graph) : GraphCycle K.G where
  length := p.length
  length_ge_two := p.length_ge_two
  vertex i := vertexMap K (p.vertex i) (cycle_vertex_box p i)
  edge := edgeMap K ∘ p.edge
  vertex_injective _ _ h := p.vertex_injective ((vertexMap_eq_iff K).mp h)
  edge_injective := (edgeMap_inj K).comp p.edge_injective
  incidence i := edgeMap_incidence K _ _ _ (p.incidence i) _ _

private def mappedPath (p : GraphPath C.B.graph) (hp : 0 < p.length) : GraphPath K.G where
  length := p.length
  vertex i := vertexMap K (p.vertex i) (path_vertex_box p hp i)
  edge := edgeMap K ∘ p.edge
  vertex_injective _ _ h := p.vertex_injective ((vertexMap_eq_iff K).mp h)
  incidence i := edgeMap_incidence K _ _ _ (p.incidence i) _ _

private theorem mapped_image {m k : ℕ} (V : Fin m → C.B.graph.Vertex)
    (hV : ∀ i, C.B.vertex (V i) ∈ protectedBox A n e)
    (E : Fin k → C.B.graph.Edge) :
    K.localAnnulus.drawing.graphImage
      (range fun i => vertexMap K (V i) (hV i)) (range (edgeMap K ∘ E)) =
    C.B.annulus.drawing.graphImage (range V) (range E) := by
  ext z
  constructor
  · rintro (⟨_,⟨i,rfl⟩,hi⟩|he)
    · exact Or.inl ⟨V i,⟨i,rfl⟩,(vertexMap_draws K _ _).symm.trans hi⟩
    · obtain ⟨_,hf⟩ := mem_iUnion.mp he
      obtain ⟨⟨i,rfl⟩,hi⟩ := mem_iUnion.mp hf
      exact Or.inr (mem_iUnion.mpr ⟨E i,mem_iUnion.mpr ⟨⟨i,rfl⟩,
        edgeMap_draws K (E i) ▸ hi⟩⟩)
  · rintro (⟨_,⟨i,rfl⟩,hi⟩|he)
    · exact Or.inl ⟨_,⟨i,rfl⟩,(vertexMap_draws K _ _).trans hi⟩
    · obtain ⟨_,hf⟩ := mem_iUnion.mp he
      obtain ⟨⟨i,rfl⟩,hi⟩ := mem_iUnion.mp hf
      exact Or.inr (mem_iUnion.mpr ⟨edgeMap K (E i),mem_iUnion.mpr ⟨⟨i,rfl⟩,
        (edgeMap_draws K (E i)).symm ▸ hi⟩⟩)

private theorem mapped_cycle_image (p : GraphCycle C.B.graph) :
    K.localAnnulus.drawing.cycleImage (mappedCycle K p) = C.B.annulus.drawing.cycleImage p :=
  mapped_image K p.vertex (cycle_vertex_box p) p.edge

private theorem mapped_path_image (p : GraphPath C.B.graph) (hp : 0 < p.length) :
    K.localAnnulus.drawing.pathImage (mappedPath K p hp) = C.B.annulus.drawing.pathImage p :=
  mapped_image K p.vertex (path_vertex_box p hp) p.edge

private theorem mapped_disjoint {m k : ℕ} {V : Fin m → C.B.graph.Vertex} {W : Fin k → C.B.graph.Vertex}
    (hV : ∀ i, C.B.vertex (V i) ∈ protectedBox A n e)
    (hW : ∀ i, C.B.vertex (W i) ∈ protectedBox A n e)
    (h : Disjoint (range V) (range W)) :
    Disjoint (range fun i => vertexMap K (V i) (hV i))
      (range fun i => vertexMap K (W i) (hW i)) := by
  apply disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  exact disjoint_left.mp h ⟨i,rfl⟩ ⟨j,(vertexMap_eq_iff K).mp hj⟩

private def bandCircle (i : Fin (bandCircleCount n)) :
    EmbeddedJordanCycle K.localAnnulus.drawing where
  cycle := mappedCycle K (C.B.railData.circle i).cycle
  disk := (C.B.railData.circle i).disk
  edges_local := by
    rintro _ ⟨k,rfl⟩
    exact edgeMap_local K _
  image_eq_boundary := (mapped_cycle_image K _).trans (C.B.railData.circle i).image_eq_boundary

private def bandRail (j : Fin (bandRailCount n)) : GraphPath K.G :=
  mappedPath K (C.B.railData.rail j) (C.B.railData.rail_nontrivial j)

private theorem bandCircle_image (i : Fin (bandCircleCount n)) :
    K.localAnnulus.drawing.cycleImage (bandCircle K i).cycle =
      C.B.annulus.drawing.cycleImage (C.B.railData.circle i).cycle := mapped_cycle_image K _

private theorem bandRail_image (j : Fin (bandRailCount n)) :
    K.localAnnulus.drawing.pathImage (bandRail K j) =
      C.B.annulus.drawing.pathImage (C.B.railData.rail j) := mapped_path_image K _ _

/-- Use the original cycle and path indices and actual physical bonds of the
supplied band. Isolated other vertices in its original ambient graph play no role. -/
def CombedProtectedGraph.localRails :
    RailedAnnulus K.localAnnulus (bandCircleCount n) (bandRailCount n) where
  circles_at_least_two := C.B.railData.circles_at_least_two
  circle := bandCircle K
  outer_boundary := C.B.railData.outer_boundary
  inner_boundary := C.B.railData.inner_boundary
  nested := C.B.railData.nested
  circle_vertices_disjoint i j h := mapped_disjoint K
    (cycle_vertex_box (C.B.railData.circle i).cycle)
    (cycle_vertex_box (C.B.railData.circle j).cycle) (C.B.railData.circle_vertices_disjoint i j h)
  circles_in_annulus i := bandCircle_image K i ▸ C.B.railData.circles_in_annulus i
  rail := bandRail K
  rail_nontrivial := C.B.railData.rail_nontrivial
  rail_edges_local := by
    rintro j _ ⟨k,rfl⟩
    exact edgeMap_local K _
  rail_in_annulus j := bandRail_image K j ▸ C.B.railData.rail_in_annulus j
  rails_disjoint i j h := mapped_disjoint K
    (path_vertex_box _ (C.B.railData.rail_nontrivial i))
    (path_vertex_box _ (C.B.railData.rail_nontrivial j)) (C.B.railData.rails_disjoint i j h)
  start_on_outer j :=
    (vertexMap_draws K _ (path_vertex_box _ (C.B.railData.rail_nontrivial j) 0)).symm ▸
      C.B.railData.start_on_outer j
  finish_on_inner j :=
    (vertexMap_draws K _ (path_vertex_box _ (C.B.railData.rail_nontrivial j) (Fin.last _))).symm ▸
      C.B.railData.finish_on_inner j
  circle_rail_connected i j := by
    rw [bandCircle_image,bandRail_image]
    exact C.B.railData.circle_rail_connected i j
  circles_met_in_order j := by
    obtain ⟨idx,hidx,hord⟩ := C.B.railData.circles_met_in_order j
    refine ⟨idx,?_ ,hord⟩
    intro i
    obtain ⟨k,hk⟩ := hidx i
    refine ⟨k,?_⟩
    change vertexMap K _ (cycle_vertex_box _ k) =
      vertexMap K _ (path_vertex_box _ (C.B.railData.rail_nontrivial j) (idx i))
    exact (vertexMap_eq_iff K).mpr hk
  outer_contact_endpoint i j hi := by
    rw [bandCircle_image,bandRail_image]
    rw [show K.localAnnulus.drawing.vertexPoint (bandRail K j).start =
      C.B.annulus.drawing.vertexPoint (C.B.railData.rail j).start from
        vertexMap_draws K _ (path_vertex_box _ (C.B.railData.rail_nontrivial j) 0)]
    exact C.B.railData.outer_contact_endpoint i j hi
  inner_contact_endpoint i j hi := by
    rw [bandCircle_image,bandRail_image]
    rw [show K.localAnnulus.drawing.vertexPoint (bandRail K j).finish =
      C.B.annulus.drawing.vertexPoint (C.B.railData.rail j).finish from
        vertexMap_draws K _ (path_vertex_box _ (C.B.railData.rail_nontrivial j) (Fin.last _))]
    exact C.B.railData.inner_contact_endpoint i j hi

def CombedProtectedGraph.geometry : CombedProtectedGeometry C K.G where
  ann := K.localAnnulus
  rails := K.localRails
  trim_eq := fun _ _ => rfl
  rail_eq := bandRail_image K

end
end Q23.Repair

#print axioms Q23.Repair.CombedProtectedGraph.localRails
#print axioms Q23.Repair.CombedProtectedGraph.geometry
