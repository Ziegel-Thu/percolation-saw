import RepairCombingCutPlanarTwoNests
import Schoenflies.Graph.Redrawing

open Set
open scoped Graph
namespace Q23.Repair
noncomputable section

private abbrev F := Q23.External.planeHomeomorph

def LocalDrawing.planeVertex {G : FiniteMultigraph} (d : LocalDrawing G) (v : G.Vertex) :
    Schoenflies.Plane := F.symm (d.vertexPoint v)

theorem LocalDrawing.planeVertex_injective {G : FiniteMultigraph} (d : LocalDrawing G) :
    Function.Injective d.planeVertex := F.symm.injective.comp d.vertex_injective

/-- The exact original graph in the Schoenflies plane coordinate type.
Every original edge retains its label and only the known coordinate
homeomorphism changes point types. -/
def LocalDrawing.asPlaneGraph {G : FiniteMultigraph} (d : LocalDrawing G) :
    Graph Schoenflies.Plane G.Edge where
  vertexSet := Set.range d.planeVertex
  edgeSet := d.localEdges
  IsLink e x y := e ∈ d.localEdges ∧
    ((x = d.planeVertex (G.src e) ∧ y = d.planeVertex (G.dst e)) ∨
     (x = d.planeVertex (G.dst e) ∧ y = d.planeVertex (G.src e)))
  isLink_symm := by
    intro e _
    constructor
    intro x y h
    exact ⟨h.1,h.2.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y u v ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · intro h
      exact ⟨_,_,h,Or.inl ⟨rfl,rfl⟩⟩
    · rintro ⟨_,_,he,_⟩
      exact he
  left_mem_of_isLink := by
    rintro e x y ⟨_,⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> exact mem_range_self _

instance {G : FiniteMultigraph} (d : LocalDrawing G) : d.asPlaneGraph.Finite where
  finite_vertexSet := by
    letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
    exact finite_range _
  finite_edgeSet := by
    letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
    exact Set.toFinite _

def LocalDrawing.asPlaneArc {G : FiniteMultigraph} (d : LocalDrawing G)
    (e : G.Edge) (t : ℝ) : Schoenflies.Plane := by
  classical
  exact if he : e ∈ d.localEdges then
    F.symm (d.edgeArc e he (Set.projIcc 0 1 (by norm_num) t))
  else 0

theorem LocalDrawing.asPlaneArc_eq {G : FiniteMultigraph} (d : LocalDrawing G)
    (e : G.Edge) (he : e ∈ d.localEdges) (t : UnitInterval) :
    d.asPlaneArc e t.val = F.symm (d.edgeArc e he t) := by
  unfold LocalDrawing.asPlaneArc
  rw [dif_pos he,Set.projIcc_of_mem _ t.property]

/-- Transport the actual original no-loop drawing to the plane-graph
interface, with the same embedded arcs. No consistent rotation system,
polygonal assumption, or planar minor is postulated. -/
theorem LocalDrawing.isDrawing_asPlaneGraph {G : FiniteMultigraph} (d : LocalDrawing G)
    (hG : SimpleFiniteGraph G) : Graph.IsDrawing d.asPlaneGraph d.asPlaneArc := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro e he
    change e ∈ d.localEdges at he
    refine ⟨?_,?_,?_⟩
    · unfold LocalDrawing.asPlaneArc
      simp only [dif_pos he]
      exact (F.symm.continuous.comp ((d.arc_continuous e he).comp continuous_projIcc)).continuousOn
    · intro u hu v hv heq
      have h1 := d.asPlaneArc_eq e he ⟨u,hu⟩
      have h2 := d.asPlaneArc_eq e he ⟨v,hv⟩
      have hh := d.arc_simple e he ⟨u,hu⟩ ⟨v,hv⟩
        (F.symm.injective (h1.symm.trans (heq.trans h2)))
      exact hh.elim (congrArg Subtype.val) (fun h => (hG.1 e h.2).elim)
    · have z := (d.asPlaneArc_eq e he intervalZero).trans (congrArg F.symm (d.arc_start e he))
      have o := (d.asPlaneArc_eq e he intervalOne).trans (congrArg F.symm (d.arc_end e he))
      exact ⟨he, Or.inl ⟨z,o⟩⟩
  · intro e x y v he hv harc
    obtain ⟨w,rfl⟩ := hv
    obtain ⟨t,ht,htv⟩ := harc
    have hel := he.1
    have hh := F.symm.injective ((d.asPlaneArc_eq e hel ⟨t,ht⟩).symm.trans htv)
    have hend : (⟨t,ht⟩ : UnitInterval) = intervalZero ∨ (⟨t,ht⟩ : UnitInterval) = intervalOne := by
      by_contra! hn
      exact d.arc_avoids_vertices e hel _ hn.1 hn.2 w hh
    have hvEnd : d.planeVertex w = d.planeVertex (G.src e) ∨
        d.planeVertex w = d.planeVertex (G.dst e) := by
      rcases hend with h|h
      · rw [h,d.arc_start] at hh
        exact Or.inl (congrArg F.symm hh.symm)
      · rw [h,d.arc_end] at hh
        exact Or.inr (congrArg F.symm hh.symm)
    rcases he.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hvEnd
    · exact hvEnd.symm
  · intro e f he hf hne p hp hq
    obtain ⟨t,ht,hp⟩ := hp
    obtain ⟨u,hu,hq⟩ := hq
    have h1 := d.asPlaneArc_eq e he ⟨t,ht⟩
    have h2 := d.asPlaneArc_eq f hf ⟨u,hu⟩
    have hp' := h1.symm.trans hp
    have hq' := h2.symm.trans hq
    have ⟨ht',hu'⟩ := d.arcs_intersect_at_ends e f he hf hne ⟨t,ht⟩ ⟨u,hu⟩
      (F.symm.injective (hp'.trans hq'.symm))
    have endPoint {e : G.Edge} {he : e ∈ d.localEdges} {t : UnitInterval}
        (hh : t = intervalZero ∨ t = intervalOne) (hp : F.symm (d.edgeArc e he t) = p) :
        p = d.planeVertex (G.src e) ∨ p = d.planeVertex (G.dst e) := by
      rcases hh with rfl|rfl
      · exact Or.inl (hp.symm.trans (congrArg F.symm (d.arc_start e he)))
      · exact Or.inr (hp.symm.trans (congrArg F.symm (d.arc_end e he)))
    have heP := endPoint ht' hp'
    have hfP := endPoint hu' hq'
    have hV : p ∈ V(d.asPlaneGraph) := heP.elim
      (fun h => h.symm ▸ mem_range_self _) (fun h => h.symm ▸ mem_range_self _)
    have help {e : G.Edge} (he : e ∈ d.localEdges)
        (heP : p = d.planeVertex (G.src e) ∨ p = d.planeVertex (G.dst e)) : d.asPlaneGraph.Inc e p := by
      rcases heP with h | h
      · exact ⟨_,he,Or.inl ⟨h,rfl⟩⟩
      · exact ⟨_,he,Or.inr ⟨h,rfl⟩⟩
    exact ⟨hV,help he heP,help hf hfP⟩

/-- Exact original physical edge support transported by the fixed
coordinate homeomorphism. -/
theorem LocalDrawing.asPlaneArc_image {G : FiniteMultigraph} (d : LocalDrawing G)
    (e : G.Edge) (he : e ∈ d.localEdges) :
    Graph.edgeArc d.asPlaneArc e = F ⁻¹' (d.edgeImage e) := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    change F (d.asPlaneArc e t) ∈ d.edgeImage e
    rw [d.asPlaneArc_eq e he ⟨t,ht⟩,F.apply_symm_apply]
    exact mem_iUnion.mpr ⟨he,mem_range_self _⟩
  · intro hx
    obtain ⟨hl,t,ht⟩ := mem_iUnion.mp hx
    refine ⟨t.val,t.property,?_⟩
    rw [d.asPlaneArc_eq e he,ht,F.symm_apply_apply]

/-- In particular, the exact original marked position and the complete
physical point set can be tracked, without relying on an unmarked
combinatorial embedding for the geometry. -/
theorem LocalDrawing.asPlaneGraph_pointSet {G : FiniteMultigraph} (d : LocalDrawing G) :
    Graph.pointSet d.asPlaneGraph d.asPlaneArc =
      F ⁻¹' (d.graphImage Set.univ d.localEdges) := by
  unfold Graph.pointSet LocalDrawing.graphImage
  ext x
  constructor
  · rintro (⟨v,rfl⟩|hx)
    · exact Or.inl ⟨v,mem_univ _,F.apply_symm_apply _⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx
      obtain ⟨hl,hx⟩ := mem_iUnion.mp he
      change e ∈ d.localEdges at hl
      have hp : x ∈ F ⁻¹' (d.edgeImage e) := d.asPlaneArc_image e hl ▸ hx
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hl,hp⟩⟩)
  · rintro (⟨v,hv,hx⟩|hx)
    · exact Or.inl ⟨v,by rw [LocalDrawing.planeVertex,hx,F.symm_apply_apply]⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx
      obtain ⟨hl,hx⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hl,(d.asPlaneArc_image e hl).symm ▸ hx⟩⟩)

/-- A polynomial redrawing exists for this exact abstract graph. This
does not claim that all marked-face placements have been preserved. -/
theorem LocalDrawing.exists_polygonal_planeGraph {G : FiniteMultigraph}
    (d : LocalDrawing G) (hG : SimpleFiniteGraph G) :
    ∃ draw : G.Edge → ℝ → Schoenflies.Plane, Graph.IsDrawing d.asPlaneGraph draw ∧
      ∀ e ∈ d.localEdges, Schoenflies.IsPolygonal (Graph.edgeArc draw e) :=
  Graph.polygonal_redrawing _ _ (d.isDrawing_asPlaneGraph hG)

end
end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.isDrawing_asPlaneGraph

#print axioms Q23.Repair.LocalDrawing.asPlaneGraph_pointSet
#print axioms Q23.Repair.LocalDrawing.exists_polygonal_planeGraph
