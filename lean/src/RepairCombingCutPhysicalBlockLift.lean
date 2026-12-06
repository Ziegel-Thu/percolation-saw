import RepairCombingCutTightTwoConnected

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair

namespace LocalDrawing
variable {G : FiniteMultigraph} {d : LocalDrawing G}
    {simple : SimpleFiniteGraph G} {full : d.localEdges = univ} {U : Set G.Vertex}
    (M : ((d.fullArcSystem simple full).induced U).FiniteModel)

theorem physicalBlock_vertex (v : M.G.Vertex) :
    M.localDraw.vertexPoint v = d.vertexPoint (M.vertexLabel v).val := by
  rw [M.vertexExact]
  change Q23.External.planeHomeomorph (Q23.External.planeHomeomorph.symm _) = _
  exact Q23.External.planeHomeomorph.apply_symm_apply _

theorem physicalBlock_edge (e : M.G.Edge) :
    M.localDraw.edgeImage e = d.edgeImage (M.edgeLabel e).val := by
  rw [M.edgeExact]
  change Q23.External.planeHomeomorph '' Graph.edgeArc d.asPlaneArc (M.edgeLabel e).val = _
  rw [d.asPlaneArc_image _ (full.symm ▸ mem_univ _)]
  exact Q23.External.planeHomeomorph.surjective.image_preimage _

theorem physicalBlock_image_subset :
    M.localDraw.graphImage univ M.localDraw.localEdges ⊆ d.graphImage univ d.localEdges := by
  rintro x (⟨v,_,rfl⟩ | h)
  · exact Or.inl ⟨(M.vertexLabel v).val,mem_univ _,(physicalBlock_vertex M v).symm⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp h
    obtain ⟨_,hx⟩ := mem_iUnion.mp he
    exact Or.inr (mem_iUnion.mpr ⟨(M.edgeLabel e).val,mem_iUnion.mpr
      ⟨full.symm ▸ mem_univ _,physicalBlock_edge M e ▸ hx⟩⟩)

def physicalBlock_liftCycle (C : GraphCycle M.G) : GraphCycle G where
  length := C.length
  length_ge_two := C.length_ge_two
  vertex := fun i => (M.vertexLabel (C.vertex i)).val
  edge := fun i => (M.edgeLabel (C.edge i)).val
  vertex_injective := fun _ _ h => C.vertex_injective (M.vertexLabel.injective (Subtype.ext h))
  edge_injective := fun _ _ h => C.edge_injective (M.edgeLabel.injective (Subtype.ext h))
  incidence := by
    intro i
    have hs := congrArg Subtype.val (M.source (C.edge i))
    have ht := congrArg Subtype.val (M.target (C.edge i))
    rcases C.incidence i with h | h
    · exact Or.inl ⟨hs.symm.trans (congrArg (fun v => (M.vertexLabel v).val) h.1),
        ht.symm.trans (congrArg (fun v => (M.vertexLabel v).val) h.2)⟩
    · exact Or.inr ⟨hs.symm.trans (congrArg (fun v => (M.vertexLabel v).val) h.1),
        ht.symm.trans (congrArg (fun v => (M.vertexLabel v).val) h.2)⟩

theorem physicalBlock_cycleImage (C : GraphCycle M.G) :
    M.localDraw.cycleImage C = d.cycleImage (physicalBlock_liftCycle M C) := by
  ext x
  constructor
  · rintro (⟨_,⟨i,rfl⟩,rfl⟩ | h)
    · exact Or.inl ⟨(M.vertexLabel (C.vertex i)).val,⟨i,rfl⟩,(physicalBlock_vertex M _).symm⟩
    · obtain ⟨_,he⟩ := mem_iUnion.mp h
      obtain ⟨⟨i,rfl⟩,hx⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨(M.edgeLabel (C.edge i)).val,mem_iUnion.mpr
        ⟨⟨i,rfl⟩,physicalBlock_edge M _ ▸ hx⟩⟩)
  · rintro (⟨_,⟨i,rfl⟩,rfl⟩ | h)
    · exact Or.inl ⟨C.vertex i,⟨i,rfl⟩,physicalBlock_vertex M _⟩
    · obtain ⟨_,he⟩ := mem_iUnion.mp h
      obtain ⟨⟨i,rfl⟩,hx⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨C.edge i,mem_iUnion.mpr
        ⟨⟨i,rfl⟩,(physicalBlock_edge M _).symm ▸ hx⟩⟩)

def physicalBlock_liftEmbedded (C : EmbeddedJordanCycle M.localDraw) : EmbeddedJordanCycle d where
  cycle := physicalBlock_liftCycle M C.cycle
  disk := C.disk
  edges_local := by rw [full]; exact subset_univ _
  image_eq_boundary := (physicalBlock_cycleImage M C.cycle).symm.trans C.image_eq_boundary

def physicalBlock_liftMarkedFamily {r : ℕ} {mark : Q23.Repair.Plane}
    (F : AnnularMarkedNestedFamily M.localDraw r mark) : AnnularMarkedNestedFamily d r mark where
  circle i := physicalBlock_liftEmbedded M (F.circle i)
  nested := F.nested
  excludes_marker := F.excludes_marker
  disjoint := by
    intro i j hn
    refine disjoint_left.mpr ?_
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    have eq : (F.circle j).cycle.vertex q = (F.circle i).cycle.vertex p :=
      M.vertexLabel.injective (Subtype.ext hq)
    exact (disjoint_left.mp (F.disjoint i j hn)) ⟨p,rfl⟩ ⟨q,eq⟩

end LocalDrawing
end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.physicalBlock_image_subset
#print axioms Q23.Repair.LocalDrawing.physicalBlock_liftMarkedFamily
