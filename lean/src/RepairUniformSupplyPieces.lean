import RepairUniformSupplyPhysicalGraph
import RepairPathOps
import RepairDrawnCycleJordan

open Set
noncomputable section
namespace Q23.Repair

/-- The common graph of actual open lifted pieces. In particular overlapping
pieces use the identical edge and vertex indices, not separate copies. -/
theorem uniformSupply_realize_open_pieces {ι : Type*} [Fintype ι] (ω : Environment)
    (v : ι → Vertex) (n : ι → ℕ) (W : ∀ i, SAW (v i) (n i))
    (hopen : ∀ i, isOpenWalk ω (W i)) :
    ∃ P : UniformSupplyLatticeGraph, ∃ F : ι → GraphPath P.graph,
      (∀ e, ω (P.bond e) = true) ∧
      (∀ i, P.vertex (F i).start = v i ∧
        P.vertex (F i).finish = (W i).vertices (Fin.last (n i)) ∧
        P.drawing.pathImage (F i) = endpointWalkTrace (W i) ∧
        P.vertex '' (F i).vertexSet = range (W i).vertices ∧
        P.bond '' (F i).edgeSet = (walkEdges (W i) : Set Edge)) ∧
      (∀ e : P.graph.Edge, ∃ i, e ∈ (F i).edgeSet) := by
  classical
  let S : Finset Vertex := Finset.univ.biUnion (fun i => Finset.univ.image (W i).vertices)
  let E : Finset Edge := Finset.univ.biUnion (fun i => walkEdges (W i))
  have hS (i : ι) (j : Fin (n i + 1)) : (W i).vertices j ∈ S := by
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
      Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩
  have hE (e : Edge) :
      e ∈ E ↔ ∃ i, e ∈ walkEdges (W i) := by
    simp [E, Finset.mem_biUnion]
  have hend (e : Edge) (he : e ∈ E) :
      ∃ a ∈ S, ∃ b ∈ S, ∃ h : latticeAdj a b, edgeOfAdjacent a b h = e := by
    obtain ⟨i,hi⟩ := (hE e).mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨_,hS i j.castSucc,_,hS i j.succ,(W i).adjacent j,rfl⟩
  obtain ⟨P,hPV,hPE⟩ := uniformSupply_latticeGraph_exists S E hend
  have hVeach (i : ι) : range (W i).vertices ⊆ range P.vertex := by
    rw [hPV]
    rintro _ ⟨j,rfl⟩
    exact hS i j
  have hEeach (i : ι) : (↑(walkEdges (W i)) : Set Edge) ⊆ range P.bond := by
    rw [hPE]
    intro e he
    exact (hE e).mpr ⟨i,he⟩
  choose F hFv hFe hstart hfinish htrace using
    fun i => P.graphPath_of_saw (W i) (hVeach i) (hEeach i)
  have hall : ∀ e : P.graph.Edge, ∃ i, P.bond e ∈ (walkEdges (W i) : Set Edge) := by
    intro e
    apply (hE _).mp
    change P.bond e ∈ (E : Set Edge)
    rw [← hPE]
    exact mem_range_self e
  refine ⟨P,F,?_,fun i => ⟨hstart i,hfinish i,htrace i,hFv i,hFe i⟩,?_⟩
  · intro e
    obtain ⟨i,hi⟩ := hall e
    exact hopen i _ hi
  · intro e
    obtain ⟨i,hi⟩ := hall e
    rw [← hFe i] at hi
    obtain ⟨f,hf,he⟩ := hi
    exact ⟨i,P.edge_injective he ▸ hf⟩

/-- The graph cycle obtained by closing real pieces carries exactly their
full physical traces, and admits an actual parameterized Jordan disk. -/
theorem UniformSupplyLatticeGraph.cycle_of_pieces (P : UniformSupplyLatticeGraph)
    {k : ℕ} (F : GraphPathCycleFamily P.graph k) :
    ∃ C : EmbeddedJordanCycle P.drawing,
      C.disk.boundary = ⋃ i, P.drawing.pathImage (F.path i) ∧
      C.cycle.vertexSet = {v | ∃ i, v ∈ (F.path i).vertexSet} ∧
      C.cycle.edgeSet = {e | ∃ i, e ∈ (F.path i).edgeSet} := by
  obtain ⟨Q,hQV,hQE⟩ := graphCycle_of_path_cycle_family F
  obtain ⟨C,hC⟩ := P.drawing.exists_embeddedJordanCycle Q
    (by intro e _; trivial)
  refine ⟨C,?_,hC ▸ hQV,hC ▸ hQE⟩
  rw [← C.image_eq_boundary,hC, LocalDrawing.cycleImage, hQV, hQE]
  ext p
  simp only [LocalDrawing.graphImage, LocalDrawing.pathImage, mem_iUnion, mem_union,
    mem_image, mem_setOf_eq]
  aesop

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_realize_open_pieces
#print axioms Q23.Repair.UniformSupplyLatticeGraph.cycle_of_pieces
