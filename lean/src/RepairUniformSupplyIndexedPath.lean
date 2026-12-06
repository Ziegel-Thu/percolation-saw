import RepairUniformSupplyPhysicalGraph

open Set
noncomputable section
namespace Q23.Repair

theorem UniformSupplyLatticeGraph.graphPath_of_saw_indexed (P : UniformSupplyLatticeGraph)
    {v : Vertex} {n : ℕ} (W : SAW v n)
    (hV : range W.vertices ⊆ range P.vertex)
    (hE : ↑(walkEdges W) ⊆ range P.bond) :
    ∃ (Q : GraphPath P.graph) (hLength : Q.length = n),
      (∀ i : Fin (n+1), P.vertex (Q.vertex (Fin.cast (by rw [hLength]) i)) = W.vertices i) ∧
      P.vertex '' Q.vertexSet = range W.vertices ∧
      P.bond '' Q.edgeSet = (walkEdges W : Set Edge) ∧
      P.vertex Q.start = v ∧ P.vertex Q.finish = W.vertices (Fin.last n) ∧
      P.drawing.pathImage Q = endpointWalkTrace W := by
  classical
  have hw (i : Fin n) := Finset.mem_image.mpr
    (⟨i, Finset.mem_univ _, rfl⟩ : ∃ j ∈ (Finset.univ : Finset (Fin n)),
      edgeOfAdjacent _ _ (W.adjacent j) = edgeOfAdjacent _ _ (W.adjacent i))
  choose vv hv using fun i => hV (mem_range_self i)
  choose ee he using fun i => hE (hw i)
  have hi (i : Fin n) : P.graph.Incident (ee i) (vv i.castSucc) (vv i.succ) := by
    have h : latticeAdj (P.vertex (vv i.castSucc)) (P.vertex (vv i.succ)) := by
      rw [hv,hv]
      exact W.adjacent i
    apply (P.bond_incident h).mp
    apply Subtype.ext
    change (P.bond (ee i)).val = s(P.vertex (vv i.castSucc),P.vertex (vv i.succ))
    rw [he,hv,hv]
    rfl
  let Q : GraphPath P.graph := ⟨n,vv,ee,by
    intro i j h
    apply W.injective
    simpa only [hv] using congrArg P.vertex h,hi⟩
  have hv' : P.vertex '' Q.vertexSet = range W.vertices := by
    change P.vertex '' range vv = range W.vertices
    rw [← range_comp]
    exact congrArg range (funext hv)
  have he' : P.bond '' Q.edgeSet = (walkEdges W : Set Edge) := by
    change P.bond '' range ee = _
    rw [← range_comp]
    ext e
    simp only [mem_range, Function.comp_apply, he, Finset.mem_coe, walkEdges, Finset.mem_image,
      Finset.mem_univ, true_and]
  have hstart : P.vertex Q.start = v := (hv 0).trans W.start
  have hfinish : P.vertex Q.finish = W.vertices (Fin.last n) := hv _
  refine ⟨Q,rfl,hv,hv',he',hstart,hfinish,?_⟩
  ext p; constructor
  · intro hp
    change p ∈ (latticePoint ∘ P.vertex) '' Q.vertexSet ∪
      ⋃ e ∈ Q.edgeSet, P.drawing.edgeImage e at hp
    rcases hp with ⟨x,hx,rfl⟩ | hp
    · rcases hx with ⟨i,rfl⟩
      exact Or.inl ⟨i,by omega,by omega,by change latticePoint (P.vertex (vv i)) = _; rw [hv]; rfl⟩
    · obtain ⟨e,he',hp⟩ := mem_iUnion₂.mp hp
      rcases he' with ⟨i,rfl⟩
      refine Or.inr ⟨i,by omega,i.isLt,?_⟩
      rw [P.bond_trace, he] at hp
      obtain ⟨a,b,hab,hp⟩ := hp
      rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hp
      · rwa [segment_symm]
  · intro hp
    change p ∈ (latticePoint ∘ P.vertex) '' Q.vertexSet ∪
      ⋃ e ∈ Q.edgeSet, P.drawing.edgeImage e
    rcases hp with ⟨i,_,_,rfl⟩|⟨i,_,_,hp⟩
    · exact Or.inl ⟨vv i,⟨i,rfl⟩,by change latticePoint (P.vertex (vv i)) = _; rw [hv]; rfl⟩
    · refine Or.inr (mem_iUnion₂.mpr ⟨ee i,⟨i,rfl⟩,?_⟩)
      rw [P.bond_trace, he]
      exact ⟨_,_,rfl,hp⟩

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyLatticeGraph.graphPath_of_saw_indexed
