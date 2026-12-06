import RepairUniformSupplyDrawing

open Set
noncomputable section
namespace Q23.Repair

def UniformSupplyLatticeGraph.bond (P : UniformSupplyLatticeGraph) (e : P.graph.Edge) : Edge :=
  edgeOfAdjacent (P.vertex (P.graph.src e)) (P.vertex (P.graph.dst e)) (P.adjacent e)

/-- Exactly the finite physical vertices and bonds selected by the lifts,
including singletons and omitting all unselected ambient lattice edges. -/
theorem uniformSupply_latticeGraph_exists (S : Finset Vertex) (E : Finset Edge)
    (hend : ∀ e ∈ E, ∃ a ∈ S, ∃ b ∈ S, ∃ h : latticeAdj a b, edgeOfAdjacent a b h = e) :
    ∃ P : UniformSupplyLatticeGraph,
      range P.vertex = (S : Set Vertex) ∧ range P.bond = (E : Set Edge) := by
  classical
  let s := (Fintype.equivFin (↑S : Type)).symm
  let t := (Fintype.equivFin (↑E : Type)).symm
  choose a ha b hb hadj hab using fun e : E => hend e.val e.property
  let src := fun i : Fin (Fintype.card (↑E : Type)) => s.symm ⟨a (t i),ha (t i)⟩
  let dst := fun i : Fin (Fintype.card (↑E : Type)) => s.symm ⟨b (t i),hb (t i)⟩
  let G : FiniteMultigraph := ⟨_,_,src,dst⟩
  let v : G.Vertex → Vertex := fun i => (s i).val
  have hs (e : G.Edge) : v (G.src e) = a (t e) := by
    show (s (s.symm _)).val = _; simp
  have ht (e : G.Edge) : v (G.dst e) = b (t e) := by
    show (s (s.symm _)).val = _; simp
  have he (e : G.Edge) : latticeAdj (v (G.src e)) (v (G.dst e)) := by
    rw [hs,ht]; exact hadj (t e)
  have hbond (e : G.Edge) : edgeOfAdjacent _ _ (he e) = (t e).val := by
    apply Subtype.ext
    change s(v (G.src e),v (G.dst e)) = (t e).val.val
    rw [hs,ht]
    exact congrArg Subtype.val (hab (t e))
  let P : UniformSupplyLatticeGraph :=
    ⟨G,v,Subtype.val_injective.comp s.injective,he,by
      intro i j hij
      exact t.injective (Subtype.ext ((hbond i).symm.trans (hij.trans (hbond j))))⟩
  refine ⟨P,?_,?_⟩
  · ext x; constructor
    · rintro ⟨i,rfl⟩
      exact (s i).property
    · intro hx
      exact ⟨s.symm ⟨x,hx⟩, by show (s (s.symm _)).val = x; simp⟩
  · ext e; constructor
    · rintro ⟨i,rfl⟩
      rw [UniformSupplyLatticeGraph.bond, hbond]
      exact (t i).property
    · intro he
      refine ⟨t.symm ⟨e,he⟩,?_⟩
      rw [UniformSupplyLatticeGraph.bond, hbond]
      simp

theorem UniformSupplyLatticeGraph.bond_incident (P : UniformSupplyLatticeGraph)
    {e : P.graph.Edge} {u v : P.graph.Vertex}
    (h : latticeAdj (P.vertex u) (P.vertex v)) :
    P.bond e = edgeOfAdjacent _ _ h ↔ P.graph.Incident e u v := by
  constructor
  · intro h'
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h') with h₀ | h₁
    · exact Or.inl ⟨P.vertex_injective h₀.1,P.vertex_injective h₀.2⟩
    · exact Or.inr ⟨P.vertex_injective h₁.1,P.vertex_injective h₁.2⟩
  · rintro (⟨hs,ht⟩|⟨hs,ht⟩) <;> apply Subtype.ext <;>
      change s(P.vertex (P.graph.src e),P.vertex (P.graph.dst e)) = s(P.vertex u,P.vertex v) <;>
      rw [hs,ht]
    exact Sym2.eq_swap

theorem UniformSupplyLatticeGraph.bond_trace (P : UniformSupplyLatticeGraph)
    (e : P.graph.Edge) : P.drawing.edgeImage e = endpointEdgeTrace (P.bond e) := by
  rw [P.drawing_edgeImage]
  ext p
  constructor
  · exact fun hp => ⟨P.vertex (P.graph.src e),P.vertex (P.graph.dst e),rfl,hp⟩
  · rintro ⟨a,b,hab,hp⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hp
    · rwa [segment_symm]

/-- An actual lattice SAW supported on the physical graph becomes a genuine
simple multigraph path with the exact physical trace and bond set. -/
theorem UniformSupplyLatticeGraph.graphPath_of_saw (P : UniformSupplyLatticeGraph)
    {v : Vertex} {n : ℕ} (W : SAW v n)
    (hV : range W.vertices ⊆ range P.vertex)
    (hE : ↑(walkEdges W) ⊆ range P.bond) :
    ∃ Q : GraphPath P.graph,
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
  refine ⟨Q,hv',he',hstart,hfinish,?_⟩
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

#print axioms Q23.Repair.uniformSupply_latticeGraph_exists
#print axioms Q23.Repair.UniformSupplyLatticeGraph.bond_incident
#print axioms Q23.Repair.UniformSupplyLatticeGraph.bond_trace
#print axioms Q23.Repair.UniformSupplyLatticeGraph.graphPath_of_saw
