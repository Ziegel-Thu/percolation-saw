import RepairUniformSupplyIndexedPath
import RepairUniformSupplyCircleIntoGraph

open Set
noncomputable section
namespace Q23.Repair

/-- One finite graph simultaneously realizing all literal ring bonds and
all literal rail bonds. Shared bonds and shared vertices are not copied. -/
theorem uniformSupply_common_band_graph {ω : Environment}
    {m q : ℕ} (C : Fin m → EndpointLatticeCircle)
    (s : Fin q → Vertex) (n : Fin q → ℕ) (W : ∀ j, SAW (s j) (n j))
    (hC : ∀ i, (C i).isOpen ω) (hW : ∀ j, isOpenWalk ω (W j)) :
    ∃ P : UniformSupplyLatticeGraph,
      (∀ e, ω (P.bond e) = true) ∧
      (∀ e : P.graph.Edge, P.bond e ∈
        (⋃ i, (C i).bondSet) ∪ ⋃ j, (walkEdges (W j) : Set Edge)) ∧
      (∀ i, range (C i).vertex ⊆ range P.vertex ∧ (C i).bondSet ⊆ range P.bond) ∧
      (∀ j, range (W j).vertices ⊆ range P.vertex ∧
        (walkEdges (W j) : Set Edge) ⊆ range P.bond) := by
  classical
  let cv (i : Fin m) := Finset.univ.image (C i).vertex
  let ce (i : Fin m) := Finset.univ.image (fun k : Fin (C i).length =>
    edgeOfAdjacent ((C i).vertex k)
      ((C i).vertex (cycleNext (C i).length (by have := (C i).length_ge_four; omega) k))
      ((C i).adjacent k))
  let wv (j : Fin q) := Finset.univ.image (W j).vertices
  let VS : Finset Vertex := Finset.univ.biUnion cv ∪ Finset.univ.biUnion wv
  let ES : Finset Edge := Finset.univ.biUnion ce ∪ Finset.univ.biUnion (fun j => walkEdges (W j))
  have hcv (i : Fin m) (k : Fin (C i).length) : (C i).vertex k ∈ VS :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
      Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩))
  have hwv (j : Fin q) (k : Fin (n j+1)) : (W j).vertices k ∈ VS :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,
      Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩))
  have hES (e : Edge) :
      e ∈ ES ↔ e ∈ (⋃ i, (C i).bondSet) ∪ ⋃ j, (walkEdges (W j) : Set Edge) := by
    simp only [ES,ce,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,
      Finset.mem_image,mem_union,mem_iUnion,Finset.mem_coe,EndpointLatticeCircle.bondSet,mem_range]
  have hend (e : Edge) (he : e ∈ ES) :
      ∃ a ∈ VS, ∃ b ∈ VS, ∃ h : latticeAdj a b, edgeOfAdjacent a b h = e := by
    rcases (hES e).mp he with hc|hw
    · obtain ⟨i,⟨k,rfl⟩⟩ := mem_iUnion.mp hc
      exact ⟨_,hcv i k,_,hcv i _,(C i).adjacent k,rfl⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      change e ∈ walkEdges (W j) at hj
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨_,hwv j k.castSucc,_,hwv j k.succ,(W j).adjacent k,rfl⟩
  obtain ⟨P,hPV,hPE⟩ := uniformSupply_latticeGraph_exists VS ES hend
  have hAll (e : P.graph.Edge) : P.bond e ∈ (⋃ i, (C i).bondSet) ∪ ⋃ j, (walkEdges (W j) : Set Edge) := by
    apply (hES _).mp
    change P.bond e ∈ (ES : Set Edge)
    rw [← hPE]
    exact mem_range_self e
  refine ⟨P,?_,hAll,fun i => ⟨?_,?_⟩,fun j => ⟨?_,?_⟩⟩
  · intro e
    rcases hAll e with hc|hw
    · obtain ⟨i,⟨k,hk⟩⟩ := mem_iUnion.mp hc
      rw [← hk]
      exact hC i k
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      exact hW j _ hj
  · rw [hPV]
    rintro _ ⟨k,rfl⟩
    exact hcv i k
  · rw [hPE]
    intro e he
    exact (hES e).mpr (Or.inl (mem_iUnion.mpr ⟨i,he⟩))
  · rw [hPV]
    rintro _ ⟨k,rfl⟩
    exact hwv j k
  · rw [hPE]
    intro e he
    exact (hES e).mpr (Or.inr (mem_iUnion.mpr ⟨j,he⟩))

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_common_band_graph
