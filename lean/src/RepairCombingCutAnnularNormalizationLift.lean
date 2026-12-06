import RepairCombingCutAnnularNormalizationAssembly
import RepairNormalizationLiftBuildPath
import RepairUniformSupplyRingRoute

open Set
namespace Q23.Repair
namespace ClosedEdgeBranchPartition
noncomputable section

variable {G : FiniteMultigraph} {S : GraphCycle G} {Z : Set G.Edge}
  (B : ClosedEdgeBranchPartition Z S) (hspan : S.vertexSet = univ)

private def oneEdge (e : G.Edge) (u v : G.Vertex) (hd : u ≠ v)
    (he : G.Incident e u v) : GraphPath G where
  length := 1
  vertex := ![u,v]
  edge := fun _ => e
  vertex_injective := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  incidence := by intro i; fin_cases i; exact he

private theorem oneEdge_vertexSet {e : G.Edge} {u v : G.Vertex} {hd : u ≠ v}
    {he : G.Incident e u v} : (oneEdge e u v hd he).vertexSet = {u,v} := by
  ext w; constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h|h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(mem_singleton_iff.mp h).symm⟩

private theorem oneEdge_edgeSet {e : G.Edge} {u v : G.Vertex} {hd : u ≠ v}
    {he : G.Incident e u v} : (oneEdge e u v hd he).edgeSet = {e} := by
  ext f; constructor
  · rintro ⟨_,rfl⟩; rfl
  · intro hf; exact ⟨⟨0,by change 0 < 1; decide⟩,(mem_singleton_iff.mp hf).symm⟩

private theorem old_endpoints (Q : GraphCycle (B.annularQuotient hspan)) (i : Fin Q.length) :
    ∃ u v : G.Vertex, G.Incident (Q.edge i) u v ∧
      u ∈ (B.branch (Q.vertex i)).vertexSet ∧
      v ∈ (B.branch (Q.vertex (Normalization.liftNext Q i))).vertexSet := by
  rcases Q.incidence i with h|h
  · exact ⟨G.src (Q.edge i),G.dst (Q.edge i),Or.inl ⟨rfl,rfl⟩,
      (B.annularQuotient_src hspan _ _).mp h.1,(B.annularQuotient_dst hspan _ _).mp h.2⟩
  · exact ⟨G.dst (Q.edge i),G.src (Q.edge i),Or.inr ⟨rfl,rfl⟩,
      (B.annularQuotient_dst hspan _ _).mp h.2,(B.annularQuotient_src hspan _ _).mp h.1⟩

/-- Lift any simple quotient cycle retaining old labels and connecting
incidences only inside branches. For each used quotient vertex, the old
cycle hits its actual physical branch. -/
theorem annular_simple_cycle_lift (Q : GraphCycle (B.annularQuotient hspan))
    (hQ : Disjoint Q.edgeSet (S.edgeSet ∩ Z)) :
    ∃ L : GraphCycle G, Q.edgeSet ⊆ L.edgeSet ∧ L.edgeSet ⊆ Q.edgeSet ∪ (S.edgeSet ∩ Z) ∧
      ∀ i ∈ Q.vertexSet, ((B.branch i).vertexSet ∩ L.vertexSet).Nonempty := by
  let n := Normalization.liftNext Q
  let p := cyclePrevious Q.length (by have := Q.length_ge_two; omega)
  have hnp (i) : n (p i) = i := supply_cycle_next_previous Q.length _ i
  have hpn (i) : p (n i) = i := Normalization.liftNext_injective Q (hnp (n i))
  choose u v huv hu hv using B.old_endpoints hspan Q
  let w i := v (p i)
  have hw (i) : w i ∈ (B.branch (Q.vertex i)).vertexSet := by
    have h := hv (p i)
    change v (p i) ∈ (B.branch (Q.vertex (n (p i)))).vertexSet at h
    rwa [hnp] at h
  have hW (i) : w (n i) = v i := congrArg v (hpn i)
  have hb (i j : Fin Q.length) {x : G.Vertex}
      (hi : x ∈ (B.branch (Q.vertex i)).vertexSet) (hj : x ∈ (B.branch (Q.vertex j)).vertexSet) :
      i = j := Q.vertex_injective (B.annular_branch_eq hi hj)
  have hne (i) : u i ≠ v i := fun h =>
    Normalization.liftNext_ne Q i (hb _ _ (h.symm ▸ hv i) (hu i))
  let E i := oneEdge (G := G) (Q.edge i) (u i) (v i) (hne i) (huv i)
  choose C hs hf hcV hcE using
    fun i => Normalization.branch_subpath_exists (B.branch (Q.vertex i)) (w i) (u i) (hw i) (hu i)
  have hInt (i) : (C i).vertexSet ∩ (E i).vertexSet = {u i} := by
    rw [show (E i).vertexSet = {u i,v i} from oneEdge_vertexSet]
    ext x
    constructor
    · rintro ⟨hx,h'|h'⟩
      · exact h'
      · have he := hb i (n i) (hcV i hx) ((mem_singleton_iff.mp h').symm ▸ hv i)
        exact (Normalization.liftNext_ne Q i he.symm).elim
    · rintro rfl
      exact ⟨⟨Fin.last _,hf i⟩,Or.inl rfl⟩
  choose P hlen hst hfi hPV hPE using
    fun i => graphPath_concat_exists (C i) (E i) (hf i) (by rw [hf i]; exact hInt i)
  have hV (i) : (P i).vertexSet ⊆ (B.branch (Q.vertex i)).vertexSet ∪ {w (n i)} := by
    rw [hPV,show (E i).vertexSet = {u i,v i} from oneEdge_vertexSet]
    rintro x (h|h|h)
    · exact Or.inl (hcV i h)
    · exact Or.inl (h.symm ▸ hu i)
    · exact Or.inr ((hW i).symm ▸ h)
  have hEd (i) : (P i).edgeSet = (C i).edgeSet ∪ {(show G.Edge from Q.edge i)} := by
    rw [hPE,show (E i).edgeSet = {(show G.Edge from Q.edge i)} from oneEdge_edgeSet]
  have hFin (i) : (P i).finish = w (n i) := (hfi i).trans (hW i).symm
  have hStart (i) : (P i).start = w i := (hst i).trans (hs i)
  let J : GraphPathCycleFamily G Q.length :=
    { k_ge_two := Q.length_ge_two
      joint := w
      joint_injective := fun i j h => hb i j (hw i) (h.symm ▸ hw j)
      path := P
      path_positive := fun i => by rw [hlen]; change 0 < (C i).length+1; omega
      path_start := hStart
      path_finish := hFin
      only_endpoint_joints := fun i j hj => by
        rcases hV i hj with h|h
        · exact Or.inl (hb j i (hw j) h)
        · exact Or.inr (hb j (n i) (hw j) ((mem_singleton_iff.mp h).symm ▸ hw (n i)))
      path_intersections := fun i j hij x hi hj => by
        rcases hV i hi with hi|hi <;> rcases hV j hj with hj|hj
        · exact (hij (hb i j hi hj)).elim
        · have hj' := mem_singleton_iff.mp hj
          exact ⟨n j,hj',Or.inl (hb (n j) i (hj'.symm ▸ hw (n j)) hi),Or.inr rfl⟩
        · have hi' := mem_singleton_iff.mp hi
          exact ⟨n i,hi',Or.inr rfl,Or.inl (hb (n i) j (hi'.symm ▸ hw (n i)) hj)⟩
        · have hi' := mem_singleton_iff.mp hi
          have hj' := mem_singleton_iff.mp hj
          exact (hij (Normalization.liftNext_injective Q
            (hb (n i) (n j) (hi'.symm ▸ hw (n i)) (hj'.symm ▸ hw (n j))))).elim
      path_edges_disjoint := fun i j hij => by
        apply disjoint_left.mpr
        intro e hi hj
        change e ∈ (P i).edgeSet at hi
        change e ∈ (P j).edgeSet at hj
        rw [hEd i] at hi
        rw [hEd j] at hj
        rcases hi with hi|hi <;> rcases hj with hj|hj
        · have hsrc (K : GraphPath G) (hK : e ∈ K.edgeSet) : G.src e ∈ K.vertexSet := by
            obtain ⟨z,rfl⟩ := hK
            rcases K.incidence z with h|h <;> exact ⟨_,h.1.symm⟩
          exact hij (hb i j (hcV i (hsrc _ hi)) (hcV j (hsrc _ hj)))
        · exact disjoint_left.mp hQ (show e ∈ Q.edgeSet from ⟨j,(mem_singleton_iff.mp hj).symm⟩)
            (B.edges_on_cycle _ (hcE i hi))
        · exact disjoint_left.mp hQ (show e ∈ Q.edgeSet from ⟨i,(mem_singleton_iff.mp hi).symm⟩)
            (B.edges_on_cycle _ (hcE j hj))
        · exact hij (Q.edge_injective ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj))) }
  obtain ⟨L,hLv,hLe⟩ := graphCycle_of_path_cycle_family J
  refine ⟨L,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [hLe]
    refine ⟨i,?_⟩
    change Q.edge i ∈ (P i).edgeSet
    rw [hEd]
    exact Or.inr (mem_singleton _)
  · intro e he
    rw [hLe] at he
    obtain ⟨i,hi⟩ := he
    change e ∈ (P i).edgeSet at hi
    rw [hEd] at hi
    exact hi.elim (fun h => Or.inr (B.edges_on_cycle _ (hcE i h)))
      (fun h => Or.inl ⟨i,(mem_singleton_iff.mp h).symm⟩)
  · rintro _ ⟨i,rfl⟩
    refine ⟨w i,hw i,?_⟩
    rw [hLv]
    refine ⟨i,?_⟩
    change w i ∈ (P i).vertexSet
    exact ⟨0,hStart i⟩

end
end ClosedEdgeBranchPartition
end Q23.Repair
#print axioms Q23.Repair.ClosedEdgeBranchPartition.annular_simple_cycle_lift
