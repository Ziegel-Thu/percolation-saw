import RepairDryWellPreparationPendantAssembly
import RepairLinkageCostData

open Set
namespace Q23.Repair
namespace PendantGraphInput

/-- Cyclically ordered old seams between replacement branches. Branches may
be singleton paths; each seam is one actual retained exterior edge. -/
structure SpliceSkeleton {G : FiniteMultigraph} (k : ℕ) where
  geTwo : 2 ≤ k
  branch : Fin k → GraphPath G
  seam : Fin k → G.Edge
  seam_injective : Function.Injective seam
  disjoint_branches : ∀ i j, i ≠ j → Disjoint (branch i).vertexSet (branch j).vertexSet
  seam_incident : ∀ i, G.Incident (seam i) (branch i).finish
    (branch (cycleNext k (by omega) i)).start
  seam_not_branch : ∀ i j, seam i ∉ (branch j).edgeSet

private theorem splice_onePath {F : FiniteMultigraph} (e : F.Edge) (v w : F.Vertex)
    (hvw : v ≠ w) (he : F.Incident e v w) :
    ∃ R : GraphPath F, 0 < R.length ∧ R.start = v ∧ R.finish = w ∧
      R.vertexSet = {v,w} ∧ R.edgeSet = {e} := by
  let R : GraphPath F := {
    length := 1
    vertex := ![v,w]
    edge := fun _ => e
    vertex_injective := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    incidence := by
      intro i
      fin_cases i
      exact he
  }
  refine ⟨R,by change 0 < (1 : ℕ); omega,rfl,rfl,?_,?_⟩
  · ext z
    change (∃ j : Fin 2, ![v,w] j = z) ↔ z ∈ ({v,w} : Set F.Vertex)
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · intro hz
      rcases (show z = v ∨ z = w by simpa using hz) with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  · ext e'
    change (∃ _ : Fin 1, e = e') ↔ e' ∈ ({e} : Set F.Edge)
    simp [eq_comm]

private theorem splice_edge_src {G : FiniteMultigraph} (Q : GraphPath G)
    {e : G.Edge} (he : e ∈ Q.edgeSet) : G.src e ∈ Q.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  exact (Q.incidence i).elim (fun h => ⟨_,h.1.symm⟩) (fun h => ⟨_,h.1.symm⟩)

/-- Exact conditional splice assembly. One cycle, not merely a 2-regular
subgraph, is built from the old seams in original cyclic order and one
replacement simple path per branch. An outside terminal must be in a
retained singleton or at one of the retained branch/seam endpoints. -/
theorem SpliceSkeleton.assemble {G : FiniteMultigraph} {k : ℕ}
    (F : SpliceSkeleton (G:=G) k) (T : Set G.Vertex)
    (hT : ∀ t ∈ T, ∃ i, t ∈ (F.branch i).vertexSet) :
    ∃ R : GraphCycle G, TerminalCycle G T R ∧
      R.vertexSet = {v | ∃ i, v ∈ (F.branch i).vertexSet} ∧
      R.edgeSet = ({e | ∃ i, e ∈ (F.branch i).edgeSet} ∪ range F.seam) := by
  classical
  let nxt := cycleNext k (by have := F.geTwo; omega)
  let v := fun i => (F.branch i).start
  let w := fun i => (F.branch i).finish
  have hv (i : Fin k) : v i ∈ (F.branch i).vertexSet := ⟨0,rfl⟩
  have hw (i : Fin k) : w i ∈ (F.branch i).vertexSet := ⟨Fin.last _,rfl⟩
  have stepNe (i : Fin k) : i ≠ nxt i := by
    intro h
    have h₁ := congrArg Fin.val h
    change i.val = (i.val+1)%k at h₁
    have hk := F.geTwo
    have hi := i.isLt
    by_cases hlt : i.val+1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h₁
      omega
    · rw [show i.val+1=k by omega,Nat.mod_self] at h₁
      omega
  have other (i j : Fin k) (h : i ≠ j) {x : G.Vertex}
      (hi : x ∈ (F.branch i).vertexSet) (hj : x ∈ (F.branch j).vertexSet) : False :=
    disjoint_left.mp (F.disjoint_branches i j h) hi hj
  have vInj : Function.Injective v := by
    intro i j h
    by_contra hn
    exact other i j hn (hv i) (h.symm ▸ hv j)
  have pieces (i : Fin k) : ∃ Q : GraphPath G, 0 < Q.length ∧
      Q.start = v i ∧ Q.finish = v (nxt i) ∧
      Q.vertexSet = (F.branch i).vertexSet ∪ {v (nxt i)} ∧
      Q.edgeSet = (F.branch i).edgeSet ∪ {F.seam i} := by
    have hd : w i ≠ v (nxt i) := fun h =>
      other i (nxt i) (stepNe i) (hw i) (h.symm ▸ hv (nxt i))
    obtain ⟨E,hp,hs,hf,hV,hE⟩ := splice_onePath (F.seam i) _ _ hd (F.seam_incident i)
    have hj (z : G.Vertex) : z ∈ (F.branch i).vertexSet → z ≠ v (nxt i) :=
      fun hz h => other i (nxt i) (stepNe i) hz (h.symm ▸ hv (nxt i))
    have hi : (F.branch i).vertexSet ∩ E.vertexSet = {(F.branch i).finish} := by
      rw [hV]
      ext z
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hz,h|h⟩
        · exact h
        · exact (hj z hz h).elim
      · rintro rfl
        exact ⟨hw i,Or.inl rfl⟩
    obtain ⟨Q,hq,qs,qf,qv,qe⟩ := graphPath_concat_exists (F.branch i) E hs.symm hi
    refine ⟨Q,by omega,qs,qf.trans hf,?_,qe.trans (by rw [hE])⟩
    rw [qv,hV]
    ext z
    simp only [mem_union,mem_insert_iff,mem_singleton_iff]
    have hh : z = w i → z ∈ (F.branch i).vertexSet := fun he => he.symm ▸ hw i
    tauto
  choose Q hp hs hf hV hE using pieces
  have only (i j : Fin k) (h : v j ∈ (Q i).vertexSet) : j = i ∨ j = nxt i := by
    rw [hV] at h
    rcases h with h|h
    · left
      by_contra hn
      exact other j i hn (hv j) h
    · exact Or.inr (vInj (mem_singleton_iff.mp h))
  let P : GraphPathCycleFamily G k := {
    k_ge_two := F.geTwo
    joint := v
    joint_injective := vInj
    path := Q
    path_positive := hp
    path_start := hs
    path_finish := hf
    only_endpoint_joints := only
    path_intersections := by
      intro i j hij x hx hy
      have hx' := hx
      have hy' := hy
      rw [hV] at hx' hy'
      rcases hy' with hy'|hy'
      · rcases hx' with hx'|hx'
        · exact (other i j hij hx' hy').elim
        · obtain rfl := mem_singleton_iff.mp hx'
          exact ⟨nxt i,rfl,Or.inr rfl,only j _ hy⟩
      · obtain rfl := mem_singleton_iff.mp hy'
        exact ⟨nxt j,rfl,only i _ hx,Or.inr rfl⟩
    path_edges_disjoint := by
      intro i j hij
      apply disjoint_left.mpr
      intro e he hf
      rw [hE] at he hf
      rcases he with he|he <;> rcases hf with hf|hf
      · exact other i j hij (splice_edge_src _ he) (splice_edge_src _ hf)
      · exact F.seam_not_branch j i ((mem_singleton_iff.mp hf) ▸ he)
      · exact F.seam_not_branch i j ((mem_singleton_iff.mp he) ▸ hf)
      · exact hij (F.seam_injective ((mem_singleton_iff.mp he).symm.trans (mem_singleton_iff.mp hf))) }
  obtain ⟨R,hrV,hrE⟩ := graphCycle_of_path_cycle_family P
  change R.vertexSet = {z | ∃ i, z ∈ (Q i).vertexSet} at hrV
  change R.edgeSet = {z | ∃ i, z ∈ (Q i).edgeSet} at hrE
  have hRV : R.vertexSet = {z | ∃ i, z ∈ (F.branch i).vertexSet} := by
    rw [hrV]
    ext z
    constructor
    · rintro ⟨i,hi⟩
      rw [hV] at hi
      rcases hi with hi|hi
      · exact ⟨i,hi⟩
      · exact ⟨nxt i,(mem_singleton_iff.mp hi).symm ▸ hv (nxt i)⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,(hV i).symm ▸ Or.inl hi⟩
  refine ⟨R,fun t ht => hRV.symm ▸ hT t ht,hRV,?_⟩
  rw [hrE]
  ext e
  constructor
  · rintro ⟨i,hi⟩
    rw [hE] at hi
    exact hi.elim (fun h => Or.inl ⟨i,h⟩) (fun h => Or.inr ⟨i,(mem_singleton_iff.mp h).symm⟩)
  · rintro (⟨i,hi⟩|⟨i,rfl⟩)
    · exact ⟨i,(hE i).symm ▸ Or.inl hi⟩
    · exact ⟨i,(hE i).symm ▸ Or.inr (mem_singleton _)⟩

/-- A real splice on a unique spanning instance has exactly the old edge
support. This is the conditional uniqueness composition, before deriving
the ordered seams from the original cyclic runs. -/
theorem SpliceSkeleton.edge_support_eq_of_uniqueSpanning {G : FiniteMultigraph}
    {k : ℕ} (F : SpliceSkeleton (G:=G) k) {T : Set G.Vertex} {S : GraphCycle G}
    (hunique : UniqueSpanningCycle G T S)
    (hT : ∀ t ∈ T, ∃ i, t ∈ (F.branch i).vertexSet) :
    ({e | ∃ i, e ∈ (F.branch i).edgeSet} ∪ range F.seam) = S.edgeSet := by
  obtain ⟨R,hRT,_,hRE⟩ := F.assemble T hT
  exact hRE.symm.trans (hunique.2.2 R hRT)

#print axioms SpliceSkeleton.assemble
#print axioms SpliceSkeleton.edge_support_eq_of_uniqueSpanning
end PendantGraphInput
end Q23.Repair
