import RepairPlane

open Set

namespace Q23.Repair

/-- Fewer than n forbidden vertices miss a complete member of any n pairwise
disjoint supports. No connectedness or local embedding is used here. -/
theorem positiveRiver_object_missed {V : Type*} {n : ℕ} (Z : Finset V)
    (B : Fin n → Set V) (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hZ : Z.card < n) : ∃ i, Disjoint (B i) (↑Z : Set V) := by
  classical
  by_contra! h
  have hm (i : Fin n) : ∃ v, v ∈ B i ∧ v ∈ Z := by
    by_contra! hv
    apply h i
    exact Set.disjoint_left.mpr hv
  choose v hmem using hm
  let f (i : Fin n) : Z := ⟨v i, (hmem i).2⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have he : v i = v j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hB i j hne) (hmem i).1 (he.symm ▸ (hmem j).1)
  have hc := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_coe, Fintype.card_fin] at hc
  omega

/-- Reachability permitting only the listed edge identities and no incidence
through a deleted vertex. In particular this is not induced-graph adjacency. -/
def positiveRiver_reachable {G : FiniteMultigraph} (E : Set G.Edge)
    (Z : Finset G.Vertex) (u v : G.Vertex) : Prop :=
  Relation.EqvGen (fun x y => ∃ e ∈ E, G.Incident e x y ∧ x ∉ Z ∧ y ∉ Z) u v

private theorem positiveRiver_path_reaches_vertex {G : FiniteMultigraph}
    (E : Set G.Edge) (Z : Finset G.Vertex) (P : GraphPath G)
    (hE : P.edgeSet ⊆ E) (hZ : Disjoint P.vertexSet (↑Z : Set G.Vertex))
    (i : Fin (P.length + 1)) : positiveRiver_reachable E Z P.start (P.vertex i) := by
  induction i using Fin.induction with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih =>
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
    exact ⟨P.edge i, hE ⟨i,rfl⟩, P.incidence i,
      fun h => Set.disjoint_left.mp hZ ⟨i.castSucc,rfl⟩ h,
      fun h => Set.disjoint_left.mp hZ ⟨i.succ,rfl⟩ h⟩

private theorem positiveRiver_cycle_reaches_vertex {G : FiniteMultigraph}
    (E : Set G.Edge) (Z : Finset G.Vertex) (C : GraphCycle G)
    (hE : C.edgeSet ⊆ E) (hZ : Disjoint C.vertexSet (↑Z : Set G.Vertex))
    (i : Fin C.length) :
    positiveRiver_reachable E Z (C.vertex ⟨0, by have := C.length_ge_two; omega⟩) (C.vertex i) := by
  have h (n : ℕ) (hn : n < C.length) :
      positiveRiver_reachable E Z (C.vertex ⟨0, by have := C.length_ge_two; omega⟩)
        (C.vertex ⟨n,hn⟩) := by
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
      let i : Fin C.length := ⟨n, by omega⟩
      have heq : cycleNext C.length (by have := C.length_ge_two; omega) i = ⟨n+1,hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      have he := C.incidence i
      rw [heq] at he
      refine Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ ?_)
      exact ⟨C.edge i, hE ⟨i,rfl⟩, he,
        fun h => Set.disjoint_left.mp hZ ⟨i,rfl⟩ h,
        fun h => Set.disjoint_left.mp hZ ⟨⟨n+1,hn⟩,rfl⟩ h⟩
  exact h i.val i.isLt

/-- The strict graph union for one side of the routing step. The prefix roots
are interpreted in G itself, which may be the graph after splitting. -/
def positiveRiver_routeEdges {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G)
    (Q : Fin s → GraphPath G) : Set G.Edge :=
  (⋃ i, (C i).edgeSet) ∪ (⋃ j, (Q j).edgeSet) ∪ (⋃ i, (P i).edgeSet)

/-- The manuscript's three-object fault-avoidance argument. After a split,
the supplied prefix family is disjoint; the definition of the routing edge
set is exactly the three stated path/circle unions. -/
theorem positiveRiver_no_small_separator {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G) (Q : Fin s → GraphPath G)
    (hrm : r ≤ m) (hrs : r ≤ s)
    (hP : ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet)
    (hC : ∀ i j, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet)
    (hQ : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet)
    (hPC : ∀ i j, ((P i).vertexSet ∩ (C j).vertexSet).Nonempty)
    (hQC : ∀ i j, ((Q i).vertexSet ∩ (C j).vertexSet).Nonempty)
    (Z : Finset G.Vertex) (hZ : Z.card < r) :
    ∃ i j, (P i).start ∉ Z ∧ (Q j).finish ∉ Z ∧
      positiveRiver_reachable (positiveRiver_routeEdges P C Q) Z (P i).start (Q j).finish := by
  obtain ⟨i, hi⟩ := positiveRiver_object_missed Z (fun i => (P i).vertexSet) hP hZ
  obtain ⟨j, hj⟩ := positiveRiver_object_missed Z (fun j => (C j).vertexSet) hC (lt_of_lt_of_le hZ hrm)
  obtain ⟨k, hk⟩ := positiveRiver_object_missed Z (fun k => (Q k).vertexSet) hQ (lt_of_lt_of_le hZ hrs)
  obtain ⟨_, ⟨pi, rfl⟩, ⟨cj, hcj⟩⟩ := hPC i j
  obtain ⟨_, ⟨qk, rfl⟩, ⟨cj', hcj'⟩⟩ := hQC k j
  let E := positiveRiver_routeEdges P C Q
  have hPE : (P i).edgeSet ⊆ E := fun _ he => Or.inr (Set.mem_iUnion.mpr ⟨i,he⟩)
  have hCE : (C j).edgeSet ⊆ E := fun _ he => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j,he⟩))
  have hQE : (Q k).edgeSet ⊆ E := fun _ he => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k,he⟩))
  have hp := positiveRiver_path_reaches_vertex E Z (P i) hPE hi pi
  have hc := positiveRiver_cycle_reaches_vertex E Z (C j) hCE hj cj
  have hc' := positiveRiver_cycle_reaches_vertex E Z (C j) hCE hj cj'
  have hq := positiveRiver_path_reaches_vertex E Z (Q k) hQE hk qk
  have hq' := positiveRiver_path_reaches_vertex E Z (Q k) hQE hk (Fin.last (Q k).length)
  rw [hcj] at hc
  rw [hcj'] at hc'
  exact ⟨i, k, fun h => Set.disjoint_left.mp hi ⟨0,rfl⟩ h,
    fun h => Set.disjoint_left.mp hk ⟨Fin.last _,rfl⟩ h,
    Relation.EqvGen.trans _ _ _ hp (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ hc)
      (Relation.EqvGen.trans _ _ _ hc'
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hq) hq')))⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_object_missed
#print axioms Q23.Repair.positiveRiver_no_small_separator
