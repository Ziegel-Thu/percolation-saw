import RepairPlane

namespace Q23.Repair

/-- Edge enumeration is a bijection onto precisely the allowed edge identities. -/
noncomputable def positiveRiver_strictEdgeEquiv {G : FiniteMultigraph}
    (E : Finset G.Edge) : Fin E.card ≃ E :=
  (Fin.castOrderIso (Fintype.card_coe E).symm).toEquiv.trans (Fintype.equivFin E).symm

noncomputable def positiveRiver_splitPlace {G : FiniteMultigraph} {r : ℕ}
    {E : Finset G.Edge} (attach : Fin r ↪ E) (atSource : Fin r → Bool)
    (e : E) (src : Bool) (v : G.Vertex) : Fin (G.vertexCount + r) := by
  classical
  exact if h : ∃ i, attach i = e ∧ atSource i = src then
    Fin.natAdd G.vertexCount (Classical.choose h)
  else Fin.castAdd r v

/-- The strict routing graph has precisely the listed edges. Old vertices remain
available as labels, though any vertex outside their union is isolated. The only
new vertices are the independent degree-one root copies. -/
noncomputable def positiveRiver_strictSplit {G : FiniteMultigraph} {r : ℕ}
    (E : Finset G.Edge) (attach : Fin r ↪ E) (atSource : Fin r → Bool) :
    FiniteMultigraph :=
  { vertexCount := G.vertexCount + r
    edgeCount := E.card
    src := fun i =>
      let e := positiveRiver_strictEdgeEquiv E i
      positiveRiver_splitPlace attach atSource e true (G.src e.val)
    dst := fun i =>
      let e := positiveRiver_strictEdgeEquiv E i
      positiveRiver_splitPlace attach atSource e false (G.dst e.val) }

theorem positiveRiver_splitPlace_eq_copy_iff {G : FiniteMultigraph} {r : ℕ}
    {E : Finset G.Edge} (attach : Fin r ↪ E) (atSource : Fin r → Bool)
    (e : E) (src : Bool) (v : G.Vertex) (i : Fin r) :
    positiveRiver_splitPlace attach atSource e src v = Fin.natAdd G.vertexCount i ↔
      attach i = e ∧ atSource i = src := by
  classical
  unfold positiveRiver_splitPlace
  split
  · rename_i hex
    have hspec := Classical.choose_spec hex
    constructor
    · intro h
      have hi : Classical.choose hex = i := by
        apply Fin.ext
        have he := congrArg Fin.val h
        simp only [Fin.val_natAdd] at he
        omega
      exact hi ▸ hspec
    · intro hi
      rw [attach.injective (hspec.1.trans hi.1.symm)]
  · rename_i hex
    constructor
    · intro h
      have he := congrArg Fin.val h
      have hv : v.val < G.vertexCount := v.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at he
      omega
    · intro hi
      exact (hex ⟨i, hi⟩).elim

/-- Each fresh root copy is incident to exactly its own chosen edge; specifying
the endpoint side ensures the replacement is not a loop. -/
theorem positiveRiver_split_root_incident_iff {G : FiniteMultigraph} {r : ℕ}
    (E : Finset G.Edge) (attach : Fin r ↪ E) (atSource : Fin r → Bool)
    (e : (positiveRiver_strictSplit E attach atSource).Edge) (i : Fin r) :
    (positiveRiver_strictSplit E attach atSource).IncidentAt e (Fin.natAdd G.vertexCount i) ↔
      positiveRiver_strictEdgeEquiv E e = attach i := by
  change
    (positiveRiver_splitPlace attach atSource _ true _ = Fin.natAdd G.vertexCount i ∨
      positiveRiver_splitPlace attach atSource _ false _ = Fin.natAdd G.vertexCount i) ↔ _
  simp only [positiveRiver_splitPlace_eq_copy_iff]
  cases hs : atSource i <;> simp [eq_comm]

/-- Restore an original root, leaving every unsplit original vertex unchanged. -/
def positiveRiver_unsplitVertex {G : FiniteMultigraph} {r : ℕ}
    {E : Finset G.Edge} (attach : Fin r ↪ E) (atSource : Fin r → Bool) :
    Fin (G.vertexCount + r) → G.Vertex :=
  Fin.addCases (motive := fun _ => Fin G.vertexCount) id (fun i => if atSource i then G.src (attach i).val else G.dst (attach i).val)

private theorem positiveRiver_unsplit_place {G : FiniteMultigraph} {r : ℕ}
    {E : Finset G.Edge} (attach : Fin r ↪ E) (atSource : Fin r → Bool)
    (e : E) (src : Bool) :
    positiveRiver_unsplitVertex attach atSource
      (positiveRiver_splitPlace attach atSource e src (if src then G.src e.val else G.dst e.val)) =
        (if src then G.src e.val else G.dst e.val) := by
  classical
  unfold positiveRiver_splitPlace positiveRiver_unsplitVertex
  split
  · rename_i h
    have hs := Classical.choose_spec h
    simp only [Fin.addCases_right, hs.1, hs.2]
  · simp only [Fin.addCases_left, id_eq]; rfl

/-- Incidences in the split graph restore to the original incidences on the
same strict edge identities. This does not assert preservation of injectivity
when two distinct copies correspond to a shared original root. -/
theorem positiveRiver_split_incident_projects {G : FiniteMultigraph} {r : ℕ}
    (E : Finset G.Edge) (attach : Fin r ↪ E) (atSource : Fin r → Bool)
    (e : (positiveRiver_strictSplit E attach atSource).Edge)
    (u v : (positiveRiver_strictSplit E attach atSource).Vertex)
    (h : (positiveRiver_strictSplit E attach atSource).Incident e u v) :
    G.Incident (positiveRiver_strictEdgeEquiv E e).val
      (positiveRiver_unsplitVertex attach atSource u)
      (positiveRiver_unsplitVertex attach atSource v) := by
  have hs : positiveRiver_unsplitVertex attach atSource
      ((positiveRiver_strictSplit E attach atSource).src e) =
      G.src (positiveRiver_strictEdgeEquiv E e).val :=
    positiveRiver_unsplit_place attach atSource _ true
  have hd : positiveRiver_unsplitVertex attach atSource
      ((positiveRiver_strictSplit E attach atSource).dst e) =
      G.dst (positiveRiver_strictEdgeEquiv E e).val :=
    positiveRiver_unsplit_place attach atSource _ false
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨hs.symm.trans (congrArg _ h₁), hd.symm.trans (congrArg _ h₂)⟩
  · exact Or.inr ⟨hs.symm.trans (congrArg _ h₁), hd.symm.trans (congrArg _ h₂)⟩

/-- A split root cannot occur in the interior of a simple routing path. -/
theorem positiveRiver_split_roots_only_endpoints {G : FiniteMultigraph} {r : ℕ}
    (E : Finset G.Edge) (attach : Fin r ↪ E) (atSource : Fin r → Bool)
    (P : GraphPath (positiveRiver_strictSplit E attach atSource))
    (i : Fin r) (k : Fin (P.length + 1))
    (hk : P.vertex k = Fin.natAdd G.vertexCount i) :
    k.val = 0 ∨ k.val = P.length := by
  by_contra! h
  let prev : Fin P.length := ⟨k.val - 1,by have := k.isLt; omega⟩
  let next : Fin P.length := ⟨k.val,by have := k.isLt; omega⟩
  have hp : prev.succ = k := by apply Fin.ext; change k.val - 1 + 1 = k.val; omega
  have hn : next.castSucc = k := by apply Fin.ext; rfl
  have hpInc := P.incidence prev
  have hnInc := P.incidence next
  rw [hp, hk] at hpInc
  rw [hn, hk] at hnInc
  have hep : (positiveRiver_strictSplit E attach atSource).IncidentAt (P.edge prev)
      (Fin.natAdd G.vertexCount i) :=
    hpInc.elim (fun a => Or.inr a.2) (fun a => Or.inl a.1)
  have hen : (positiveRiver_strictSplit E attach atSource).IncidentAt (P.edge next)
      (Fin.natAdd G.vertexCount i) :=
    hnInc.elim (fun a => Or.inl a.1) (fun a => Or.inr a.2)
  have heq : P.edge prev = P.edge next :=
    (positiveRiver_strictEdgeEquiv E).injective
      (((positiveRiver_split_root_incident_iff E attach atSource _ i).mp hep).trans
        ((positiveRiver_split_root_incident_iff E attach atSource _ i).mp hen).symm)
  rw [heq] at hpInc
  have hv : P.vertex prev.castSucc = P.vertex next.succ := by
    rcases hpInc with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hnInc with ⟨c,d⟩ | ⟨c,d⟩
    · exact a.symm.trans (c.trans (b.symm.trans d))
    · exact a.symm.trans c
    · exact b.symm.trans d
    · exact b.symm.trans (d.trans (a.symm.trans c))
  have hidx := congrArg Fin.val (P.vertex_injective hv)
  change k.val - 1 = k.val + 1 at hidx
  omega

private theorem positiveRiver_splitVertex_cases {G : FiniteMultigraph} {r : ℕ}
    (v : Fin (G.vertexCount + r)) :
    (∃ u : G.Vertex, v = Fin.castAdd r u) ∨
      (∃ i : Fin r, v = Fin.natAdd G.vertexCount i) :=
  Fin.addCases (motive := fun v =>
    (∃ u : G.Vertex, v = Fin.castAdd r u) ∨
      (∃ i : Fin r, v = Fin.natAdd G.vertexCount i))
    (fun u => Or.inl ⟨u, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) v

/-- When restoring one copied root, no repeated vertex is created if the
unsplit copy of that root is not used later in the routing path. -/
theorem positiveRiver_project_split_path {G : FiniteMultigraph} {r : ℕ}
    (E : Finset G.Edge) (attach : Fin r ↪ E) (atSource : Fin r → Bool)
    (P : GraphPath (positiveRiver_strictSplit E attach atSource))
    (i : Fin r) (t : G.Vertex)
    (hstart : P.start = Fin.natAdd G.vertexCount i) (hfinish : P.finish = Fin.castAdd r t)
    (havoid : ∀ j : Fin (P.length + 1), j ≠ 0 → ∀ u : G.Vertex,
      P.vertex j = Fin.castAdd r u →
      u ≠ positiveRiver_unsplitVertex attach atSource (Fin.natAdd G.vertexCount i)) :
    ∃ Q : GraphPath G, ∃ h : Q.length = P.length,
      (∀ j : Fin (P.length + 1), Q.vertex (Fin.cast (congrArg (· + 1) h.symm) j) =
        positiveRiver_unsplitVertex attach atSource (P.vertex j)) ∧
      (∀ j : Fin P.length, Q.edge (Fin.cast h.symm j) = (positiveRiver_strictEdgeEquiv E (P.edge j)).val) ∧
      Q.start = positiveRiver_unsplitVertex attach atSource (Fin.natAdd G.vertexCount i) ∧
      Q.finish = t := by
  have hold (j : Fin (P.length + 1)) (hj : j ≠ 0) : ∃ u : G.Vertex,
      P.vertex j = Fin.castAdd r u := by
    rcases positiveRiver_splitVertex_cases (G := G) (r := r) (P.vertex j) with h | ⟨l,hl⟩
    · exact h
    · exfalso
      rcases positiveRiver_split_roots_only_endpoints E attach atSource P l j hl with h | h
      · exact hj (Fin.ext h)
      · have hEq : j = Fin.last P.length := Fin.ext h
        have hh : Fin.castAdd r t = Fin.natAdd G.vertexCount l := hfinish.symm.trans (by unfold GraphPath.finish; rwa [← hEq])
        have he := congrArg Fin.val hh
        simp only [Fin.val_castAdd, Fin.val_natAdd] at he
        have := t.isLt
        omega
  let f := fun j : Fin (P.length + 1) => positiveRiver_unsplitVertex attach atSource (P.vertex j)
  have hfinj : Function.Injective f := by
    intro j k hjk
    change positiveRiver_unsplitVertex attach atSource (P.vertex j) =
      positiveRiver_unsplitVertex attach atSource (P.vertex k) at hjk
    by_cases hj : j = 0
    · subst j
      by_contra hk
      obtain ⟨u,hu⟩ := hold k (Ne.symm hk)
      change P.vertex 0 = _ at hstart
      rw [hstart, hu, positiveRiver_unsplitVertex, Fin.addCases_left] at hjk
      exact havoid k (Ne.symm hk) u hu hjk.symm
    · by_cases hk : k = 0
      · subst k
        obtain ⟨u,hu⟩ := hold j hj
        change P.vertex 0 = _ at hstart
        have hpj : positiveRiver_unsplitVertex attach atSource (P.vertex j) = u := by
          rw [hu, positiveRiver_unsplitVertex, Fin.addCases_left]
          rfl
        rw [hstart, hpj] at hjk
        exact (havoid j hj u hu hjk).elim
      · obtain ⟨u,hu⟩ := hold j hj
        obtain ⟨v,hv⟩ := hold k hk
        rw [hu, hv, positiveRiver_unsplitVertex, Fin.addCases_left, Fin.addCases_left] at hjk
        change u = v at hjk
        apply P.vertex_injective
        rw [hu, hv, hjk]
  let Q : GraphPath G :=
    { length := P.length
      vertex := f
      edge := fun i => (positiveRiver_strictEdgeEquiv E (P.edge i)).val
      vertex_injective := hfinj
      incidence := fun j =>
        positiveRiver_split_incident_projects E attach atSource _ _ _ (P.incidence j) }
  refine ⟨Q, rfl, (fun _ => rfl), (fun _ => rfl), ?_, ?_⟩
  · exact congrArg (positiveRiver_unsplitVertex attach atSource) hstart
  · change positiveRiver_unsplitVertex attach atSource P.finish = t
    rw [hfinish, positiveRiver_unsplitVertex, Fin.addCases_left]
    rfl

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_split_root_incident_iff
#print axioms Q23.Repair.positiveRiver_split_incident_projects
#print axioms Q23.Repair.positiveRiver_split_roots_only_endpoints
#print axioms Q23.Repair.positiveRiver_project_split_path
