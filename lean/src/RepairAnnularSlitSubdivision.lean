import RepairAnnularSlitTransport
import RepairPositiveRiverSeparator

open Set
namespace Q23.Repair.AnnularSlit

/-- Interior vertices of an actual original segment, not of its compression. -/
def segmentInterior {G : FiniteMultigraph} (S : GraphPath G) : Set G.Vertex :=
  S.vertexSet \ {S.start,S.finish}

private theorem edge_endpoints {G : FiniteMultigraph} (P : GraphPath G)
    {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨j,rfl⟩ := he
  rcases P.incidence j with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact ⟨⟨j.castSucc,hs.symm⟩,⟨j.succ,ht.symm⟩⟩
  · exact ⟨⟨j.succ,hs.symm⟩,⟨j.castSucc,ht.symm⟩⟩

/-- For a path between core vertices, an internal visit to a strict
degree-two segment forces both original segment endpoints to be visited.
The local hypothesis only allows literal edges of that segment at its
interior, so ambient chords are not used in the argument. -/
theorem segment_interior_visit_forces_ends {G : FiniteMultigraph}
    (E : Set G.Edge) (S P : GraphPath G)
    (hlocal : ∀ e ∈ E, ∀ v ∈ segmentInterior S, G.IncidentAt e v → e ∈ S.edgeSet)
    (hP : P.edgeSet ⊆ E)
    (hs : P.start ∉ segmentInterior S) (ht : P.finish ∉ segmentInterior S)
    (hvisit : (P.vertexSet ∩ segmentInterior S).Nonempty) :
    S.start ∈ P.vertexSet ∧ S.finish ∈ P.vertexSet := by
  classical
  let F := Finset.univ.filter (fun i : Fin (P.length+1) => P.vertex i ∈ segmentInterior S)
  have hF : F.Nonempty := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hvisit
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let u := F.min' hF
  let v := F.max' hF
  have hu : P.vertex u ∈ segmentInterior S := (Finset.mem_filter.mp (F.min'_mem hF)).2
  have hv : P.vertex v ∈ segmentInterior S := (Finset.mem_filter.mp (F.max'_mem hF)).2
  have huv : u.val ≤ v.val := F.min'_le v (F.max'_mem hF)
  have hU : 0 < u.val := by
    by_contra! hh
    have he : u = 0 := Fin.ext (Nat.eq_zero_of_le_zero hh)
    apply hs
    change P.vertex 0 ∈ segmentInterior S
    rwa [← he]
  have hV : v.val < P.length := by
    by_contra! hh
    have he : v = Fin.last P.length := Fin.ext (by have := v.isLt; simp; omega)
    apply ht
    change P.vertex (Fin.last P.length) ∈ segmentInterior S
    rwa [← he]
  let i : Fin P.length := ⟨u.val-1,by have := u.isLt; omega⟩
  let j : Fin P.length := ⟨v.val,hV⟩
  have hi : i.succ = u := Fin.ext (by change u.val-1+1 = u.val; omega)
  have hj : j.castSucc = v := Fin.ext rfl
  have hp := P.incidence i
  have hq := P.incidence j
  rw [hi] at hp
  rw [hj] at hq
  have heP := hlocal (P.edge i) (hP ⟨i,rfl⟩) _ hu
    (hp.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
  have heQ := hlocal (P.edge j) (hP ⟨j,rfl⟩) _ hv
    (hq.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  have hprev : P.vertex i.castSucc ∈ S.vertexSet :=
    hp.elim (fun h => h.1 ▸ (edge_endpoints _ heP).1)
      (fun h => h.2 ▸ (edge_endpoints _ heP).2)
  have hnext : P.vertex j.succ ∈ S.vertexSet :=
    hq.elim (fun h => h.2 ▸ (edge_endpoints _ heQ).2)
      (fun h => h.1 ▸ (edge_endpoints _ heQ).1)
  have hpreOut : P.vertex i.castSucc ∉ segmentInterior S := by
    intro hh
    have h := F.min'_le i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    change u.val ≤ u.val-1 at h
    omega
  have hpostOut : P.vertex j.succ ∉ segmentInterior S := by
    intro hh
    have h := F.le_max' j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    change v.val+1 ≤ v.val at h
    omega
  have hpreEnd : P.vertex i.castSucc = S.start ∨ P.vertex i.castSucc = S.finish := by
    by_contra! h
    exact hpreOut ⟨hprev,fun hh => hh.elim h.1 h.2⟩
  have hpostEnd : P.vertex j.succ = S.start ∨ P.vertex j.succ = S.finish := by
    by_contra! h
    exact hpostOut ⟨hnext,fun hh => hh.elim h.1 h.2⟩
  have hne : P.vertex i.castSucc ≠ P.vertex j.succ := by
    intro he
    have hh := congrArg Fin.val (P.vertex_injective he)
    change u.val-1 = v.val+1 at hh
    omega
  rcases hpreEnd with h | h <;> rcases hpostEnd with h' | h'
  · exact (hne (h.trans h'.symm)).elim
  · exact ⟨⟨i.castSucc,h⟩,⟨j.succ,h'⟩⟩
  · exact ⟨⟨j.succ,h'⟩,⟨i.castSucc,h⟩⟩
  · exact (hne (h.trans h'.symm)).elim

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.segment_interior_visit_forces_ends

namespace Q23.Repair.AnnularSlit

/-- A strict subdivision of a canonical slit grid. Rows may have arbitrary
positive numbers of original edges between adjacent contact columns, and
vertical rails may likewise be subdivided. No compression of a route or
route pairing is an input field. -/
structure SlitSubdivision (G : FiniteMultigraph) (m s h k : ℕ) where
  core : SlitVertex m s h k ↪ G.Vertex
  Segment : Type
  first : Segment → SlitVertex m s h k
  last : Segment → SlitVertex m s h k
  adjacency : ∀ j, cylinderAdjacent (first j).val (last j).val
  path : Segment → GraphPath G
  starts : ∀ j, (path j).start = core (first j)
  finishes : ∀ j, (path j).finish = core (last j)
  interior_not_core : ∀ j u, core u ∉ segmentInterior (path j)
  interiors_disjoint : ∀ j j', j ≠ j' →
    Disjoint (segmentInterior (path j)) (segmentInterior (path j'))

namespace SlitSubdivision
variable {G : FiniteMultigraph} {m s h k : ℕ} (B : SlitSubdivision G m s h k)

/-- No unsupported edge other than those of the actual segment paths. -/
def strictEdges : Set G.Edge := ⋃ j, (B.path j).edgeSet

private theorem starts_or_finishes {j : B.Segment} {v : G.Vertex}
    (hv : v ∈ (B.path j).vertexSet) (hn : v ∉ segmentInterior (B.path j)) :
    v = B.core (B.first j) ∨ v = B.core (B.last j) := by
  by_contra! he
  exact hn ⟨hv,fun h => h.elim (fun e => he.1 (e.trans (B.starts j)))
    (fun e => he.2 (e.trans (B.finishes j)))⟩

private theorem interior_not_other_segment {j l : B.Segment} {v : G.Vertex}
    (hjl : j ≠ l) (hj : v ∈ segmentInterior (B.path j)) :
    v ∉ (B.path l).vertexSet := by
  intro hl
  have hno : v ∉ segmentInterior (B.path l) :=
    fun h => Set.disjoint_left.mp (B.interiors_disjoint j l hjl) hj h
  rcases B.starts_or_finishes hl hno with h | h
  · exact B.interior_not_core j (B.first l) (h ▸ hj)
  · exact B.interior_not_core j (B.last l) (h ▸ hj)

theorem interior_local {j : B.Segment} (e : G.Edge) (he : e ∈ B.strictEdges)
    (v : G.Vertex) (hv : v ∈ segmentInterior (B.path j))
    (hi : G.IncidentAt e v) : e ∈ (B.path j).edgeSet := by
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp he
  have he' := edge_endpoints (B.path l) hl
  have hvl : v ∈ (B.path l).vertexSet := hi.elim (fun e => e ▸ he'.1) (fun e => e ▸ he'.2)
  by_cases h : j = l
  · exact h.symm ▸ hl
  · exact (B.interior_not_other_segment h hv hvl).elim

/-- Interior subdivision vertices are assigned to the first endpoint
of their actual segment. This is a relation on supported vertices only. -/
def projects (v : G.Vertex) (u : SlitVertex m s h k) : Prop :=
  B.core u = v ∨ ∃ j, v ∈ segmentInterior (B.path j) ∧ u = B.first j

private theorem projects_core_iff (u v : SlitVertex m s h k) :
    B.projects (B.core u) v ↔ v = u := by
  constructor
  · rintro (h | ⟨j,h,_⟩)
    · exact B.core.injective h
    · exact (B.interior_not_core j u h).elim
  · intro h
    subst v
    exact Or.inl rfl

private theorem projects_of_segment {j : B.Segment} {v : G.Vertex} (hv : v ∈ (B.path j).vertexSet) :
    ∃ u, B.projects v u := by
  by_cases hh : v ∈ segmentInterior (B.path j)
  · exact ⟨B.first j,Or.inr ⟨j,hh,rfl⟩⟩
  · rcases B.starts_or_finishes hv hh with h | h
    · exact ⟨B.first j,Or.inl h.symm⟩
    · exact ⟨B.last j,Or.inl h.symm⟩

private theorem projects_to_segment_end {j : B.Segment} {v : G.Vertex} {u : SlitVertex m s h k}
    (hv : v ∈ (B.path j).vertexSet) (hp : B.projects v u) :
    u = B.first j ∨ u = B.last j := by
  rcases hp with h | ⟨l,hl,he⟩
  · have hn : v ∉ segmentInterior (B.path j) := fun e => B.interior_not_core j u (h.symm ▸ e)
    rcases B.starts_or_finishes hv hn with he | he
    · exact Or.inl (B.core.injective (h.trans he))
    · exact Or.inr (B.core.injective (h.trans he))
  · by_cases hl' : l = j
    · exact Or.inl (he.trans (congrArg B.first hl'))
    · exact (B.interior_not_other_segment hl' hl hv).elim

private theorem projects_edge (hs : 2 ≤ s) {e : G.Edge} {u v : G.Vertex} (he : e ∈ B.strictEdges)
    (hi : G.Incident e u v) {x y : SlitVertex m s h k}
    (hx : B.projects u x) (hy : B.projects v y) :
    x = y ∨ (slitGraph h k hs).Adj x y := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
  have hend := edge_endpoints (B.path j) hj
  have ha : u ∈ (B.path j).vertexSet := hi.elim (fun h => h.1 ▸ hend.1) (fun h => h.2 ▸ hend.2)
  have hb : v ∈ (B.path j).vertexSet := hi.elim (fun h => h.2 ▸ hend.2) (fun h => h.1 ▸ hend.1)
  rcases B.projects_to_segment_end ha hx with he | he <;>
    rcases B.projects_to_segment_end hb hy with he' | he'
  · exact Or.inl (he.trans he'.symm)
  · rw [he,he']
    exact Or.inr (B.adjacency j)
  · rw [he,he']
    have hadj : (slitGraph h k hs).Adj (B.first j) (B.last j) := B.adjacency j
    exact Or.inr hadj.symm
  · exact Or.inl (he.trans he'.symm)

private theorem core_visited_of_projection (P : GraphPath G) (hP : P.edgeSet ⊆ B.strictEdges)
    {a b : SlitVertex m s h k} (ha : P.start = B.core a) (hb : P.finish = B.core b)
    {v : G.Vertex} (hv : v ∈ P.vertexSet) {u : SlitVertex m s h k} (hu : B.projects v u) :
    B.core u ∈ P.vertexSet := by
  rcases hu with e | ⟨j,hj,he⟩
  · exact e.symm ▸ hv
  · have hh := segment_interior_visit_forces_ends B.strictEdges (B.path j) P
      (fun e he x hx hi => B.interior_local e he x hx hi) hP
      (ha.symm ▸ B.interior_not_core j a) (hb.symm ▸ B.interior_not_core j b)
      ⟨v,hv,hj⟩
    exact (he.trans rfl).symm ▸ ((B.starts j) ▸ hh.1)

/-- Compress an original path in the strict subdivided slit graph. Every
canonical vertex used by the resulting walk is an ORIGINAL core vertex
actually used by the finite path. Hence compressing cannot merge two
disjoint paths, even along rows with many subdividing vertices. -/
theorem project_actual_path (hs : 2 ≤ s) (P : GraphPath G)
    {a b : SlitVertex m s h k} (ha : P.start = B.core a) (hb : P.finish = B.core b)
    (hP : P.edgeSet ⊆ B.strictEdges) :
    ∃ W : (slitGraph h k hs).Walk a b, ∀ z ∈ W.support, B.core z ∈ P.vertexSet := by
  classical
  have hLabel (i : Fin (P.length+1)) : ∃ u, B.projects (P.vertex i) u := by
    by_cases hi : i = 0
    · subst i
      exact ⟨a,Or.inl ha.symm⟩
    · let l : Fin P.length := ⟨i.val-1,by have := i.isLt; omega⟩
      have he : l.succ = i := Fin.ext (by
        have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
        change i.val-1+1 = i.val
        omega)
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hP ⟨l,rfl⟩)
      have h := P.incidence l
      rw [he] at h
      have hh := edge_endpoints (B.path j) hj
      exact B.projects_of_segment (h.elim (fun h => h.2 ▸ hh.2) (fun h => h.1 ▸ hh.1))
  choose v hv using hLabel
  have hVisited (i) : B.core (v i) ∈ P.vertexSet :=
    B.core_visited_of_projection P hP ha hb ⟨i,rfl⟩ (hv i)
  have h₀ : v 0 = a :=
    (B.projects_core_iff a (v 0)).mp (ha ▸ hv 0)
  have h₁ : v (Fin.last P.length) = b :=
    (B.projects_core_iff b _).mp (hb ▸ hv (Fin.last P.length))
  have hh (i : Fin (P.length+1)) :
      ∃ W : (slitGraph h k hs).Walk (v 0) (v i), ∀ z ∈ W.support, B.core z ∈ P.vertexSet := by
    induction i using Fin.induction with
    | zero =>
      exact ⟨.nil,fun z hz => (show z = v 0 by simpa using hz).symm ▸ hVisited 0⟩
    | succ i ih =>
      obtain ⟨W,hW⟩ := ih
      rcases B.projects_edge hs (hP ⟨i,rfl⟩) (P.incidence i) (hv i.castSucc) (hv i.succ) with h | h
      · exact ⟨W.copy rfl h,fun z hz => hW z (by simpa only [SimpleGraph.Walk.support_copy] using hz)⟩
      · refine ⟨W.append (.cons h .nil),?_⟩
        intro z hz
        rcases (SimpleGraph.Walk.mem_support_append_iff W (.cons h .nil)).mp hz with hz | hz
        · exact hW z hz
        · change z ∈ [v i.castSucc,v i.succ] at hz
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          exact hz.elim (fun he => he.symm ▸ hVisited i.castSucc) (fun he => he.symm ▸ hVisited i.succ)
  obtain ⟨W,hW⟩ := hh (Fin.last P.length)
  exact ⟨W.copy h₀ h₁,fun z hz => hW z (by simpa only [SimpleGraph.Walk.support_copy] using hz)⟩

/-- Exact pairing for Menger paths on the genuine subdivided slit graph,
with no arbitrary adjacency or projected disjointness left as assumptions.
Only the faithful subdivision certificate and the boundary orders are
needed beyond the actual original paths. -/
theorem subdivision_forces_pairing (hs : 2 ≤ s) (K : Fin s) (hk : K.val = k)
    (hh₀ : 0 < h) (hh₁ : h < m-1) {n : ℕ}
    (a b : Fin n → SlitVertex m s h k) (out : Fin n ≃ Fin n)
    (P : Fin n → GraphPath G)
    (hP : ∀ i, (P i).start = B.core (a i) ∧ (P i).finish = B.core (b (out i)) ∧
      (P i).edgeSet ⊆ B.strictEdges)
    (hA : ∀ i, (a i).val.1.val = 0) (hB : ∀ i, (b i).val.1.val = m-1)
    (hAo : StrictMono (fun i => (a i).val.2.val))
    (hBo : StrictMono (fun i => cycleForwardDistance s K (b i).val.2))
    (hD : ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) :
    ∀ i, out i = i := by
  subst k
  choose W hW using fun i => B.project_actual_path hs (P i) (hP i).1 (hP i).2.1 (hP i).2.2
  apply slit_forces_prescribed_finite_pairing hs K hh₀ hh₁ a b out W hA hB hAo hBo
  intro i j hij
  exact Set.disjoint_left.mpr (fun z h₁ h₂ => Set.disjoint_left.mp (hD i j hij)
    (hW i z h₁) (hW j z h₂))

end SlitSubdivision
end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.SlitSubdivision.project_actual_path
#print axioms Q23.Repair.AnnularSlit.SlitSubdivision.subdivision_forces_pairing

namespace Q23.Repair.AnnularSlit

/-- Before deleting the pin: genuine segments with canonical endpoint labels.
Every segment may contain more than one original edge. -/
structure CylinderSubdivision (G : FiniteMultigraph) (m s : ℕ) where
  core : Fin m × Fin s ↪ G.Vertex
  Segment : Type
  first : Segment → Fin m × Fin s
  last : Segment → Fin m × Fin s
  adjacency : ∀ j, cylinderAdjacent (first j) (last j)
  path : Segment → GraphPath G
  starts : ∀ j, (path j).start = core (first j)
  finishes : ∀ j, (path j).finish = core (last j)
  interior_not_core : ∀ j u, core u ∉ segmentInterior (path j)
  interiors_disjoint : ∀ j j', j ≠ j' →
    Disjoint (segmentInterior (path j)) (segmentInterior (path j'))

namespace CylinderSubdivision
variable {G : FiniteMultigraph} {m s : ℕ} (B : CylinderSubdivision G m s)

def strictEdges : Set G.Edge := ⋃ j, (B.path j).edgeSet

/-- Remove precisely the segments whose original core endpoints fail the
canonical slit survivor test. The actual original subpaths are unchanged. -/
def toSlit (h k : ℕ) : SlitSubdivision G m s h k where
  core := (Function.Embedding.subtype _).trans B.core
  Segment := {j : B.Segment // survives h k (B.first j) ∧ survives h k (B.last j)}
  first := fun j => ⟨B.first j.val,j.property.1⟩
  last := fun j => ⟨B.last j.val,j.property.2⟩
  adjacency := fun j => B.adjacency j.val
  path := fun j => B.path j.val
  starts := fun j => B.starts j.val
  finishes := fun j => B.finishes j.val
  interior_not_core := fun j u => B.interior_not_core j.val u.val
  interiors_disjoint := fun j j' hne =>
    B.interiors_disjoint j.val j'.val (fun he => hne (Subtype.ext he))

private theorem edge_ne_loop (P : GraphPath G) {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ≠ G.dst e := by
  obtain ⟨i,rfl⟩ := he
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have he := congrArg Fin.val h
    simp at he
  rcases P.incidence i with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact fun he => hne (P.vertex_injective (ha.symm.trans (he.trans hb)))
  · exact fun he => hne (P.vertex_injective (hb.symm.trans (he.symm.trans ha)))

/-- If a route in the original subdivision avoids all deleted core
vertices, then it uses only segments retained by the canonical slit.
This holds for nontrivial subdivided rows and rails. -/
theorem route_in_slit {h k : ℕ} (P : GraphPath G)
    {a b : Fin m × Fin s} (ha : P.start = B.core a) (hb : P.finish = B.core b)
    (hP : P.edgeSet ⊆ B.strictEdges)
    (hSafe : ∀ v, B.core v ∈ P.vertexSet → survives h k v) :
    P.edgeSet ⊆ (B.toSlit h k).strictEdges := by
  have loc (j : B.Segment) (e : G.Edge) (he : e ∈ B.strictEdges)
      (v : G.Vertex) (hv : v ∈ segmentInterior (B.path j))
      (hi : G.IncidentAt e v) : e ∈ (B.path j).edgeSet := by
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp he
    have hh := edge_endpoints _ hl
    have hv' : v ∈ (B.path l).vertexSet := hi.elim (fun e => e ▸ hh.1) (fun e => e ▸ hh.2)
    by_cases hjl : j = l
    · exact hjl.symm ▸ hl
    · have hn : v ∉ segmentInterior (B.path l) :=
        fun h => Set.disjoint_left.mp (B.interiors_disjoint j l hjl) hv h
      have he : v = (B.path l).start ∨ v = (B.path l).finish := by
        by_contra! he
        exact hn ⟨hv',fun h => h.elim he.1 he.2⟩
      exfalso
      exact he.elim
        (fun e => B.interior_not_core j (B.first l) ((e.trans (B.starts l)) ▸ hv))
        (fun e => B.interior_not_core j (B.last l) ((e.trans (B.finishes l)) ▸ hv))
  intro e he
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hP he)
  have hFromVisit (hv : (P.vertexSet ∩ segmentInterior (B.path j)).Nonempty) :
      (B.path j).start ∈ P.vertexSet ∧ (B.path j).finish ∈ P.vertexSet :=
    segment_interior_visit_forces_ends B.strictEdges (B.path j) P (loc j) hP
      (ha.symm ▸ B.interior_not_core j a) (hb.symm ▸ B.interior_not_core j b) hv
  have hEnds : (B.path j).start ∈ P.vertexSet ∧ (B.path j).finish ∈ P.vertexSet := by
    have h₁ := edge_endpoints _ hj
    have h₂ := edge_endpoints _ he
    by_cases hsrc : G.src e ∈ segmentInterior (B.path j)
    · exact hFromVisit ⟨_,h₂.1,hsrc⟩
    · by_cases hdst : G.dst e ∈ segmentInterior (B.path j)
      · exact hFromVisit ⟨_,h₂.2,hdst⟩
      · have hx : G.src e = (B.path j).start ∨ G.src e = (B.path j).finish := by
          by_contra! h
          exact hsrc ⟨h₁.1,fun hh => hh.elim h.1 h.2⟩
        have hy : G.dst e = (B.path j).start ∨ G.dst e = (B.path j).finish := by
          by_contra! h
          exact hdst ⟨h₁.2,fun hh => hh.elim h.1 h.2⟩
        have hne := edge_ne_loop _ hj
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hne (hx.trans hy.symm)).elim
        · exact ⟨hx ▸ h₂.1,hy ▸ h₂.2⟩
        · exact ⟨hy ▸ h₂.2,hx ▸ h₂.1⟩
        · exact (hne (hx.trans hy.symm)).elim
  refine Set.mem_iUnion.mpr ⟨⟨j,hSafe _ ((B.starts j) ▸ hEnds.1),
    hSafe _ ((B.finishes j) ▸ hEnds.2)⟩,hj⟩

/-- The no-crossing conclusion for original Menger paths in the actual
subdivision before the slit. Exact deletion coverage of the chosen pin
suffices; there is no assumption on how the routes use the remaining rows. -/
theorem pin_forces_pairing (hs : 2 ≤ s) (k : Fin s) (h : ℕ)
    (hh₀ : 0 < h) (hh₁ : h < m-1) {n : ℕ}
    (pin : GraphPath G)
    (hKilled : ∀ w, ¬survives h k.val w → B.core w ∈ pin.vertexSet)
    (a b : Fin n → Fin m × Fin s) (out : Fin n ≃ Fin n)
    (P : Fin n → GraphPath G)
    (hP : ∀ i, (P i).start = B.core (a i) ∧ (P i).finish = B.core (b (out i)) ∧
      (P i).edgeSet ⊆ B.strictEdges ∧ Disjoint (P i).vertexSet pin.vertexSet)
    (hA : ∀ i, (a i).1.val = 0) (hB : ∀ i, (b i).1.val = m-1)
    (hAo : StrictMono (fun i => (a i).2.val))
    (hBo : StrictMono (fun i => cycleForwardDistance s k (b i).2))
    (hD : ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) :
    ∀ i, out i = i := by
  classical
  have hSafe (i) (w : Fin m × Fin s) (hw : B.core w ∈ (P i).vertexSet) :
      survives h k.val w := by
    by_contra hn
    exact Set.disjoint_left.mp (hP i).2.2.2 hw (hKilled w hn)
  let a' (i) : SlitVertex m s h k.val :=
    ⟨a i,hSafe i _ ((hP i).1 ▸ ⟨0,rfl⟩)⟩
  have hSafeB (j : Fin n) : survives h k.val (b j) := by
    let i := out.symm j
    have he := (hP i).2.1.trans (congrArg (fun k => B.core (b k)) (out.apply_symm_apply j))
    exact hSafe i _ (he ▸ ⟨Fin.last _,rfl⟩)
  let b' (i) : SlitVertex m s h k.val := ⟨b i,hSafeB i⟩
  apply (B.toSlit h k.val).subdivision_forces_pairing hs k rfl hh₀ hh₁ a' b' out P _ hA hB hAo hBo hD
  intro i
  exact ⟨(hP i).1,(hP i).2.1,B.route_in_slit (P i) (hP i).1 (hP i).2.1 (hP i).2.2.1 (hSafe i)⟩

end CylinderSubdivision
end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.CylinderSubdivision.route_in_slit
#print axioms Q23.Repair.AnnularSlit.CylinderSubdivision.pin_forces_pairing
