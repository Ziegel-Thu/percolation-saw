import RepairCombingCutCotreeBags

open Set
namespace Q23.Repair

local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))
local instance (G : FiniteMultigraph) : Fintype G.Vertex :=
  inferInstanceAs (Fintype (Fin G.vertexCount))

/-- A star-shaped branch assignment. A subdividing midpoint can be
assigned to either original endpoint along its edge, while auxiliary
face and cap centers can be uncharged. -/
structure StarBagProjection (H G : FiniteMultigraph) where
  owner : G.Vertex → Option H.Vertex
  center : H.Vertex → G.Vertex
  owns_center : ∀ v, owner (center v) = some v
  owns_spoke : ∀ {v x}, owner x = some v →
    x = center v ∨ ∃ e : G.Edge, G.Incident e (center v) x
  links : ∀ e : H.Edge, ∃ f : G.Edge,
    (owner (G.src f) = some (H.src e) ∧ owner (G.dst f) = some (H.dst e)) ∨
    (owner (G.dst f) = some (H.src e) ∧ owner (G.src f) = some (H.dst e))

namespace StarBagProjection
variable {G H : FiniteMultigraph} (P : StarBagProjection H G)

noncomputable def project (W : Finset G.Vertex) : Finset H.Vertex := by
  classical exact Finset.univ.filter (fun v => ∃ x ∈ W, P.owner x = some v)

theorem mem_project {W : Finset G.Vertex} {v : H.Vertex} :
    v ∈ P.project W ↔ ∃ x ∈ W, P.owner x = some v := by
  classical simp [project]

theorem project_union (U W : Finset G.Vertex) :
    P.project (U ∪ W) = P.project U ∪ P.project W := by
  ext v
  simp only [mem_project,Finset.mem_union]
  constructor
  · rintro ⟨x,h | h,eq⟩
    · exact Or.inl ⟨x,h,eq⟩
    · exact Or.inr ⟨x,h,eq⟩
  · rintro (⟨x,h,eq⟩ | ⟨x,h,eq⟩)
    · exact ⟨x,Or.inl h,eq⟩
    · exact ⟨x,Or.inr h,eq⟩

private theorem AnnularSectionBags.trace_union_star
    {J : Type*} [PartialOrder J] {k : ℕ}
    (D : AnnularSectionBags G k J) (u : G.Vertex) (W : Finset G.Vertex)
    (spokes : ∀ v ∈ W, v = u ∨ ∃ e : G.Edge, G.Incident e u v) :
    RootedBagSubtree (D.trace (↑(insert u W) : Set G.Vertex)) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    have eq : D.trace (↑(insert u (∅ : Finset G.Vertex))) = {j | u ∈ D.bags j} := by
      ext j
      simp [AnnularSectionBags.trace]
    rw [eq]
    exact D.vertex_support u
  | @insert v W hn ih =>
    have eq : (↑(insert u (insert v W)) : Set G.Vertex) =
        (↑(insert u W) : Set G.Vertex) ∪ {v} := by
      ext x
      simp only [Finset.mem_coe,Finset.mem_insert,Set.mem_union,Set.mem_singleton_iff]
      tauto
    rw [eq,D.trace_union]
    have hW := ih (fun v hv => spokes v (Finset.mem_insert_of_mem hv))
    have single : D.trace {v} = {j | v ∈ D.bags j} := by
      ext j
      simp [AnnularSectionBags.trace]
    rw [single]
    apply hW.union_of_inter D.ancestors (D.vertex_support v)
    have exist : ∃ j, u ∈ D.bags j ∧ v ∈ D.bags j := by
      rcases spokes v (Finset.mem_insert_self _ _) with h|⟨e,h⟩
      · subst v
        obtain ⟨j,hj,_,_⟩ := D.vertex_support u
        exact ⟨j,hj,hj⟩
      · obtain ⟨j,hs,ht⟩ := D.edge_support e
        rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
        · exact ⟨j,ha ▸ hs,hb ▸ ht⟩
        · exact ⟨j,hb ▸ ht,ha ▸ hs⟩
    obtain ⟨j,hu,hv⟩ := exist
    exact ⟨j,⟨u,Finset.mem_insert_self _ _,hu⟩,hv⟩

/-- The running-intersection proof and exact edge coverage survive
contracting each assigned star and discarding all unassigned nodes.
The smaller capacity can be checked on the *projected* bags. -/
noncomputable def projectBags
    {J : Type*} [PartialOrder J] {cap : ℕ} (D : AnnularSectionBags G cap J) (k : ℕ)
    (bounded : ∀ j, (P.project (D.bags j)).card ≤ k) :
    AnnularSectionBags H k J where
  depth := D.depth
  depth_strict := D.depth_strict
  ancestors := D.ancestors
  bags := fun j => P.project (D.bags j)
  capacity := bounded
  vertex_support := fun v => by
    classical
    let W : Finset G.Vertex := Finset.univ.filter (fun x => P.owner x = some v)
    have same : {j | v ∈ P.project (D.bags j)} = D.trace (↑(insert (P.center v) W) : Set G.Vertex) := by
      ext j
      change (v ∈ P.project (D.bags j)) ↔ j ∈ D.trace _
      rw [P.mem_project]
      constructor
      · rintro ⟨x,hx,own⟩
        exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,own⟩),hx⟩
      · rintro ⟨x,hx,b⟩
        rcases Finset.mem_insert.mp hx with eq|hx
        · subst x
          exact ⟨_,b,P.owns_center v⟩
        · exact ⟨x,b,(Finset.mem_filter.mp hx).2⟩
    rw [same]
    exact AnnularSectionBags.trace_union_star D (P.center v) W
      (fun x hx => P.owns_spoke (Finset.mem_filter.mp hx).2)
  edge_support := fun e => by
    obtain ⟨f,h⟩ := P.links e
    obtain ⟨j,hj,hj'⟩ := D.edge_support f
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨j,P.mem_project.mpr ⟨_,hj,h1⟩,P.mem_project.mpr ⟨_,hj',h2⟩⟩
    · exact ⟨j,P.mem_project.mpr ⟨_,hj',h1⟩,P.mem_project.mpr ⟨_,hj,h2⟩⟩

/-- A projected chain can be shorter after midpoint ownership and
deleting face centers. It is the projected size, not the number of
auxiliary nodes in the constructed forest, that controls the bags. -/
noncomputable def projectTwoForestBags
    {J : Type*} [PartialOrder J] {D L : ℕ} (X : TwoForestFaceBags G J D L)
    (D' L' cap : ℕ) (bound : 5*D'+L' ≤ cap)
    (chainBound : ∀ v, (P.project (X.chain v)).card ≤ D')
    (seamBound : (P.project X.seam).card ≤ L') :
    AnnularSectionBags H cap J := by
  let raw := X.toBags (5*D+L) le_rfl
  apply P.projectBags raw cap
  intro j
  change (P.project (X.bag j)).card ≤ cap
  let C (v : G.Vertex) := P.project (X.chain v)
  have eq : P.project (X.bag j) =
      ((C (X.face j 0) ∪ C (X.face j 1)) ∪ C (X.face j 2)) ∪
        ((C X.joinLeft ∪ C X.joinRight) ∪ P.project X.seam) := by
    ext x
    simp only [TwoForestFaceBags.bag,TwoForestFaceBags.localBag,TwoForestFaceBags.fixed,
      C,P.mem_project,Finset.mem_union]
    simp only [or_and_right,exists_or]
  rw [eq]
  have h01 := Finset.card_union_le (C (X.face j 0)) (C (X.face j 1))
  have h012 := Finset.card_union_le (C (X.face j 0) ∪ C (X.face j 1)) (C (X.face j 2))
  have hJoin := Finset.card_union_le (C X.joinLeft) (C X.joinRight)
  have hGlue := Finset.card_union_le (C X.joinLeft ∪ C X.joinRight) (P.project X.seam)
  have hAll := Finset.card_union_le
    ((C (X.face j 0) ∪ C (X.face j 1)) ∪ C (X.face j 2))
    ((C X.joinLeft ∪ C X.joinRight) ∪ P.project X.seam)
  have t0 : (C (X.face j 0)).card ≤ D' := chainBound (X.face j 0)
  have t1 : (C (X.face j 1)).card ≤ D' := chainBound (X.face j 1)
  have t2 : (C (X.face j 2)).card ≤ D' := chainBound (X.face j 2)
  have ta : (C X.joinLeft).card ≤ D' := chainBound X.joinLeft
  have tb : (C X.joinRight).card ≤ D' := chainBound X.joinRight
  change (((C (X.face j 0) ∪ C (X.face j 1)) ∪ C (X.face j 2)) ∪
    ((C X.joinLeft ∪ C X.joinRight) ∪ P.project X.seam)).card ≤ cap
  omega

end StarBagProjection
end Q23.Repair
#print axioms Q23.Repair.StarBagProjection.projectBags
#print axioms Q23.Repair.StarBagProjection.projectTwoForestBags
