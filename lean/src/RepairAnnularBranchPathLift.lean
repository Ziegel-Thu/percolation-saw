import RepairCombingSwitchData
import RepairPositiveRiverMenger

open Set
namespace Q23.Repair.CombingSwitch
variable {G H : FiniteMultigraph} (M : PathExpansion G H)

def PathExpansion.pathVertices (Q : GraphPath H) : Set G.Vertex :=
  (⋃ x ∈ Q.vertexSet, (M.branchPath x).vertexSet) ∪
    ⋃ f ∈ Q.edgeSet, (M.route f).vertexSet

def PathExpansion.pathEdges (Q : GraphPath H) : Set G.Edge :=
  (⋃ x ∈ Q.vertexSet, (M.branchPath x).edgeSet) ∪
    ⋃ f ∈ Q.edgeSet, (M.route f).edgeSet

private theorem in_branchV {Q : GraphPath H} {x : H.Vertex} {a : G.Vertex}
    (hx : x ∈ Q.vertexSet) (ha : a ∈ (M.branchPath x).vertexSet) :
    a ∈ M.pathVertices Q := Or.inl (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,ha⟩⟩)

private theorem in_branchE {Q : GraphPath H} {x : H.Vertex} {a : G.Edge}
    (hx : x ∈ Q.vertexSet) (ha : a ∈ (M.branchPath x).edgeSet) :
    a ∈ M.pathEdges Q := Or.inl (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,ha⟩⟩)

private theorem in_routeE {Q : GraphPath H} {f : H.Edge} {a : G.Edge}
    (hf : f ∈ Q.edgeSet) (ha : a ∈ (M.route f).edgeSet) :
    a ∈ M.pathEdges Q := Or.inr (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,ha⟩⟩)

private theorem edges_endpoints {K : FiniteMultigraph} {P : GraphPath K} {e : K.Edge}
    (h : e ∈ P.edgeSet) : K.src e ∈ P.vertexSet ∧ K.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := h
  rcases P.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨⟨i.castSucc,h1.symm⟩,⟨i.succ,h2.symm⟩⟩
  · exact ⟨⟨i.succ,h1.symm⟩,⟨i.castSucc,h2.symm⟩⟩

private theorem reach_on_path (P : GraphPath G) (E : Set G.Edge)
    (hE : P.edgeSet ⊆ E) {a b : G.Vertex} (ha : a ∈ P.vertexSet) (hb : b ∈ P.vertexSet) :
    positiveRiver_reachable E ∅ a b := by
  have h (i : Fin (P.length+1)) : positiveRiver_reachable E ∅ P.start (P.vertex i) := by
    induction i using Fin.induction with
    | zero => exact Relation.EqvGen.refl _
    | succ i ih =>
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _
        ⟨P.edge i,hE ⟨i,rfl⟩,P.incidence i,Finset.notMem_empty _,Finset.notMem_empty _⟩)
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h i)) (h j)

private theorem reach_get_path {E : Set G.Edge} {a b : G.Vertex}
    (h : positiveRiver_reachable E ∅ a b) :
    ∃ P : GraphPath G, P.start = a ∧ P.finish = b ∧ P.edgeSet ⊆ E := by
  let x : Fin 1 ↪ G.Vertex := ⟨fun _ => a,fun i j _ => Subsingleton.elim i j⟩
  let y : Fin 1 ↪ G.Vertex := ⟨fun _ => b,fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨out,P,hP,_⟩ := positiveRiver_finite_menger E x y (by
    intro Z hz
    obtain rfl : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨0,0,Finset.notMem_empty _,Finset.notMem_empty _,h⟩)
  exact ⟨P 0,hP 0⟩

/-- Lift a quotient path with prescribed original endpoint vertices,
using only its own branch paths and its own exact routes. The proof
constructs reachability by traversing those pieces, then removes loops. -/
theorem PathExpansion.simple_path_lift (Q : GraphPath H) {a b : G.Vertex}
    (ha : a ∈ (M.branchPath Q.start).vertexSet)
    (hb : b ∈ (M.branchPath Q.finish).vertexSet) :
    ∃ P : GraphPath G, P.start = a ∧ P.finish = b ∧
      P.edgeSet ⊆ M.pathEdges Q ∧ P.vertexSet ⊆ M.pathVertices Q := by
  have step (i : Fin Q.length) :
      ∃ x y, x ∈ (M.branchPath (Q.vertex i.castSucc)).vertexSet ∧
        y ∈ (M.branchPath (Q.vertex i.succ)).vertexSet ∧
        positiveRiver_reachable (M.pathEdges Q) ∅ x y := by
    let p := M.route (Q.edge i)
    have hreach : positiveRiver_reachable (M.pathEdges Q) ∅ p.start p.finish :=
      reach_on_path p _ (fun _ h => in_routeE M (Q := Q) ⟨i,rfl⟩ h) ⟨0,rfl⟩ ⟨Fin.last _,rfl⟩
    have hk := M.route_incidence (Q.edge i)
    change ((p.start ∈ (M.branchPath (H.src (Q.edge i))).vertexSet ∧
        p.finish ∈ (M.branchPath (H.dst (Q.edge i))).vertexSet) ∨ _) at hk
    rcases Q.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] at hk <;>
      rcases hk with hk | hk
    · exact ⟨p.start,p.finish,hk.1,hk.2,hreach⟩
    · exact ⟨p.finish,p.start,hk.2,hk.1,Relation.EqvGen.symm _ _ hreach⟩
    · exact ⟨p.finish,p.start,hk.2,hk.1,Relation.EqvGen.symm _ _ hreach⟩
    · exact ⟨p.start,p.finish,hk.1,hk.2,hreach⟩
  have all (i : Fin (Q.length+1)) (x : G.Vertex)
      (hx : x ∈ (M.branchPath (Q.vertex i)).vertexSet) :
      positiveRiver_reachable (M.pathEdges Q) ∅ a x := by
    revert x
    induction i using Fin.induction with
    | zero =>
      intro x hx
      exact reach_on_path _ _ (fun _ h => in_branchE M (Q := Q) ⟨0,rfl⟩ h) ha hx
    | succ i ih =>
      intro x hx
      obtain ⟨u,v,hu,hv,hreach⟩ := step i
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (ih _ hu) hreach)
        (reach_on_path _ _ (fun _ h => in_branchE M (Q := Q) ⟨i.succ,rfl⟩ h) hv hx)
  obtain ⟨P,hs,ht,he⟩ := reach_get_path (all (Fin.last Q.length) b hb)
  have ends (e : G.Edge) (h : e ∈ M.pathEdges Q) :
      G.src e ∈ M.pathVertices Q ∧ G.dst e ∈ M.pathVertices Q := by
    rcases h with h | h
    · obtain ⟨v,hv⟩ := mem_iUnion.mp h
      obtain ⟨hv',hev⟩ := mem_iUnion.mp hv
      exact ⟨in_branchV M hv' (edges_endpoints hev).1,in_branchV M hv' (edges_endpoints hev).2⟩
    · obtain ⟨f,hf⟩ := mem_iUnion.mp h
      obtain ⟨hf',hef⟩ := mem_iUnion.mp hf
      exact ⟨Or.inr (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf',(edges_endpoints hef).1⟩⟩),
        Or.inr (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf',(edges_endpoints hef).2⟩⟩)⟩
  refine ⟨P,hs,ht,he,?_⟩
  rintro v ⟨i,rfl⟩
  induction i using Fin.induction with
  | zero =>
    change P.start ∈ M.pathVertices Q
    rw [hs]
    exact in_branchV M (show Q.start ∈ Q.vertexSet from ⟨0,rfl⟩) ha
  | succ i _ =>
    have hh := ends (P.edge i) (he ⟨i,rfl⟩)
    rcases P.incidence i with h | h
    · exact h.2 ▸ hh.2
    · exact h.1 ▸ hh.1

private theorem path_support_cases {Q : GraphPath H} {a : G.Vertex}
    (ha : a ∈ M.pathVertices Q) :
    (∃ x ∈ Q.vertexSet, a ∈ (M.branchPath x).vertexSet) ∨
    ∃ f ∈ Q.edgeSet, ∃ j : Fin ((M.route f).length+1),
      0 < j.val ∧ j.val < (M.route f).length ∧ (M.route f).vertex j = a := by
  rcases ha with h | h
  · obtain ⟨x,hx⟩ := mem_iUnion.mp h
    obtain ⟨hx',ha⟩ := mem_iUnion.mp hx
    exact Or.inl ⟨x,hx',ha⟩
  · obtain ⟨f,hf⟩ := mem_iUnion.mp h
    obtain ⟨hf',ha⟩ := mem_iUnion.mp hf
    obtain ⟨j,rfl⟩ := ha
    have hends := edges_endpoints hf'
    have hI := M.route_incidence f
    by_cases j0 : j = 0
    · subst j
      exact Or.inl (hI.elim (fun h => ⟨_,hends.1,h.1⟩) (fun h => ⟨_,hends.2,h.1⟩))
    · by_cases j1 : j = Fin.last _
      · subst j
        exact Or.inl (hI.elim (fun h => ⟨_,hends.2,h.2⟩) (fun h => ⟨_,hends.1,h.2⟩))
      · exact Or.inr ⟨f,hf',j,Fin.pos_iff_ne_zero.mpr j0,by
          have hn := j.isLt
          have hne : j.val ≠ (M.route f).length := fun h => j1 (Fin.ext h)
          omega,rfl⟩

/-- Quotient vertex-disjointness ensures disjoint physical supports:
the only off-branch vertices belong to the interior of a unique route. -/
theorem PathExpansion.pathSupports_disjoint {Q S : GraphPath H}
    (h : Disjoint Q.vertexSet S.vertexSet) : Disjoint (M.pathVertices Q) (M.pathVertices S) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  rcases path_support_cases M ha with ⟨x,hx,hxa⟩ | ⟨f,hf,i,hi,hi',rfl⟩ <;>
    rcases path_support_cases M hb with ⟨y,hy,hya⟩ | ⟨g,hg,j,hj,hj',he⟩
  · have hne : x ≠ y := fun he => Set.disjoint_left.mp h hx (he.symm ▸ hy)
    exact Set.disjoint_left.mp (M.branch_disjoint x y hne) hxa hya
  · exact M.route_inner_avoids_branches g j hj hj' x (he.symm ▸ hxa)
  · exact M.route_inner_avoids_branches f i hi hi' y hya
  · have hne : f ≠ g := by
      intro hfg
      exact Set.disjoint_left.mp h (edges_endpoints hf).1 (hfg.symm ▸ (edges_endpoints hg).1)
    exact M.route_inner_avoids_routes f g hne i hi hi' ⟨j,he⟩

/-- Lift an entire prescribed vertex-disjoint family, preserving selected
original endpoint vertices even when their contact branches are nontrivial. -/
theorem PathExpansion.simple_path_family_lift {ι : Type*} (Q : ι → GraphPath H)
    (a b : ι → G.Vertex)
    (ha : ∀ i, a i ∈ (M.branchPath (Q i).start).vertexSet)
    (hb : ∀ i, b i ∈ (M.branchPath (Q i).finish).vertexSet)
    (hd : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet) :
    ∃ P : ι → GraphPath G,
      (∀ i, (P i).start = a i ∧ (P i).finish = b i ∧
        (P i).edgeSet ⊆ M.pathEdges (Q i)) ∧
      ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet := by
  choose P hPs hPt hPe hPv using fun i => M.simple_path_lift (Q i) (ha i) (hb i)
  exact ⟨P,fun i => ⟨hPs i,hPt i,hPe i⟩,
    fun i j h => (M.pathSupports_disjoint (hd i j h)).mono (hPv i) (hPv j)⟩

#print axioms PathExpansion.pathSupports_disjoint
#print axioms PathExpansion.simple_path_family_lift
#print axioms PathExpansion.simple_path_lift
end Q23.Repair.CombingSwitch
