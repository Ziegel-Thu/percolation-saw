import RepairCombingCutCappedNumeric

open Set SimpleGraph
namespace Q23.Repair
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex := inferInstanceAs (DecidableEq (Fin G.vertexCount))

namespace RootedScopedBags
variable {G : FiniteMultigraph} {cap : ℕ} {qualifies : Finset G.Vertex → Prop}

noncomputable def combineDisjoint {L R : Set G.Vertex} {a : L} {b : R}
    (A : RootedScopedBags G L (Function.Embedding.subtype _) cap a qualifies)
    (B : RootedScopedBags G R (Function.Embedding.subtype _) cap b qualifies)
    (dis : Disjoint L R) (cov : L ∪ R = univ)
    (edges : ∀ e : G.Edge, (G.src e ∈ L ∧ G.dst e ∈ L) ∨ (G.src e ∈ R ∧ G.dst e ∈ R)) :
    RootedScopedBags G G.Vertex (Function.Embedding.refl _) cap a.val qualifies := by
  classical
  letI := A.order
  letI := B.order
  have eL : range (Function.Embedding.subtype (fun x => x ∈ L)) = L := Subtype.range_coe
  have eR : range (Function.Embedding.subtype (fun x => x ∈ R)) = R := Subtype.range_coe
  have eqE : scopeEdges G (range (Function.Embedding.refl _)) ⊆
      scopeEdges G (range (Function.Embedding.subtype (fun x => x ∈ L))) ∪
      scopeEdges G (range (Function.Embedding.subtype (fun x => x ∈ R))) := by
    intro e _
    rw [eL,eR]
    exact edges e
  let AB := A.bagData.join B.bagData (fun v ⟨j,hj⟩ ⟨k,hk⟩ => by
    have hl := A.scope j v hj
    have hr := B.scope k v hk
    rw [eL] at hl
    rw [eR] at hr
    exact (Set.disjoint_left.mp dis hl hr).elim)
  refine ⟨_,inferInstance,rescope AB eqE,?_,?_,A.anchor,?_⟩
  · intro j v hv
    exact ⟨v,rfl⟩
  · intro v
    have hv : v ∈ L ∪ R := cov.symm ▸ mem_univ v
    rcases hv with h|h
    · obtain ⟨j,hj⟩ := A.vertex ⟨v,h⟩
      exact ⟨.left j,hj⟩
    · obtain ⟨j,hj⟩ := B.vertex ⟨v,h⟩
      exact ⟨.right j,hj⟩
  · intro j
    cases j with
    | left j => exact A.qualified j
    | right j => exact B.qualified j

end RootedScopedBags

namespace SimpleGraph
variable {V : Type} (H : SimpleGraph V)

def reachableSide (a : V) : GateSide H :=
  ⟨{x | H.Reachable a x},a,Reachable.rfl,by
    intro x y h hx hy
    exact (hy (hx.trans h.reachable)).elim⟩

theorem reachableSide_connected (a : V) :
    (H.induce (SimpleGraph.reachableSide H a).side).Connected := by
  let S := SimpleGraph.reachableSide H a
  apply (H.induce S.side).connected_iff_exists_forall_reachable.mpr
  refine ⟨⟨a,S.has_gate⟩,fun y => ?_⟩
  obtain ⟨w⟩ := y.property
  obtain ⟨p,_⟩ := S.project_walk w
  have h : (H.induce S.side).Reachable (S.project a) (S.project y.val) := ⟨p⟩
  have ea : S.project a = ⟨a,S.has_gate⟩ := S.project_inside S.has_gate
  have ey : S.project y.val = y := S.project_inside y.property
  rwa [ea,ey] at h

theorem radius_inside_reachableSide (a : V) (D : ℕ)
    (near : ∀ x, H.Reachable a x → ∃ p : H.Walk x a, p.length ≤ D) :
    ∀ x : (SimpleGraph.reachableSide H a).side,
      twoRootDistance (H.induce (SimpleGraph.reachableSide H a).side)
        ⟨a,(SimpleGraph.reachableSide H a).has_gate⟩ ⟨a,(SimpleGraph.reachableSide H a).has_gate⟩ x ≤ D := by
  let S := SimpleGraph.reachableSide H a
  intro x
  obtain ⟨p,hp⟩ := near x.val x.property
  obtain ⟨w,hw⟩ := S.project_walk p
  have d := (SimpleGraph.dist_le w).trans (hw.trans hp)
  have eqx : S.project x.val = x := S.project_inside x.property
  have eqa : S.project a = ⟨a,S.has_gate⟩ := S.project_inside S.has_gate
  rw [eqx,eqa] at d
  exact (min_le_left _ _).trans d

end SimpleGraph

/-- If the two actual caps do not communicate, the short routes
certify exactly two components. Each solves the same scoped problem
with a duplicated root, and the raw bag trees are joined disjointly. -/
theorem connected_or_two_cap_scoped_bags
    {G : FiniteMultigraph} {k D : ℕ} {qualifies : Finset G.Vertex → Prop}
    (H : SimpleGraph G.Vertex)
    (links : ∀ v w, H.Adj v w ↔ ∃ e, G.Incident e v w)
    (a b anchor : G.Vertex)
    (near : ∀ x, (∃ p : H.Walk x a, p.length ≤ D) ∨ (∃ p : H.Walk x b, p.length ≤ D))
    (solve : RootedScopedBags.LeafSolver G k D qualifies) :
    Nonempty (RootedScopedBags G G.Vertex (Function.Embedding.refl _) k anchor qualifies) := by
  classical
  let hom := Function.Embedding.refl G.Vertex
  by_cases h : H.Reachable a b
  · have c : H.Connected := H.connected_iff_exists_forall_reachable.mpr ⟨a,fun x => by
      rcases near x with ⟨p,_⟩|⟨p,_⟩
      · exact (show H.Reachable x a from ⟨p⟩).symm
      · exact h.trans (show H.Reachable x b from ⟨p⟩).symm⟩
    refine RootedScopedBags.solveScopes hom solve a b anchor links c ?_
    intro x
    rcases near x with ⟨p,hp⟩|⟨p,hp⟩
    · exact (min_le_left _ _).trans ((SimpleGraph.dist_le p).trans hp)
    · exact (min_le_right _ _).trans ((SimpleGraph.dist_le p).trans hp)
  · let L := (SimpleGraph.reachableSide H a).side
    let R := (SimpleGraph.reachableSide H b).side
    have dis : Disjoint L R := disjoint_left.mpr (fun _ hL hR => h (hL.trans hR.symm))
    have cov : L ∪ R = univ := by
      apply Set.eq_univ_of_forall
      intro x
      rcases near x with ⟨p,_⟩|⟨p,_⟩
      · exact Or.inl (show H.Reachable x a from ⟨p⟩).symm
      · exact Or.inr (show H.Reachable x b from ⟨p⟩).symm
    have ed (e : G.Edge) : (G.src e ∈ L ∧ G.dst e ∈ L) ∨ (G.src e ∈ R ∧ G.dst e ∈ R) := by
      have hadj := (links _ _).mpr ⟨e,Or.inl ⟨rfl,rfl⟩⟩
      have hh : G.src e ∈ L ∪ R := cov.symm ▸ mem_univ _
      rcases hh with hh|hh
      · exact Or.inl ⟨hh,hh.trans hadj.reachable⟩
      · exact Or.inr ⟨hh,hh.trans hadj.reachable⟩
    have nL (x) (hx : H.Reachable a x) : ∃ p : H.Walk x a, p.length ≤ D := by
      rcases near x with hA|⟨p,hp⟩
      · exact hA
      · exact (h (hx.trans ⟨p⟩)).elim
    have nR (x) (hx : H.Reachable b x) : ∃ p : H.Walk x b, p.length ≤ D := by
      rcases near x with ⟨p,hp⟩|hB
      · exact (h (hx.trans ⟨p⟩).symm).elim
      · exact hB
    have part (c : G.Vertex) (n : ∀ x, H.Reachable c x → ∃ p : H.Walk x c, p.length ≤ D)
        (touch : (SimpleGraph.reachableSide H c).side) :
        Nonempty (RootedScopedBags G (SimpleGraph.reachableSide H c).side (Function.Embedding.subtype _)
          k touch qualifies) := by
      exact RootedScopedBags.solveScopes (Function.Embedding.subtype _) solve
        ⟨c,(SimpleGraph.reachableSide H c).has_gate⟩ ⟨c,(SimpleGraph.reachableSide H c).has_gate⟩ touch
        (fun v w => links v.val w.val) (SimpleGraph.reachableSide_connected H c) (SimpleGraph.radius_inside_reachableSide H c D n)
    have atA : anchor ∈ L ∪ R := cov.symm ▸ mem_univ anchor
    rcases atA with hL|hR
    · obtain ⟨A⟩ := part a nL ⟨anchor,hL⟩
      obtain ⟨B⟩ := part b nR ⟨b,(SimpleGraph.reachableSide H b).has_gate⟩
      exact ⟨A.combineDisjoint B dis cov ed⟩
    · obtain ⟨B⟩ := part b nR ⟨anchor,hR⟩
      obtain ⟨A⟩ := part a nL ⟨a,(SimpleGraph.reachableSide H a).has_gate⟩
      exact ⟨B.combineDisjoint A dis.symm ((Set.union_comm _ _).trans cov) (fun e => (ed e).symm)⟩

/-- Project a finite union of already scoped cap components and pay
the common seam only after the disjoint raw trees have been joined. -/
theorem project_from_scoped_univ
    {G K : FiniteMultigraph} (k cap : ℕ) (anchor : G.Vertex)
    (P : StarBagProjection K G) (seam : Finset K.Vertex)
    (R : RootedScopedBags G G.Vertex (Function.Embedding.refl _) k anchor
      (fun B => (P.project B ∪ seam).card ≤ cap)) :
    ∃ (J : Type) (order : PartialOrder J) (X : @PlacedBandBags K univ cap J order),
      (∀ j, seam ⊆ X.bag j) ∧ (∀ v, {j | v ∈ X.bag j}.Nonempty) ∧
      ∀ o, P.owner anchor = some o → o ∈ X.bag X.root.root := by
  classical
  let idE : G.Vertex ↪ G.Vertex := Function.Embedding.refl _
  letI := R.order
  have scope : scopeEdges G (range idE) = univ := by
    apply eq_univ_of_forall
    intro e
    exact ⟨⟨G.src e,rfl⟩,⟨G.dst e,rfl⟩⟩
  let Y := R.bagData.toAnnular scope (fun v => R.vertex v)
  let Z := P.projectBags Y cap (fun j => (Finset.card_le_card (Finset.subset_union_left)).trans (R.qualified j))
  let A : PlacedBandBags K univ cap R.Node :=
    ⟨R.bagData.root,R.bagData.offset,Z.depth,Z.depth_strict,R.bagData.depth_lt,
      Z.ancestors,Z.bags,Z.capacity,(fun v _ => Z.vertex_support v),(fun e _ => Z.edge_support e)⟩
  let X := A.addCommon seam cap (fun j => R.qualified j)
  refine ⟨R.Node,R.order,X,?_,?_,?_⟩
  · intro j v hv
    exact Finset.mem_union_right _ hv
  · intro v
    obtain ⟨j,hj,_,_⟩ := Z.vertex_support v
    exact ⟨j,Finset.mem_union_left _ hj⟩
  · intro o ho
    exact Finset.mem_union_left _ (P.mem_project.mpr ⟨anchor,R.anchor,ho⟩)


theorem LocalDrawing.projected_band_bags_of_two_cap_walks
    {G K : FiniteMultigraph} (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ)
    (a b anchor : G.Vertex) (D L cap : ℕ) (bound : 5*(D+1)+L ≤ cap)
    (near : ∀ x, (∃ p : (LocalDrawing.support G).Walk x a, p.length ≤ D) ∨
      (∃ p : (LocalDrawing.support G).Walk x b, p.length ≤ D))
    (P : StarBagProjection K G) (seam : Finset K.Vertex) (small : seam.card ≤ L) :
    ∃ (J : Type) (order : PartialOrder J) (X : @PlacedBandBags K univ cap J order),
      (∀ j, seam ⊆ X.bag j) ∧ (∀ v, {j | v ∈ X.bag j}.Nonempty) ∧
      ∀ o, P.owner anchor = some o → o ∈ X.bag X.root.root := by
  have edges (v w : G.Vertex) :
      (LocalDrawing.support G).Adj v w ↔ ∃ e, G.Incident e v w := by
    constructor
    · rintro ⟨e,h,_⟩
      exact ⟨e,h⟩
    · rintro ⟨e,h⟩
      refine ⟨e,h,fun eq => ?_⟩
      subst w
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact simple.1 e (h1.trans h2.symm)
  have solve : RootedScopedBags.LeafSolver G (5*(D+1)) D
      (fun B => (P.project B ∪ seam).card ≤ cap) := by
    apply RootedScopedBags.leafSolver_setQualification (d.native_scoped_leaf_solver simple full D)
    intro s hs
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add ((P.project_card_le s).trans hs) small).trans bound)
  obtain ⟨X⟩ := connected_or_two_cap_scoped_bags (LocalDrawing.support G) edges a b anchor near solve
  exact project_from_scoped_univ _ _ anchor P seam X

end Q23.Repair
#print axioms Q23.Repair.connected_or_two_cap_scoped_bags
#print axioms Q23.Repair.LocalDrawing.projected_band_bags_of_two_cap_walks
