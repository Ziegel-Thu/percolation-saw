import RepairPositiveRiverUnorderedFull
import RepairPositiveRiverBilateralFirst

open Set
namespace Q23.Repair

private theorem routed_edges_local {G : FiniteMultigraph} {r m s : ℕ}
    (d : LocalDrawing G) (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G)
    (Q : Fin s → GraphPath G) (hP : ∀ i, (P i).edgeSet ⊆ d.localEdges)
    (hC : ∀ i, (C i).edgeSet ⊆ d.localEdges) (hQ : ∀ i, (Q i).edgeSet ⊆ d.localEdges) :
    positiveRiver_routeEdges P C Q ⊆ d.localEdges := by
  intro e he
  rcases he with (he|he)|he
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact hC i hi
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact hQ i hi
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact hP i hi

variable {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}

namespace PositiveRiverBilateral

theorem outerLocal (B : PositiveRiverBilateral ha cut) (i : Fin cut.count) :
    (B.outerPath i).edgeSet ⊆ A.drawing.localEdges := by
  apply (B.outer_edges i).trans
  refine routed_edges_local _ _ _ _ ?_ (fun _ => (R.circle _).edges_local) ?_
  · intro k e he
    rw [B.outer.prefix_support,(positiveRiver_prefix_support _ _).2.2.2] at he
    obtain ⟨j,_,rfl⟩ := he
    exact cut.river_edges_local k ⟨j,rfl⟩
  · intro k e he
    exact R.rail_edges_local k (B.outer.rail_edges k he)

theorem innerLocal (B : PositiveRiverBilateral ha cut) (i : Fin cut.count) :
    (B.innerPath i).edgeSet ⊆ A.drawing.localEdges := by
  apply (B.inner_edges i).trans
  refine routed_edges_local _ _ _ _ ?_ (fun _ => (R.circle _).edges_local) ?_
  · intro k e he
    rw [B.inner.prefix_support,(positiveRiver_prefix_support _ _).2.2.2] at he
    obtain ⟨j,_,rfl⟩ := he
    apply cut.river_edges_local k
    rw [← (positiveRiver_reverse_support (cut.river k)).2.2.2]
    exact ⟨j,rfl⟩
  · intro k e he
    exact R.rail_edges_local (B.chosen k) (B.inner.rail_edges k he)

theorem outerWork (B : PositiveRiverBilateral ha cut) (i : Fin cut.count) :
    A.drawing.pathImage (B.outerPath i) ⊆ R.toWeakRailedAnnulus.trimClosed 1 cut.work_fit :=
  B.outer.work_trace _ ⟨i,B.outer_starts i⟩ (B.outer_edges i)

theorem innerWork (B : PositiveRiverBilateral ha cut) (i : Fin cut.count) :
    A.drawing.pathImage (B.innerPath i) ⊆ R.toWeakRailedAnnulus.trimClosed 1 cut.work_fit :=
  B.inner.work_trace _ ⟨i,B.inner_starts i⟩ (B.inner_edges i)

end PositiveRiverBilateral
end Q23.Repair
#print axioms Q23.Repair.PositiveRiverBilateral.outerLocal
#print axioms Q23.Repair.PositiveRiverBilateral.innerLocal
#print axioms Q23.Repair.PositiveRiverBilateral.outerWork
