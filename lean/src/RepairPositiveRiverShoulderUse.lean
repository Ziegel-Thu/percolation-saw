import RepairPositiveRiverShoulderGrid
import RepairAnnularRectangularStrict

open Set
namespace Q23.Repair
open CombingSwitch

theorem RailedAnnulus.contracted_rectangular_strict_linkage_cast {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s m n : ℕ} (R : RailedAnnulus A a s)
    (ha : a = 2*n+4) (hs : s = 2*n+2) (hm : m ≤ n) :
    ∃ e : Fin s ≃ Fin s,
      ∀ (x y : Fin (m+1) ↪ Fin s),
        StrictMono (fun i : Fin m => cycleForwardDistance s (x 0) (x i.succ)) →
        StrictMono (fun i : Fin m => cycleForwardDistance s (y 0) (y i.succ)) →
        ∃ P : Fin (m+1) → GraphPath G,
          (∀ i, (P i).start = (R.rail (e (x i))).start ∧
            (P i).finish = (R.rail (e (y i))).finish ∧
            (P i).edgeSet ⊆ GridContactCollapse.strictOriginalEdges R ∧
            A.drawing.pathInterior (P i) ⊆ A.openRegion) ∧
          (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  subst a s
  exact R.contracted_rectangular_strict_linkage hm

theorem PositiveRiverClippedRail.start_eq_last_contact {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} {R : RailedAnnulus A a s}
    {c d : Fin a} {j : Fin s} (X : PositiveRiverClippedRail R j c d)
    (Y : AnnularPhysicalContact R.toWeakRailedAnnulus c j) :
    X.P.start = (R.rail j).vertex Y.hi := by
  have hmax (k : Fin ((R.rail j).length+1)) (hk : (R.rail j).vertex k ∈ (R.circle c).cycle.vertexSet) :
      k.val ≤ Y.hi.val := by
    have hm : (R.rail j).vertex k ∈ Y.arc.path.vertexSet := Y.vertices.symm ▸ ⟨⟨k,rfl⟩,hk⟩
    rw [Y.arc.vertices] at hm
    obtain ⟨i,_,hi,he⟩ := hm
    exact (R.rail j).vertex_injective he ▸ hi
  exact X.start_eq.trans (congrArg _ (Fin.ext (le_antisymm (hmax _ X.lo_to_c) (X.lo_last _ Y.hi_row))))

theorem PositiveRiverClippedRail.finish_eq_first_point {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} {R : RailedAnnulus A a s}
    {c d : Fin a} {j : Fin s} (X : PositiveRiverClippedRail R j c d)
    (u : Fin ((R.rail j).length+1))
    (hu : (R.rail j).vertex u ∈ (R.circle d).cycle.vertexSet)
    (hmin : ∀ k, (R.rail j).vertex k ∈ (R.circle d).cycle.vertexSet → u.val ≤ k.val) :
    X.P.finish = (R.rail j).vertex u :=
  X.finish_eq.trans (congrArg _ (Fin.ext (le_antisymm (X.hi_first _ hu) (hmin _ X.hi_to_d))))

theorem RailedAnnulus.strictOriginalEdges_local {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : RailedAnnulus A a s) :
    GridContactCollapse.strictOriginalEdges R ⊆ A.drawing.localEdges := by
  intro e he
  rcases he with h | h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (R.circle i).edges_local hi
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact R.rail_edges_local j hj

private theorem clipped_path_cast_rail {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} {R : RailedAnnulus A a s} {c d : Fin a} {i j : Fin s}
    (h : i = j) (X : PositiveRiverClippedRail R i c d) :
    (h ▸ X : PositiveRiverClippedRail R j c d).P = X.P := by subst j; rfl

/-- Convert a strict linkage on the reconstructed physical shoulder into
exactly the named original middle-to-buffer roots. -/
theorem PositiveRiverBilateral.inner_shoulder_of_clipped_paths {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) :
    let f := R.toWeakRailedAnnulus.trimInnerIndex (8*tau N+10) (combing_route_fit N a ha)
    let d : Fin a := ⟨a-4*tau N-6,by omega⟩
    let A' := A.between_cycles (R.circle f) (R.circle d)
      (R.nested f d (by dsimp [f,d,WeakRailedAnnulus.trimInnerIndex]; omega))
      (R.toWeakRailedAnnulus.row_disk_subset_outer f) (R.toWeakRailedAnnulus.inner_subset_row_disk d)
    ∀ (E : Fin (4*tau N+4) ↪ Fin s) (u : Fin cut.count ↪ Fin (4*tau N+4))
      (Q : RailedAnnulus A' (4*tau N+6) (4*tau N+4)),
      (∀ i, E (u i) = B.chosen i) →
      (∀ j, ∃ X : PositiveRiverClippedRail R (E j) f d, Q.rail j = X.P) →
      ∀ P : Fin cut.count → GraphPath G,
        (∀ i, (P i).start = (Q.rail (u i)).start ∧
          (P i).finish = (Q.rail (u (B.perm i))).finish ∧
          (P i).edgeSet ⊆ GridContactCollapse.strictOriginalEdges Q ∧
          A'.drawing.pathInterior (P i) ⊆ A'.openRegion) →
        (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) →
        Nonempty (PositiveRiverInnerShoulder B) := by
  dsimp only
  intro E u Q he hX P hP hDis
  let f := R.toWeakRailedAnnulus.trimInnerIndex (8*tau N+10) (combing_route_fit N a ha)
  let d : Fin a := ⟨a-4*tau N-6,by omega⟩
  have hclips (i : Fin cut.count) :
      ∃ X : PositiveRiverClippedRail R (B.chosen i) f d, Q.rail (u i) = X.P := by
    obtain ⟨X,hx⟩ := hX (u i)
    let Y : PositiveRiverClippedRail R (B.chosen i) f d := he i ▸ X
    exact ⟨Y,hx.trans (clipped_path_cast_rail (he i) X).symm⟩
  choose X hclips using hclips
  let C (i : Fin cut.count) := Classical.choice
    (R.toWeakRailedAnnulus.physical_contact_exists f (B.chosen i))
  have hOut (i) : (P i).start = (R.rail (B.chosen i)).vertex (C i).hi := by
    rw [(hP i).1,hclips i]
    exact (X i).start_eq_last_contact (C i)
  have hIn (i) : (P i).finish = (B.innerPath i).finish := by
    obtain ⟨lo,hi,hlo,_,hm,_,hmin,_⟩ := B.inner.rail_endpoints (B.perm i)
    have hd : (⟨a-(2*tau N+4)-(2*tau N+2),by omega⟩ : Fin a) = d := Fin.ext (by dsimp [d]; omega)
    rw [hd] at hm hmin
    rw [(hP i).2.1,hclips (B.perm i),B.inner_finishes]
    exact ((X _).finish_eq_first_point lo hm hmin).trans hlo.symm
  refine ⟨⟨C,P,hOut,hIn,hDis,?_⟩⟩
  intro i
  have hc := (hP i).2.2.2
  have he' := (hP i).2.2.1.trans Q.strictOriginalEdges_local
  change (P i).edgeSet ⊆
    (A.drawing.restrictClosedAnnulus (R.circle f).disk (R.circle d).disk).localEdges at he'
  have hIm : (A.drawing.restrictClosedAnnulus (R.circle f).disk (R.circle d).disk).pathImage (P i) =
      A.drawing.pathImage (P i) :=
    A.drawing.restrictClosedAnnulus_graphImage_eq _ _ _ _ he'
  change (A.drawing.restrictClosedAnnulus (R.circle f).disk (R.circle d).disk).pathImage (P i) \
      {A.drawing.vertexPoint (P i).start, A.drawing.vertexPoint (P i).finish} ⊆
    openAnnulus (R.circle f).disk (R.circle d).disk at hc
  rw [hIm] at hc
  exact hc

end Q23.Repair

#print axioms Q23.Repair.PositiveRiverBilateral.inner_shoulder_of_clipped_paths
