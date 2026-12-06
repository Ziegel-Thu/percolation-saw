import RepairPositiveRiverWorkChart
import RepairPositiveRiverOriginalClockFamily
import RepairPositiveRiverPermutedShoulderUse
import RepairAnnularPermutationAlgebra
import RepairAnnularClockCommutation
import RepairPositiveRiverWholeSplice

open Set
namespace Q23.Repair
open AnnularSlit

set_option maxHeartbeats 1500000

/-- The observed strict buffers can always be matched while the entire open
central band remains on the same literal chosen rails. Compare two actual
trial shoulders (zero and one signed cyclic step) with the original rivers
in the single chart of the working annulus, resolving shared endpoint ties
using the common physical first/last original edges. -/
theorem PositiveRiverBilateral.exists_exact_matched
    {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) (hB : B.FirstClocks)
    (hs : 4*tau N+4 ≤ s) (hr : 0 < cut.count) (hc : cut.count ≤ 2*tau N+2) :
    Nonempty (PositiveRiverMatchedBridges B) := by
  obtain ⟨E,u,Q,hE,hQ⟩ := B.inner_shoulder_grid_exists hs hc
  let m := cut.count-1
  have hm : cut.count = m+1 := by dsimp [m]; omega
  obtain ⟨e,hL⟩ := Q.contracted_rectangular_strict_linkage_cast (m := m) (n := 2*tau N+1)
    (by omega) (by omega) (by dsimp [m]; omega)
  let k₀ : Fin (m+1) ≃ Fin cut.count := finCongr hm.symm
  let fromLabel : Fin cut.count ↪ Fin (4*tau N+4) := u.trans e.symm.toEmbedding
  obtain ⟨k₁,hSorted⟩ := fin_sort_embedding (k₀.toEmbedding.trans fromLabel)
  let k := k₁.trans k₀
  let x := k.toEmbedding.trans fromLabel
  have hx : StrictMono x := hSorted
  have hrot (δ : Fin (m+1)) : StrictMono (fun i : Fin m =>
      cycleForwardDistance (4*tau N+4) (x δ) (x (i.succ+δ))) :=
    fin_rotation_cyclic_sorted x hx δ
  have hx' : StrictMono (fun i : Fin m => cycleForwardDistance (4*tau N+4) (x 0) (x i.succ)) := by
    simpa only [add_zero] using hrot 0
  let next := sortedSuccessor k
  have trial (π : Fin cut.count ≃ Fin cut.count)
      (hy : StrictMono (fun i : Fin m =>
        cycleForwardDistance (4*tau N+4) (fromLabel (π (k 0))) (fromLabel (π (k i.succ))))) :
      Nonempty (PositiveRiverProperBy B (π.trans B.perm.symm)) := by
    let y := (k.toEmbedding.trans π.toEmbedding).trans fromLabel
    obtain ⟨P,hP,hD⟩ := hL x y hx' hy
    let L : Fin cut.count → GraphPath G := fun i => P (k.symm i)
    have HH : Nonempty (PositiveRiverInnerShoulderBy B (π.trans B.perm.symm)) := by
      refine B.permuted_inner_shoulder_of_clipped_paths (π.trans B.perm.symm)
        E u Q hE hQ L ?_ ?_
      · intro i
        have h := hP (k.symm i)
        change (L i).start = (Q.rail (e (e.symm (u (k (k.symm i)))))).start ∧
          (L i).finish = (Q.rail (e (e.symm (u (π (k (k.symm i))))))).finish ∧ _ at h
        change (L i).start = (Q.rail (u i)).start ∧
          (L i).finish = (Q.rail (u (B.perm (B.perm.symm (π i))))).finish ∧ _
        simpa only [Equiv.apply_symm_apply] using h
      · intro i j hne
        exact hD (k.symm i) (k.symm j) (k.symm.injective.ne hne)
    obtain ⟨H⟩ := HH
    exact H.proper_bridges
  have h₀ : StrictMono (fun i : Fin m =>
      cycleForwardDistance (4*tau N+4) (fromLabel ((Equiv.refl _) (k 0))) (fromLabel ((Equiv.refl _) (k i.succ)))) :=
    hx'
  have h₁ : StrictMono (fun i : Fin m =>
      cycleForwardDistance (4*tau N+4) (fromLabel (next (k 0))) (fromLabel (next (k i.succ)))) := by
    simpa only [next,sortedSuccessor_apply,zero_add,x,Function.Embedding.trans_apply,Equiv.toEmbedding_apply] using hrot 1
  obtain ⟨K₀⟩ := trial (Equiv.refl _) h₀
  obtain ⟨K₁⟩ := trial next h₁
  obtain ⟨V₀,H₀⟩ := K₀.aligned_comparison hB
  obtain ⟨V₁,H₁⟩ := K₁.aligned_comparison hB
  obtain ⟨C⟩ := R.work_signed_chart cut.work_fit (by omega)
  have hComm : ∀ i, B.perm ((B.perm.trans next.symm) i) =
      (B.perm.trans next.symm) (B.perm i) :=
    PhysicalAnnulusFamily.EndAlignment.physical_commute hr H₀ H₁ C
  have hNext := commute_successor_of_two_trials B.perm next hComm
  obtain ⟨δ,hδ⟩ := commutes_sortedSuccessor_translation k B.perm hNext
  have hy : StrictMono (fun i : Fin m =>
      cycleForwardDistance (4*tau N+4) (fromLabel (B.perm (k 0))) (fromLabel (B.perm (k i.succ)))) := by
    simpa only [hδ,zero_add,x,Function.Embedding.trans_apply,Equiv.toEmbedding_apply] using hrot δ
  obtain ⟨K⟩ := trial B.perm hy
  apply B.matched_of_proper K.path K.start_eq _ K.pair_disjoint K.proper K.central_trace
  intro i
  simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using K.finish_eq i

/-- The original positive-river statement, with no extra geometry premise. -/
theorem annular_straighten_positive_rivers_verified
    (N a s : ℕ) (G : FiniteMultigraph) (A : LocalAnnulusEmbedding G)
    (T : Set G.Vertex) (R : RailedAnnulus A a s)
    (ha : 22 * tau N + 36 ≤ a) (hs : 4 * tau N + 4 ≤ s)
    (S : GraphCycle G) (_hS : TerminalCycle G T S)
    (cut : AnnularRiverCut R S (2 * tau N + 4) (combing_cut_fit N a ha))
    (hpositive : 0 < cut.count) (hcount : cut.count ≤ 2 * tau N + 2)
    (hTretained : T ⊆ riverRetainedVertices S cut.river) :
    ∃ S₁ : GraphCycle G, TerminalCycle G T S₁ ∧
      riverRetainedEdges S cut.river ⊆ S₁.edgeSet ∧
      ∃ selected : Finset (Fin s), selected.card = cut.count ∧
        StraightInBand R (8 * tau N + 10) (combing_route_fit N a ha) S₁ selected := by
  obtain ⟨B,hB⟩ := positiveRiver_bilateral_routing_first ha cut hs hcount
  obtain ⟨M⟩ := B.exists_exact_matched hB hs hpositive hcount
  obtain ⟨P⟩ := M.replacements
  exact positiveRiver_assemble_actual ha cut hTretained P

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverBilateral.exists_exact_matched
#print axioms Q23.Repair.annular_straighten_positive_rivers_verified
