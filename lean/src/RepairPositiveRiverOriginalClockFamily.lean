import RepairAnnularClockAlignment
import RepairPositiveRiverTrialComparison
import RepairPositiveRiverWholeSpliceCut

open Set
namespace Q23.Repair
open AnnularSlit

theorem GraphPath.first_edge_incident_start {G : FiniteMultigraph} (P : GraphPath G)
    (h : 0 < P.length) : G.IncidentAt (P.edge ⟨0,h⟩) P.start :=
  (P.incidence ⟨0,h⟩).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

theorem GraphPath.last_edge_via_reverse {G : FiniteMultigraph} (P : GraphPath G)
    (h : 0 < P.length) :
    (positiveRiver_reverse P).edge ⟨0,h⟩ = P.edge ⟨P.length-1,by omega⟩ := by
  change P.edge ((⟨0,h⟩ : Fin P.length).rev) = _
  congr 1

variable {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}

abbrev AnnularRiverCut.workOuter {b : ℕ} {hfit : 2*b+2 ≤ a} (cut : AnnularRiverCut R S b hfit) :=
  (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 cut.work_fit)).disk
abbrev AnnularRiverCut.workInner {b : ℕ} {hfit : 2*b+2 ≤ a} (cut : AnnularRiverCut R S b hfit) :=
  (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 cut.work_fit)).disk

def AnnularRiverCut.originalClockFamily {b : ℕ} {hfit : 2*b+2 ≤ a}
    (cut : AnnularRiverCut R S b hfit) (h5 : 5 ≤ a) :
    PhysicalAnnulusFamily A.drawing cut.workOuter cut.workInner (Fin cut.count) where
  path := cut.river
  length_ge := cut.river_length_ge_two h5
  edges_local := cut.river_edges_local
  image_closed := cut.river_in_closed_work
  source_boundary := fun i => (R.circle _).mem_boundary_iff_vertex _ |>.mpr (cut.river_start_on_outer i)
  target_boundary := fun i => (R.circle _).mem_boundary_iff_vertex _ |>.mpr (cut.river_finish_on_inner i)
  no_internal_meet := cut.rivers_meet_only_at_ends

/-- Both real strict Menger buffers leave their physical original roots
along the same old edge incidences as the true original rivers. -/
def PositiveRiverBilateral.FirstClocks (B : PositiveRiverBilateral ha cut) : Prop :=
  (∀ i, ∃ (h : 0 < (B.outerPath i).length) (hr : 0 < (cut.river i).length),
    (B.outerPath i).edge ⟨0,h⟩ = (cut.river i).edge ⟨0,hr⟩) ∧
  (∀ i, ∃ (h : 0 < (B.innerPath i).length) (hr : 0 < (positiveRiver_reverse (cut.river i)).length),
    (B.innerPath i).edge ⟨0,h⟩ = (positiveRiver_reverse (cut.river i)).edge ⟨0,hr⟩)

theorem PositiveRiverProperBy.aligned_comparison
    {B : PositiveRiverBilateral ha cut} {σ : Fin cut.count ≃ Fin cut.count}
    (K : PositiveRiverProperBy B σ) (hB : B.FirstClocks) :
    ∃ V : PhysicalAnnulusFamily A.drawing cut.workOuter cut.workInner (Fin cut.count),
      (cut.originalClockFamily (by omega)).EndAlignment V σ.symm := by
  have hOL : ∀ i, 0 < (B.outerPath i).length := fun i => (hB.1 i).choose
  have hIL : ∀ i, 0 < (B.innerPath i).length := fun i => (hB.2 i).choose
  obtain ⟨P,hd,hdj⟩ := K.comparison_paths hOL hIL
  let V : PhysicalAnnulusFamily A.drawing cut.workOuter cut.workInner (Fin cut.count) :=
    { path := P
      length_ge := fun i => (hd i).1
      edges_local := fun i => (hd i).2.2.2.2.1
      image_closed := fun i => (hd i).2.2.2.2.2
      source_boundary := fun i => (hd i).2.1.symm ▸ (cut.originalClockFamily (by omega)).source_boundary i
      target_boundary := fun i => (hd i).2.2.1.symm ▸ (cut.originalClockFamily (by omega)).target_boundary (σ i)
      no_internal_meet := hdj }
  refine ⟨V,⟨?_,?_,?_,?_⟩⟩
  · exact fun i => (hd i).2.1.symm
  · intro i
    change (cut.river i).finish = (P (σ.symm i)).finish
    simpa only [Equiv.apply_symm_apply] using (hd (σ.symm i)).2.2.1.symm
  · intro i
    obtain ⟨h,hr,hf⟩ := hB.1 i
    let e := (B.outerPath i).edge ⟨0,h⟩
    have he : e ∈ (P i).edgeSet := (hd i).2.2.2.1 (Or.inl ⟨_,rfl⟩)
    have hi : G.IncidentAt e (P i).start :=
      (hd i).2.1.symm ▸ (B.outer_starts i ▸ (B.outerPath i).first_edge_incident_start h)
    exact hf.symm.trans ((P i).first_edge_of_incident_start (by have := (hd i).1; omega) he hi).symm
  · intro i
    let j := σ.symm i
    have hj : σ j = i := σ.apply_symm_apply i
    obtain ⟨h,hr,hf⟩ := hB.2 i
    let e := (B.innerPath i).edge ⟨0,h⟩
    have he : e ∈ (positiveRiver_reverse (P j)).edgeSet := by
      rw [(positiveRiver_reverse_support (P j)).2.2.2]
      apply (hd j).2.2.2.1
      exact Or.inr (hj.symm ▸ ⟨⟨0,h⟩,rfl⟩)
    have ht := (hd j).2.2.1.trans (congrArg (fun k => (cut.river k).finish) hj)
    have hi : G.IncidentAt e (positiveRiver_reverse (P j)).start := by
      rw [(positiveRiver_reverse_support (P j)).1,ht,← B.inner_starts]
      exact (B.innerPath i).first_edge_incident_start h
    have hP : 0 < (P j).length := by have := (hd j).1; omega
    have hfirst := (positiveRiver_reverse (P j)).first_edge_of_incident_start hP he hi
    change (cut.river i).edge ⟨(cut.river i).length-1,_⟩ = (P j).edge ⟨(P j).length-1,_⟩
    exact ((cut.river i).last_edge_via_reverse hr).symm.trans (hf.symm.trans
      (hfirst.symm.trans ((P j).last_edge_via_reverse hP)))

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverProperBy.aligned_comparison
