import RepairPositiveRiverBilateral

open Set
namespace Q23.Repair

theorem positiveRiver_bilateral_routing_first {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (ha : 22*tau N+36 ≤ a)
    (cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha))
    (hs : 4*tau N+4 ≤ s) (hr : cut.count ≤ 2*tau N+2) :
    ∃ B : PositiveRiverBilateral ha cut,
      (∀ i, ∃ (h : 0 < (B.outerPath i).length) (hr : 0 < (cut.river i).length),
        (B.outerPath i).edge ⟨0,h⟩ = (cut.river i).edge ⟨0,hr⟩) ∧
      (∀ i, ∃ (h : 0 < (B.innerPath i).length) (hr : 0 < (positiveRiver_reverse (cut.river i)).length),
        (B.innerPath i).edge ⟨0,h⟩ = (positiveRiver_reverse (cut.river i)).edge ⟨0,hr⟩) := by
  let m := 2*tau N+2
  obtain ⟨O,chosen,L,hL,hdL,hFL⟩ := positiveRiver_outer_routing_first cut m
    (by omega) (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega) hr (by omega)
  obtain ⟨I,perm,K,hK,hdK,hFK⟩ := positiveRiver_inner_routing_first cut chosen m
    (by omega) (by dsimp [m]; omega) (by dsimp [m]; omega) hr
  have htraceL (i) : A.drawing.pathImage (L i) ⊆
      (R.circle ⟨4*tau N+5,by omega⟩).disk.openDiskᶜ := by
    have h := (hL i).2.2.2.2
    have he : (⟨(2*tau N+4)+m-1,by dsimp [m]; omega⟩ : Fin a) =
        ⟨4*tau N+5,by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rw [he] at h
    exact h
  have htraceK (i) : A.drawing.pathImage (K i) ⊆
      (R.circle ⟨a-4*tau N-6,by omega⟩).disk.closedDisk := by
    have h := (hK i).2.2.2.2
    have he : (⟨a-(2*tau N+4)-m,by dsimp [m]; omega⟩ : Fin a) =
        ⟨a-4*tau N-6,by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rw [he] at h
    exact h
  refine ⟨⟨O,chosen,I,perm,L,K,
    (fun i => (hL i).1),(fun i => (hK i).1),(fun i => (hL i).2.1),(fun i => (hK i).2.1),
    (fun i => (hL i).2.2.1),(fun i => (hK i).2.2.1),
    (fun i => (hL i).2.2.2.1),(fun i => (hK i).2.2.2.1),
    hdL,hdK,htraceL,htraceK,?_⟩,hFL,hFK⟩
  intro i j
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  exact htraceL i hx (R.nested ⟨4*tau N+5,by omega⟩
    ⟨a-4*tau N-6,by omega⟩ (by change 4*tau N+5 < a-4*tau N-6; omega) (htraceK j hy))

end Q23.Repair
#print axioms Q23.Repair.positiveRiver_bilateral_routing_first
