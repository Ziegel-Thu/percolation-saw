import RepairPositiveRiverMatchedIdentity
import RepairPositiveRiverMiddleContact

open Set
namespace Q23.Repair

/-- Any selected old edge incident to the displayed start is necessarily
the first edge of the genuine simple route. -/
theorem GraphPath.first_edge_of_incident_start {G : FiniteMultigraph} (P : GraphPath G)
    (h : 0 < P.length) {e : G.Edge} (he : e ∈ P.edgeSet)
    (hi : G.IncidentAt e P.start) : P.edge ⟨0,h⟩ = e := by
  obtain ⟨i,rfl⟩ := he
  have hidx : i.castSucc = 0 ∨ i.succ = 0 := by
    rcases P.incidence i with t | t <;> rcases hi with hi|hi
    · exact Or.inl (P.vertex_injective (t.1.symm.trans hi))
    · exact Or.inr (P.vertex_injective (t.2.symm.trans hi))
    · exact Or.inr (P.vertex_injective (t.1.symm.trans hi))
    · exact Or.inl (P.vertex_injective (t.2.symm.trans hi))
  have hi0 : i.val = 0 := by
    rcases hidx with h|h
    · exact congrArg Fin.val h
    · have hh := congrArg Fin.val h
      change i.val+1 = 0 at hh
      omega
  exact congrArg P.edge (Fin.ext hi0.symm)

/-- The literal rail bridges preserve their outlet labels, not necessarily
the names of the original inner river roots. This certificate does not
assume that the resulting original cycle exists. It keeps the entire
physical support and the observed endpoint permutation for order comparison. -/
theorem PositiveRiverBilateralBridges.unordered_full_paths
    {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    {B : PositiveRiverBilateral ha cut} (M : PositiveRiverBilateralBridges B)
    (hOL : ∀ i, 0 < (B.outerPath i).length) (hIL : ∀ i, 0 < (B.innerPath i).length) :
    ∃ P : Fin cut.count → GraphPath G,
      (∀ i, 2 ≤ (P i).length ∧ (P i).start = (cut.river i).start ∧
        (P i).finish = (cut.river (B.perm.symm i)).finish ∧
        (P i).vertexSet = ((B.outerPath i).vertexSet ∪ (M.path i).vertexSet) ∪
          (B.innerPath (B.perm.symm i)).vertexSet ∧
        (P i).edgeSet = ((B.outerPath i).edgeSet ∪ (M.path i).edgeSet) ∪
          (B.innerPath (B.perm.symm i)).edgeSet ∧
        A.drawing.pathImage (P i) =
          ((A.drawing.pathImage (B.outerPath i)) ∪ A.drawing.pathImage (M.path i)) ∪
            A.drawing.pathImage (B.innerPath (B.perm.symm i))) ∧
      (∀ i j, i ≠ j → Disjoint ((P i).vertexSet \ {(P i).start,(P i).finish}) (P j).vertexSet) := by
  classical
  let O := B.outerPath
  let I := fun i => B.innerPath (B.perm.symm i)
  let J := M.path
  let d := A.drawing
  have hend (i) : (J i).finish = (I i).finish := by
    change (M.path i).finish = (B.innerPath (B.perm.symm i)).finish
    rw [M.finish_eq,B.inner_finishes,Equiv.apply_symm_apply]
  have vpoint (p : GraphPath G) {v : G.Vertex} (h : v ∈ p.vertexSet) :
      d.vertexPoint v ∈ d.pathImage p := Or.inl ⟨v,h,rfl⟩
  have startmem (p : GraphPath G) : p.start ∈ p.vertexSet := ⟨0,rfl⟩
  have finishmem (p : GraphPath G) : p.finish ∈ p.vertexSet := ⟨Fin.last p.length,rfl⟩
  have hB (i j : Fin cut.count) : Disjoint (O i).vertexSet (I j).vertexSet := by
    apply disjoint_left.mpr
    intro v ho hi
    exact disjoint_left.mp (B.buffers_disjoint i (B.perm.symm j)) (vpoint _ ho) (vpoint _ hi)
  have hsO (i j : Fin cut.count) (v : G.Vertex)
      (ho : v ∈ (O i).vertexSet) (hj : v ∈ (J j).vertexSet) : v = (J j).start :=
    d.vertex_injective (M.outer_seam i j ⟨vpoint _ ho,vpoint _ hj⟩)
  have hsI (i j : Fin cut.count) (v : G.Vertex)
      (hi : v ∈ (I i).vertexSet) (hj : v ∈ (J j).vertexSet) : v = (J j).finish :=
    d.vertex_injective (M.inner_seam (B.perm.symm i) j ⟨vpoint _ hi,vpoint _ hj⟩)
  have neEnds (P : GraphPath G) (hl : 0 < P.length) : P.finish ≠ P.start := by
    intro he
    have h := congrArg Fin.val (P.vertex_injective he)
    change P.length = 0 at h
    omega
  have hOC (i : Fin cut.count) : (J i).start ≠ (O i).start :=
    (M.start_eq i) ▸ neEnds (O i) (hOL i)
  have hIC (i : Fin cut.count) : (J i).finish ≠ (I i).start :=
    (hend i) ▸ neEnds (I i) (hIL (B.perm.symm i))
  have hoJ (i j : Fin cut.count) (hne : i ≠ j) :
      Disjoint (O i).vertexSet (J j).vertexSet := by
    apply disjoint_left.mpr
    intro v ho hj
    have hev := hsO i j v ho hj
    have hvj : v ∈ (O j).vertexSet := by rw [hev,M.start_eq]; exact finishmem _
    by_cases he : v = (O i).start
    · have hs : (J j).start ∈ (O j).vertexSet \ {(O j).start} := ⟨hev ▸ hvj,hOC j⟩
      exact disjoint_left.mp (B.outer_disjoint j i hne.symm) hs (hev ▸ ho)
    · exact disjoint_left.mp (B.outer_disjoint i j hne) ⟨ho,he⟩ hvj
  have hiJ (i j : Fin cut.count) (hne : i ≠ j) :
      Disjoint (I i).vertexSet (J j).vertexSet := by
    apply disjoint_left.mpr
    intro v hi hj
    have hev := hsI i j v hi hj
    have hvj : v ∈ (I j).vertexSet := by rw [hev,hend]; exact finishmem _
    have hne' := B.perm.symm.injective.ne hne
    by_cases he : v = (I i).start
    · have hs : (J j).finish ∈ (I j).vertexSet \ {(I j).start} := ⟨hev ▸ hvj,hIC j⟩
      exact disjoint_left.mp (B.inner_disjoint _ _ hne'.symm) hs (hev ▸ hi)
    · exact disjoint_left.mp (B.inner_disjoint _ _ hne') ⟨hi,he⟩ hvj
  have hnon (p : GraphPath G) (h : p.start ≠ p.finish) : 0 < p.length := by
    by_contra hn
    have hz : p.length = 0 := by omega
    apply h
    apply congrArg p.vertex
    apply Fin.ext
    change 0 = p.length
    exact hz.symm
  have hlenO (i : Fin cut.count) : 0 < (O i).length := by
    apply hnon
    exact fun h => hOC i ((M.start_eq i).trans h.symm)
  have hlenJ (i : Fin cut.count) : 0 < (J i).length := by
    apply hnon
    intro he
    have hh := (M.start_eq i).symm.trans (he.trans (hend i))
    exact disjoint_left.mp (hB i i) (finishmem _) (hh ▸ finishmem _)
  have hbuild (i : Fin cut.count) : ∃ P : GraphPath G,
      2 ≤ P.length ∧ P.start = (cut.river i).start ∧ P.finish = (cut.river (B.perm.symm i)).finish ∧
      P.vertexSet = ((O i).vertexSet ∪ (J i).vertexSet) ∪ (I i).vertexSet ∧
      P.edgeSet = ((O i).edgeSet ∪ (J i).edgeSet) ∪ (I i).edgeSet ∧
      d.pathImage P = (d.pathImage (O i) ∪ d.pathImage (J i)) ∪ d.pathImage (I i) := by
    have h1 : (O i).vertexSet ∩ (J i).vertexSet = {(O i).finish} := by
      apply subset_antisymm
      · rintro v ⟨ho,hj⟩
        exact (hsO i i v ho hj).trans (M.start_eq i)
      · exact singleton_subset_iff.mpr
          ⟨finishmem _, (M.start_eq i) ▸ startmem _⟩
    obtain ⟨P,hp,hs,hf,hv,he⟩ := graphPath_concat_exists (O i) (J i)
      (M.start_eq i).symm h1
    let Q := positiveRiver_reverse (I i)
    obtain ⟨hqs,hqf,hqv,hqe⟩ := positiveRiver_reverse_support (I i)
    have hj : P.finish = Q.start := hf.trans ((hend i).trans hqs.symm)
    have h2 : P.vertexSet ∩ Q.vertexSet = {P.finish} := by
      rw [hv,hqv]
      apply subset_antisymm
      · rintro v ⟨ho|hk,hi⟩
        · exact (disjoint_left.mp (hB i i) ho hi).elim
        · exact (hsI i i v hi hk).trans hf.symm
      · exact singleton_subset_iff.mpr
          ⟨Or.inr (hf.symm ▸ finishmem _), (hf.trans (hend i)) ▸ finishmem _⟩
    obtain ⟨W,hw,hws,hwf,hwv,hwe⟩ := graphPath_concat_exists P Q hj h2
    have hlen : 2 ≤ W.length := by rw [hw,hp]; have := hlenO i; have := hlenJ i; omega
    have hImg := d.pathImage_of_exact_union P Q W hwv hwe
    have hQImg : d.pathImage Q = d.pathImage (I i) := by
      unfold LocalDrawing.pathImage
      rw [hqv,hqe]
    rw [d.pathImage_of_exact_union (O i) (J i) P hv he,hQImg] at hImg
    rw [hv,hqv] at hwv
    rw [he,hqe] at hwe
    exact ⟨W,hlen,hws.trans (hs.trans (B.outer_starts i)),
      hwf.trans (hqf.trans (B.inner_starts (B.perm.symm i))),hwv,hwe,hImg⟩
  choose P hlen hstart hfinish hV hE hImg using hbuild
  have hDis (i j : Fin cut.count) (hne : i ≠ j) :
      Disjoint ((P i).vertexSet \ {(P i).start,(P i).finish}) (P j).vertexSet := by
    apply disjoint_left.mpr
    rintro v ⟨hi,hex⟩ hj
    rw [hV] at hi hj
    rcases hi with (ho|hm)|hi <;> rcases hj with (ho'|hm')|hi'
    · exact disjoint_left.mp (B.outer_disjoint i j hne)
        ⟨ho,fun he => hex (Or.inl (he.trans ((B.outer_starts i).trans (hstart i).symm)))⟩ ho'
    · exact disjoint_left.mp (hoJ i j hne) ho hm'
    · exact disjoint_left.mp (hB i j) ho hi'
    · exact disjoint_left.mp (hoJ j i hne.symm) ho' hm
    · exact disjoint_left.mp ((R.rails_disjoint _ _ (B.chosen.injective.ne hne)).mono (M.vertex_support i) (M.vertex_support j)) hm hm'
    · exact disjoint_left.mp (hiJ j i hne.symm) hi' hm
    · exact disjoint_left.mp (hB j i) ho' hi
    · exact disjoint_left.mp (hiJ i j hne) hi hm'
    · exact disjoint_left.mp (B.inner_disjoint _ _ (B.perm.symm.injective.ne hne))
        ⟨hi,fun he => hex (Or.inr (he.trans ((B.inner_starts (B.perm.symm i)).trans (hfinish i).symm)))⟩ hi'
  exact ⟨P,fun i => ⟨hlen i,hstart i,hfinish i,hV i,hE i,hImg i⟩,hDis⟩

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverBilateralBridges.unordered_full_paths
