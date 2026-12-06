import RepairCombingCutCapArcCut

open Set
namespace Q23.Repair

private theorem cap_path_image_mono {G : FiniteMultigraph} (d : LocalDrawing G)
    (P Q : GraphPath G) (hV : P.vertexSet ⊆ Q.vertexSet) (hE : P.edgeSet ⊆ Q.edgeSet) :
    d.pathImage P ⊆ d.pathImage Q := by
  rintro x (⟨v,hv,rfl⟩ | h)
  · exact Or.inl ⟨v,hV hv,rfl⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp h
    have hh : ∃ (_ : e ∈ P.edgeSet), x ∈ d.edgeImage e := mem_iUnion.mp he
    obtain ⟨he,h⟩ := hh
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hE he,h⟩⟩)

private theorem cap_path_edge_ends {G : FiniteMultigraph} (P : GraphPath G)
    (e : G.Edge) (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with h | h
  · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
  · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

private theorem cap_path_length_one_of_edge_between_ends {G : FiniteMultigraph}
    (P : GraphPath G) (i : Fin P.length)
    (hl : P.vertex i.castSucc ∈ ({P.start,P.finish} : Set G.Vertex))
    (hr : P.vertex i.succ ∈ ({P.start,P.finish} : Set G.Vertex)) :
    P.length = 1 := by
  have hli : i.val = 0 := by
    rcases hl with h | h
    · exact congrArg Fin.val (P.vertex_injective h)
    · have hh := congrArg Fin.val (P.vertex_injective (mem_singleton_iff.mp h))
      change i.val=P.length at hh
      have := i.isLt
      omega
  have hri : i.val+1=P.length := by
    rcases hr with h | h
    · have hh := congrArg Fin.val (P.vertex_injective h)
      change i.val+1=0 at hh
      omega
    · exact congrArg Fin.val (P.vertex_injective (mem_singleton_iff.mp h))
  omega

/-- A clear shortcut with the same endpoints cannot share a physical edge
with a complementary path having a proper interior vertex. -/
private theorem cap_shortcut_edge_disjoint_of_clear {G : FiniteMultigraph}
    (P Q : GraphPath G) (hs : Q.start = P.finish) (hf : Q.finish = P.start)
    (hnt : (P.vertexSet \ {P.start,P.finish}).Nonempty)
    (hclear : Disjoint (Q.vertexSet \ {Q.start,Q.finish}) P.vertexSet) :
    Disjoint P.edgeSet Q.edgeSet := by
  apply Set.disjoint_left.mpr
  rintro e ⟨i,rfl⟩ he
  obtain ⟨h₁,h₂⟩ := cap_path_edge_ends Q _ he
  have hends (v : G.Vertex) (hP : v ∈ P.vertexSet) (hQ : v ∈ Q.vertexSet) :
      v ∈ ({P.start,P.finish} : Set G.Vertex) := by
    by_contra hn
    apply Set.disjoint_left.mp hclear ⟨hQ,?_⟩ hP
    rw [hs,hf,Set.pair_comm]
    exact hn
  have hlen : P.length = 1 := by
    apply cap_path_length_one_of_edge_between_ends P i
    · rcases P.incidence i with h | h
      · exact hends _ ⟨_,rfl⟩ (h.1 ▸ h₁)
      · exact hends _ ⟨_,rfl⟩ (h.2 ▸ h₂)
    · rcases P.incidence i with h | h
      · exact hends _ ⟨_,rfl⟩ (h.2 ▸ h₂)
      · exact hends _ ⟨_,rfl⟩ (h.1 ▸ h₁)
  obtain ⟨v,⟨j,rfl⟩,hv⟩ := hnt
  have hix : j = 0 ∨ j = Fin.last P.length := by
    by_cases h : j.val = 0
    · exact Or.inl (Fin.ext h)
    · right
      apply Fin.ext
      have := j.isLt
      change j.val=P.length
      omega
  rcases hix with rfl | rfl
  · exact hv (Or.inl rfl)
  · exact hv (Or.inr rfl)

private theorem cap_shortcut_of_ordered_old_path
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a) (T : Set G.Vertex) (S : GraphCycle G)
    (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (p : AnnularActivePiece R hw S) (B : JordanDisk)
    (hStarts : (p.val.path S).start ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hFinishes : (p.val.path S).finish ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hB : A.drawing.pathImage (p.val.path S) ⊆ B.boundary)
    (j : Fin a) (hj : 0 < j.val ∧ j.val+1 < a)
    (hout : ((R.circle j).disk.boundary ∩ B.closedDiskᶜ).Nonempty)
    (Q : GraphPath G) (hq : 0 < Q.length) (hQE : Q.edgeSet ⊆ (R.circle j).cycle.edgeSet)
    (hQV : Q.vertexSet ⊆ (R.circle j).cycle.vertexSet)
    (hQ : A.drawing.pathInterior Q ⊆ B.openDisk)
    (hclear : Disjoint (Q.vertexSet \ {Q.start,Q.finish}) S.vertexSet)
    (u v : Fin S.length) (hu : S.vertex u ∈ (p.val.path S).vertexSet)
    (hv : S.vertex v ∈ (p.val.path S).vertexSet)
    (hs : Q.start = S.vertex u) (hf : Q.finish = S.vertex v)
    (horder : cycleForwardDistance S.length p.val.left u < cycleForwardDistance S.length p.val.left v) :
    ∃ S' : GraphCycle G, TerminalCycle G T S' ∧
      annularPaidEdgeCount (annularWorkZeroEdges R) S' < annularPaidEdgeCount (annularWorkZeroEdges R) S := by
  let d := A.drawing
  have hne : u ≠ v := fun h => by rw [h] at horder; exact (lt_irrefl _) horder
  obtain ⟨M,P,hm,hp,hMs,hMf,hPs,hPf,hE,hdis,hV,hMV,hME⟩ :=
    p.val.exists_inner_cycle_cut S u v hne hu hv horder
  have hPsub : P.vertexSet ⊆ S.vertexSet := hV ▸ subset_union_right
  have hMsub := cap_path_image_mono d M _ hMV hME
  have hmb : d.pathImage M ⊆ B.boundary := hMsub.trans hB
  have hMClosed : d.pathImage M ⊆ B.closedDisk := fun _ h =>
    (B.boundary_eq_closed_sdiff_open ▸ hmb h).1
  have hPterm : T ⊆ P.vertexSet := by
    intro t ht
    have ht' := hST ht
    rw [← hV] at ht'
    refine ht'.resolve_left ?_
    intro hvt
    have hpv : d.vertexPoint t ∈ d.pathImage (p.val.path S) := Or.inl ⟨t,hMV hvt,rfl⟩
    have hall : R.toWeakRailedAnnulus.trimOpen 1 hw ⊆ A.closedRegion := by
      let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
      let I := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
      let first : Fin a := ⟨0,by omega⟩
      let last : Fin a := ⟨a-1,by omega⟩
      have he : I.val < last.val := by dsimp [I,last,WeakRailedAnnulus.trimInnerIndex]; omega
      have hb : A.inner.closedDisk ⊆ (R.circle I).disk.openDisk := by
        rw [← R.inner_boundary last (by dsimp [last]; omega)]
        exact R.nested I last he
      intro x hx
      have hh : (R.circle O).disk.closedDisk ⊆ A.outer.openDisk := by
        have he : first.val < O.val := by dsimp [first,O,WeakRailedAnnulus.trimOuterIndex]; omega
        exact (R.nested first O he).trans
          (JordanDisk.openDisk_subset_of_closedDisk_subset (R.outer_boundary first rfl).le)
      exact ⟨combing_openDisk_subset_closedDisk _ (hh (combing_openDisk_subset_closedDisk _ hx.1)),
        fun h => hx.2 (combing_openDisk_subset_closedDisk _ (hb (combing_openDisk_subset_closedDisk _ h)))⟩
    by_cases hI : d.vertexPoint t ∈ d.pathInterior (p.val.path S)
    · exact hTout t ht (hall ((p.geometry R hw S).2 hI))
    · have hh : d.vertexPoint t ∈ ({d.vertexPoint (p.val.path S).start,
          d.vertexPoint (p.val.path S).finish} : Set Plane) := by
        by_contra hn
        exact hI ⟨hpv,hn⟩
      apply hTout t ht
      apply R.circles_in_annulus (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
      rcases hh with h | h
      · exact Or.inl ⟨_,hStarts,h.symm⟩
      · exact Or.inl ⟨_,hFinishes,(mem_singleton_iff.mp h).symm⟩
  have hTproper : (P.vertexSet \ {P.start,P.finish}).Nonempty := by
    obtain ⟨t,ht⟩ := hT
    refine ⟨t,hPterm ht,?_⟩
    rintro (h | h)
    · exact hTout t ht (R.circles_in_annulus j (Or.inl ⟨_,hQV ⟨Fin.last _,rfl⟩,
        congrArg d.vertexPoint (hf.trans (hPs.symm.trans h.symm))⟩))
    · exact hTout t ht (R.circles_in_annulus j (Or.inl ⟨_,hQV ⟨0,rfl⟩,
        congrArg d.vertexPoint (hs.trans (hPf.symm.trans h.symm))⟩))
  have hMclear : Disjoint (Q.vertexSet \ {Q.start,Q.finish}) P.vertexSet :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hclear h₁ (hPsub h₂)
  have hPE := cap_shortcut_edge_disjoint_of_clear P Q (hs.trans hPf.symm) (hf.trans hPs.symm) hTproper hMclear
  have hQclosed : d.pathImage Q ⊆ B.closedDisk := by
    intro x hx
    by_cases hh : x ∈ ({d.vertexPoint Q.start,d.vertexPoint Q.finish} : Set Plane)
    · rcases hh with h | h
      · have hv' : x ∈ d.pathImage M :=
          Or.inl ⟨M.start,⟨0,rfl⟩,(congrArg d.vertexPoint (hMs.trans hs.symm)).trans h.symm⟩
        exact hMClosed hv'
      · have hv' : x ∈ d.pathImage M :=
          Or.inl ⟨M.finish,⟨Fin.last _,rfl⟩,
            (congrArg d.vertexPoint (hMf.trans hf.symm)).trans (mem_singleton_iff.mp h).symm⟩
        exact hMClosed hv'
    · exact combing_openDisk_subset_closedDisk _ (hQ ⟨hx,hh⟩)
  have hMQV : M.vertexSet ∩ Q.vertexSet ⊆ {M.start,M.finish} := by
    intro x hx
    by_contra hn
    have hh : d.vertexPoint x ∈ d.pathInterior Q := by
      refine ⟨Or.inl ⟨x,hx.2,rfl⟩,?_⟩
      rintro (h | h)
      · exact hn (Or.inl ((d.vertex_injective h).trans (hs.trans hMs.symm)))
      · exact hn (Or.inr ((d.vertex_injective (mem_singleton_iff.mp h)).trans (hf.trans hMf.symm)))
    have hb' := hmb (Or.inl ⟨x,hx.1,rfl⟩)
    rw [B.boundary_eq_closed_sdiff_open] at hb'
    exact hb'.2 (hQ hh)
  have hMQE : Disjoint M.edgeSet Q.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e heM heQ
    have hl := (R.circle j).edges_local (hQE heQ)
    let t : UnitInterval := ⟨1/2,by norm_num⟩
    have ht₀ : t ≠ intervalZero := fun h => by
      have hh := congrArg Subtype.val h
      norm_num [t,intervalZero] at hh
    have ht₁ : t ≠ intervalOne := fun h => by
      have hh := congrArg Subtype.val h
      norm_num [t,intervalOne] at hh
    let x := d.edgeArc e hl t
    have hxE : x ∈ d.edgeImage e := mem_iUnion.mpr ⟨hl,t,rfl⟩
    have hxQ : x ∈ d.pathInterior Q := by
      refine ⟨Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨heQ,hxE⟩⟩),?_⟩
      rintro (h | h)
      · exact d.arc_avoids_vertices e hl t ht₀ ht₁ _ h
      · exact d.arc_avoids_vertices e hl t ht₀ ht₁ _ (mem_singleton_iff.mp h)
    have hxB := hmb (Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨heM,hxE⟩⟩))
    rw [B.boundary_eq_closed_sdiff_open] at hxB
    exact hxB.2 (hQ hxQ)
  obtain ⟨Qr,hQr,hRs,hRf,hRV,hRE⟩ := graphPath_reverse_exists Q
  have hQrClosed : d.pathImage Qr ⊆ B.closedDisk := by
    unfold LocalDrawing.pathImage
    rw [hRV,hRE]
    exact hQclosed
  have hMqV : M.vertexSet ∩ Qr.vertexSet ⊆ {M.start,M.finish} := hRV.symm ▸ hMQV
  have hMqE : Disjoint M.edgeSet Qr.edgeSet := hRE.symm ▸ hMQE
  have hpaid := annular_cap_subarc_has_paid_edge R j B M Qr hm
    (hQr.symm ▸ hq) (fun h => hne (S.vertex_injective (hMs.symm.trans (h.trans hMf))))
    (hRs.trans (hf.trans hMf.symm)) (hRf.trans (hs.trans hMs.symm))
    (hMs.symm ▸ (hs ▸ hQV ⟨0,rfl⟩)) (hRE.symm ▸ hQE)
    hMqV hMqE hMClosed hQrClosed hout
  exact annular_terminal_cycle_shortcut_of_clear_zero_path T (annularWorkZeroEdges R)
    S M P Q hp hq (fun h => hne (S.vertex_injective (hPf.symm.trans (h.symm.trans hPs))))
    (hs.trans hPf.symm) (hf.trans hPs.symm) hPsub hE hdis hPterm hclear hPE
    (fun _ h => mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hQE h⟩⟩) hpaid

private theorem cap_step_dist_inj {n : ℕ} (o u v : Fin n)
    (h : cycleForwardDistance n o u = cycleForwardDistance n o v) : u = v := by
  have hcases (a b : Fin n) : cycleForwardDistance n a b =
      if a.val ≤ b.val then b.val-a.val else b.val+n-a.val := by
    unfold cycleForwardDistance
    split_ifs with h
    · have heq : b.val+n-a.val = n+(b.val-a.val) := by omega
      rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt (by have := b.isLt; omega)]
    · rw [Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)]
  apply Fin.ext
  have := o.isLt
  have := u.isLt
  have := v.isLt
  simp only [hcases] at h
  split_ifs at h <;> omega

/-- The actual preceding-row shortcut inside the ordinary cap has a true
source vertex in its open interior. The contradiction uses the original
terminal cycle's zero-cost minimum, without quotient assumptions. -/
theorem AnnularActivePiece.shortcut_has_internal_source_vertex_of_minimum
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a) (T : Set G.Vertex) (S : GraphCycle G)
    (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (p : AnnularActivePiece R hw S) (B : JordanDisk)
    (hStarts : (p.val.path S).start ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hFinishes : (p.val.path S).finish ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hB : A.drawing.pathImage (p.val.path S) ⊆ B.boundary)
    (j : Fin a) (hj : 0 < j.val ∧ j.val+1 < a)
    (hout : ((R.circle j).disk.boundary ∩ B.closedDiskᶜ).Nonempty)
    (Q : GraphPath G) (hq : 0 < Q.length) (hQE : Q.edgeSet ⊆ (R.circle j).cycle.edgeSet)
    (hQV : Q.vertexSet ⊆ (R.circle j).cycle.vertexSet)
    (hQ : A.drawing.pathInterior Q ⊆ B.openDisk)
    (hs : Q.start ∈ (p.val.path S).vertexSet)
    (hf : Q.finish ∈ (p.val.path S).vertexSet) :
    ((Q.vertexSet \ {Q.start,Q.finish}) ∩ S.vertexSet).Nonempty := by
  by_contra hn
  have hclear : Disjoint (Q.vertexSet \ {Q.start,Q.finish}) S.vertexSet :=
    Set.disjoint_left.mpr fun v h hv => hn ⟨v,h,hv⟩
  obtain ⟨u,hu⟩ := p.val.path_vertexSet_subset S hs
  obtain ⟨v,hv⟩ := p.val.path_vertexSet_subset S hf
  have hne : u ≠ v := by
    intro h
    have he : Q.start = Q.finish := hu.symm.trans ((congrArg S.vertex h).trans hv)
    have h' := congrArg Fin.val (Q.vertex_injective he)
    change 0=Q.length at h'
    omega
  have hdis : cycleForwardDistance S.length p.val.left u ≠
      cycleForwardDistance S.length p.val.left v := fun h => hne (cap_step_dist_inj p.val.left u v h)
  rcases lt_or_gt_of_ne hdis with horder | horder
  · obtain ⟨C,hC,hlt⟩ := cap_shortcut_of_ordered_old_path R hw T S hT hST hTout p B
      hStarts hFinishes hB j hj hout Q hq hQE hQV hQ hclear u v (hu.symm ▸ hs) (hv.symm ▸ hf)
      hu.symm hv.symm horder
    exact (not_lt_of_ge (hmin C hC)) hlt
  · obtain ⟨Qr,hQr,hRs,hRf,hRV,hRE⟩ := graphPath_reverse_exists Q
    have hQrInt : A.drawing.pathInterior Qr = A.drawing.pathInterior Q := by
      unfold LocalDrawing.pathInterior LocalDrawing.pathImage
      rw [hRV,hRE,hRs,hRf,Set.pair_comm]
    have hrclear : Disjoint (Qr.vertexSet \ {Qr.start,Qr.finish}) S.vertexSet := by
      rw [hRV,hRs,hRf,Set.pair_comm]
      exact hclear
    obtain ⟨C,hC,hlt⟩ := cap_shortcut_of_ordered_old_path R hw T S hT hST hTout p B
      hStarts hFinishes hB j hj hout Qr (hQr.symm ▸ hq) (hRE.symm ▸ hQE) (hRV.symm ▸ hQV)
      (hQrInt.symm ▸ hQ) hrclear v u (hv.symm ▸ hf) (hu.symm ▸ hs)
      (hRs.trans hv.symm) (hRf.trans hu.symm) horder
    exact (not_lt_of_ge (hmin C hC)) hlt

#print axioms cap_shortcut_of_ordered_old_path
#print axioms AnnularActivePiece.shortcut_has_internal_source_vertex_of_minimum
end Q23.Repair
