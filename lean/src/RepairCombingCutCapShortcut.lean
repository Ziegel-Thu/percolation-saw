import RepairCombingCutCapDescent

open Set
namespace Q23.Repair

/-- The annular cost charges every actual cycle edge not on a work row. -/
noncomputable def annularPaidEdgeCount {G : FiniteMultigraph} (zero : Set G.Edge)
    (S : GraphCycle G) : ℕ := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  exact (Finset.univ.filter fun e => e ∈ S.edgeSet ∧ e ∉ zero).card

theorem exists_annular_cheapest_terminal_cycle
    {G : FiniteMultigraph} (T : Set G.Vertex) (zero : Set G.Edge)
    (hex : ∃ S : GraphCycle G, TerminalCycle G T S) :
    ∃ S : GraphCycle G, TerminalCycle G T S ∧
      ∀ Q : GraphCycle G, TerminalCycle G T Q → annularPaidEdgeCount zero S ≤ annularPaidEdgeCount zero Q := by
  classical
  have hcost : ∃ k : ℕ, ∃ S : GraphCycle G, TerminalCycle G T S ∧
      annularPaidEdgeCount zero S = k := by
    obtain ⟨S,hS⟩ := hex
    exact ⟨annularPaidEdgeCount zero S,S,hS,rfl⟩
  obtain ⟨S,hS,he⟩ := Nat.find_spec hcost
  refine ⟨S,hS,fun Q hQ => ?_⟩
  rw [he]
  exact Nat.find_min' hcost ⟨Q,hQ,rfl⟩

private theorem annular_subset_cycle_cost_of_paid_edge_removed
    {G : FiniteMultigraph} (zero : Set G.Edge) (S Q : GraphCycle G)
    (hsub : Q.edgeSet \ zero ⊆ S.edgeSet \ zero)
    (hpaid : ∃ e ∈ S.edgeSet \ zero, e ∉ Q.edgeSet) :
    annularPaidEdgeCount zero Q < annularPaidEdgeCount zero S := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  unfold annularPaidEdgeCount
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro e he
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at he ⊢
    exact hsub he
  · intro h
    obtain ⟨e,he,hq⟩ := hpaid
    have hS : e ∈ Finset.univ.filter (fun e => e ∈ S.edgeSet ∧ e ∉ zero) := by
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using (show e ∈ S.edgeSet ∧ e ∉ zero from he)
    have hh : e ∈ Finset.univ.filter (fun e => e ∈ Q.edgeSet ∧ e ∉ zero) := h.symm ▸ hS
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hh
    exact hq hh.1

/-- Replace a paid original forward arc by a clear zero-cost shortcut.
The complementary ORIGINAL path is preserved, and no abstract graph
contraction or charging argument is smuggled into the substitution. -/
theorem annular_terminal_cycle_shortcut_of_clear_zero_path
    {G : FiniteMultigraph} (T : Set G.Vertex) (zero : Set G.Edge)
    (S : GraphCycle G) (M P Q : GraphPath G)
    (hp : 0 < P.length) (hq : 0 < Q.length) (hne : P.start ≠ P.finish)
    (hQstart : Q.start = P.finish) (hQfinish : Q.finish = P.start)
    (hP : P.vertexSet ⊆ S.vertexSet)
    (hCover : M.edgeSet ∪ P.edgeSet = S.edgeSet)
    (hSep : Disjoint M.edgeSet P.edgeSet)
    (hT : T ⊆ P.vertexSet)
    (hclear : Disjoint (Q.vertexSet \ {Q.start,Q.finish}) S.vertexSet)
    (hE : Disjoint P.edgeSet Q.edgeSet)
    (hQzero : Q.edgeSet ⊆ zero)
    (hpaid : ∃ e ∈ M.edgeSet, e ∉ zero) :
    ∃ S' : GraphCycle G, TerminalCycle G T S' ∧
      annularPaidEdgeCount zero S' < annularPaidEdgeCount zero S := by
  have hI : P.vertexSet ∩ Q.vertexSet ⊆ {P.start,P.finish} := by
    intro v hv
    by_contra hn
    apply Set.disjoint_left.mp hclear _ (hP hv.1)
    refine ⟨hv.2,?_⟩
    rw [hQstart,hQfinish,Set.pair_comm]
    exact hn
  obtain ⟨S',hV,hE'⟩ := graphCycle_of_two_paths P Q hp hq hne hQstart hQfinish hI hE
  refine ⟨S',fun v hv => hV.symm ▸ Or.inl (hT hv),?_⟩
  apply annular_subset_cycle_cost_of_paid_edge_removed
  · rintro e ⟨he,hn⟩
    rw [hE'] at he
    rcases he with he | he
    · exact ⟨hCover ▸ Or.inr he,hn⟩
    · exact (hn (hQzero he)).elim
  · obtain ⟨e,he,hn⟩ := hpaid
    refine ⟨e,⟨hCover ▸ Or.inl he,hn⟩,?_⟩
    rw [hE']
    rintro (h | h)
    · exact Set.disjoint_left.mp hSep he h
    · exact hn (hQzero h)

#print axioms exists_annular_cheapest_terminal_cycle
#print axioms annular_terminal_cycle_shortcut_of_clear_zero_path

private theorem two_cycle_edge_endpoints {G : FiniteMultigraph} (S : GraphCycle G)
    (e : G.Edge) (he : e ∈ S.edgeSet) : G.src e ∈ S.vertexSet ∧ G.dst e ∈ S.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases S.incidence i with h | h
  · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
  · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

private theorem cycle_has_two_incident_edges {G : FiniteMultigraph} (S : GraphCycle G)
    (v : G.Vertex) (hv : v ∈ S.vertexSet) :
    ∃ e ∈ S.edgeSet, ∃ f ∈ S.edgeSet, e ≠ f ∧ G.IncidentAt e v ∧ G.IncidentAt f v := by
  obtain ⟨i,rfl⟩ := hv
  let j := cyclePrevious S.length (by have := S.length_ge_two; omega) i
  have heq : cycleNext S.length (by have := S.length_ge_two; omega) j = i := by
    apply Fin.ext
    change ((i.val+S.length-1)%S.length+1)%S.length = i.val
    rw [Nat.mod_add_mod]
    have e : i.val+S.length-1+1 = i.val+S.length := by have := S.length_ge_two; omega
    rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  have hne : i ≠ j := by
    intro h
    -- The fixed-point equation for successor is impossible on this cycle.
    have hfix : cycleNext S.length (by have := S.length_ge_two; omega) i = i := by
      calc
        _ = cycleNext S.length (by have := S.length_ge_two; omega) j := congrArg _ h
        _ = j := heq.trans h
        _ = i := h.symm
    have hh := congrArg Fin.val hfix
    change (i.val+1)%S.length = i.val at hh
    by_cases hsmall : i.val+1 < S.length
    · rw [Nat.mod_eq_of_lt hsmall] at hh
      omega
    · have he : i.val+1=S.length := by have := i.isLt; omega
      rw [he,Nat.mod_self] at hh
      have := S.length_ge_two
      omega
  refine ⟨S.edge i,⟨i,rfl⟩,S.edge j,⟨j,rfl⟩,fun h => hne (S.edge_injective h),?_,?_⟩
  · rcases S.incidence i with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  · have h := S.incidence j
    rw [heq] at h
    exact h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

/-- A simple cycle contained edge-for-edge in a simple cycle has exactly its
physical edge set, even if the ambient multigraph has many additional
vertices. This is not a spanning assumption. -/
theorem graphCycle_edgeSet_eq_of_edgeSet_subset
    {G : FiniteMultigraph} (L S : GraphCycle G) (hsub : L.edgeSet ⊆ S.edgeSet) :
    L.edgeSet = S.edgeSet := by
  have edgeStep (v : G.Vertex) (hv : v ∈ L.vertexSet)
      (e : G.Edge) (he : e ∈ S.edgeSet) (hvE : G.IncidentAt e v) : e ∈ L.edgeSet := by
    obtain ⟨f,hf,g,hg,hne,hfV,hgV⟩ := cycle_has_two_incident_edges L v hv
    have hfS := two_cycle_edge_endpoints S f (hsub hf)
    have hvS : v ∈ S.vertexSet :=
      hfV.elim (fun h => h ▸ hfS.1) (fun h => h ▸ hfS.2)
    obtain ⟨i,rfl⟩ := hvS
    have hf' := graphCycle_incident_edge_is_prev_or_next S i f (hsub hf) hfV
    have hg' := graphCycle_incident_edge_is_prev_or_next S i g (hsub hg) hgV
    have he' := graphCycle_incident_edge_is_prev_or_next S i e he hvE
    rcases hf' with h₁ | h₁ <;> rcases hg' with h₂ | h₂
    · exact (hne (h₁.trans h₂.symm)).elim
    · exact he'.elim (fun h => (h₁.trans h.symm) ▸ hf) (fun h => (h₂.trans h.symm) ▸ hg)
    · exact he'.elim (fun h => (h₂.trans h.symm) ▸ hg) (fun h => (h₁.trans h.symm) ▸ hf)
    · exact (hne (h₁.trans h₂.symm)).elim
  have hv₀ : ∃ i : Fin S.length, S.vertex i ∈ L.vertexSet := by
    let j : Fin L.length := ⟨0,by have := L.length_ge_two; omega⟩
    have he : L.edge j ∈ S.edgeSet := hsub ⟨j,rfl⟩
    obtain ⟨v,hv⟩ := (two_cycle_edge_endpoints S _ he).1
    exact ⟨v,hv.symm ▸ (two_cycle_edge_endpoints L (L.edge j) ⟨j,rfl⟩).1⟩
  obtain ⟨i,hi⟩ := hv₀
  have hVert (j : Fin S.length) : S.vertex j ∈ L.vertexSet := by
    by_cases h : i = j
    · exact h ▸ hi
    obtain ⟨P,_,_,hp,hq,_,he⟩ := graphCycle_forward_arc S i j h
    have H (k : Fin (P.length+1)) : P.vertex k ∈ L.vertexSet := by
      induction k using Fin.induction with
      | zero =>
        change P.start ∈ L.vertexSet
        rwa [hp]
      | succ k ih =>
        have hps : P.edge k ∈ S.edgeSet := by
          have hp' : P.edge k ∈ P.edgeSet := ⟨k,rfl⟩
          rw [he] at hp'
          obtain ⟨j,hj,_⟩ := hp'
          exact ⟨j,hj.symm⟩
        have inc := P.incidence k
        have hIn := edgeStep _ ih _ hps
          (inc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
        have hEnd := two_cycle_edge_endpoints L _ hIn
        exact inc.elim (fun h => h.2 ▸ hEnd.2) (fun h => h.1 ▸ hEnd.1)
    have h' := H (Fin.last P.length)
    change P.finish ∈ L.vertexSet at h'
    rwa [hq] at h'
  refine Subset.antisymm hsub ?_
  rintro e ⟨j,rfl⟩
  exact edgeStep _ (hVert j) _ ⟨j,rfl⟩
    ((S.incidence j).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))

#print axioms graphCycle_edgeSet_eq_of_edgeSet_subset
/-- Zero-cost support is the union of actual work-row edge identities. -/
def annularWorkZeroEdges {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) : Set G.Edge :=
  ⋃ i : Fin a, ⋃ (_ : 0 < i.val ∧ i.val+1 < a), (R.circle i).cycle.edgeSet

/-- A zero-only path starting on a work row cannot jump to another work
row, since the given row supports are vertex-disjoint. -/
theorem annular_zero_path_stays_on_row {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (j : Fin a)
    (P : GraphPath G) (hs : P.start ∈ (R.circle j).cycle.vertexSet)
    (hzero : P.edgeSet ⊆ annularWorkZeroEdges R) : P.edgeSet ⊆ (R.circle j).cycle.edgeSet := by
  have step (i : Fin P.length) (h : P.vertex i.castSucc ∈ (R.circle j).cycle.vertexSet) :
      P.edge i ∈ (R.circle j).cycle.edgeSet ∧ P.vertex i.succ ∈ (R.circle j).cycle.vertexSet := by
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hzero ⟨i,rfl⟩)
    obtain ⟨_,he⟩ := mem_iUnion.mp hl
    obtain ⟨h₁,h₂⟩ := two_cycle_edge_endpoints (R.circle l).cycle _ he
    rcases P.incidence i with hh | hh
    · have hj : l = j := by
        by_contra hn
        exact Set.disjoint_left.mp (R.circle_vertices_disjoint l j hn) (hh.1 ▸ h₁) h
      exact ⟨hj ▸ he,hj ▸ (hh.2 ▸ h₂)⟩
    · have hj : l = j := by
        by_contra hn
        exact Set.disjoint_left.mp (R.circle_vertices_disjoint l j hn) (hh.2 ▸ h₂) h
      exact ⟨hj ▸ he,hj ▸ (hh.1 ▸ h₁)⟩
  have hv (i : Fin (P.length+1)) : P.vertex i ∈ (R.circle j).cycle.vertexSet := by
    induction i using Fin.induction with
    | zero => exact hs
    | succ i hi => exact (step i hi).2
  rintro _ ⟨i,rfl⟩
  exact (step i (hv i.castSucc)).1

/-- Quantitative descent's paid-edge input. If the part of the old mountain
between the two shortcut endpoints were all free, it and the exact free
row shortcut would exhaust that row. This conflicts with its actual point
outside the ordinary cap disk. -/
theorem annular_cap_subarc_has_paid_edge
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (j : Fin a) (B : JordanDisk)
    (M Q : GraphPath G) (hm : 0 < M.length) (hq : 0 < Q.length) (hne : M.start ≠ M.finish)
    (hs : Q.start = M.finish) (hf : Q.finish = M.start)
    (hstart : M.start ∈ (R.circle j).cycle.vertexSet)
    (hQ : Q.edgeSet ⊆ (R.circle j).cycle.edgeSet)
    (hV : M.vertexSet ∩ Q.vertexSet ⊆ {M.start,M.finish})
    (hE : Disjoint M.edgeSet Q.edgeSet)
    (hMclosed : A.drawing.pathImage M ⊆ B.closedDisk)
    (hQclosed : A.drawing.pathImage Q ⊆ B.closedDisk)
    (hout : ((R.circle j).disk.boundary ∩ B.closedDiskᶜ).Nonempty) :
    ∃ e ∈ M.edgeSet, e ∉ annularWorkZeroEdges R := by
  by_contra! hz
  have hM := annular_zero_path_stays_on_row R j M hstart hz
  obtain ⟨L,hLV,hLE⟩ := graphCycle_of_two_paths M Q hm hq hne hs hf hV hE
  have hsub : L.edgeSet ⊆ (R.circle j).cycle.edgeSet := by rw [hLE]; exact union_subset hM hQ
  have he := graphCycle_edgeSet_eq_of_edgeSet_subset L (R.circle j).cycle hsub
  have hv : (R.circle j).cycle.vertexSet ⊆ L.vertexSet := by
    rintro _ ⟨i,rfl⟩
    have hh : (R.circle j).cycle.edge i ∈ L.edgeSet := he.symm ▸ ⟨i,rfl⟩
    obtain ⟨h₁,h₂⟩ := two_cycle_edge_endpoints L _ hh
    rcases (R.circle j).cycle.incidence i with h | h
    · exact h.1 ▸ h₁
    · exact h.2 ▸ h₂
  have hB : A.drawing.cycleImage (R.circle j).cycle ⊆ B.closedDisk := by
    intro x hx
    rcases hx with ⟨v,hv',rfl⟩ | h
    · have hh := hv hv'
      rw [hLV] at hh
      rcases hh with h | h
      · exact hMclosed (Or.inl ⟨v,h,rfl⟩)
      · exact hQclosed (Or.inl ⟨v,h,rfl⟩)
    · obtain ⟨e,he'⟩ := mem_iUnion.mp h
      have hh : ∃ (_ : e ∈ (R.circle j).cycle.edgeSet), x ∈ A.drawing.edgeImage e := mem_iUnion.mp he'
      obtain ⟨he',hx'⟩ := hh
      rw [← he,hLE] at he'
      rcases he' with he' | he'
      · exact hMclosed (Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he',hx'⟩⟩))
      · exact hQclosed (Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he',hx'⟩⟩))
  obtain ⟨x,hx,hx'⟩ := hout
  exact hx' (hB ((R.circle j).image_eq_boundary.symm ▸ hx))

#print axioms annular_zero_path_stays_on_row
#print axioms annular_cap_subarc_has_paid_edge
end Q23.Repair
