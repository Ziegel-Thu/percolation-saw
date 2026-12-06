import RepairCombedProtectedRecoverQuotient

open Set
namespace Q23.Repair
namespace ProtectedCycleEncoding

variable {G : FiniteMultigraph} {v u : Vertex} (D : ProtectedCycleEncoding G v u)

theorem cut_to_saw (C : GraphCycle G) (K : D.PaidCycle C) : Nonempty (D.Recovered C) := by
  classical
  obtain ⟨j,hj⟩ := K.closure_used
  obtain ⟨P,hs,ht,hPV,hPE⟩ := protected_cut_exact K.cycle j
  have hPE' : P.edgeSet = K.cycle.edgeSet \ {K.closureEdge} := hj ▸ hPE
  have orientation :
      (K.point P.start = v ∧ K.point P.finish = u) ∨
      (K.point P.start = u ∧ K.point P.finish = v) := by
    have hi := K.cycle.incidence j
    rw [hj, ← hs, ← ht] at hi
    have hsrc : K.point (K.graph.src K.closureEdge) = D.point (G.src D.closure) := by
      rw [K.point_src,K.closure_exact]
    have hdst : K.point (K.graph.dst K.closureEdge) = D.point (G.dst D.closure) := by
      rw [K.point_dst,K.closure_exact]
    have hc := D.closure_incidence
    change G.Incident D.closure D.ghost D.closure_start at hc
    have hcases :
        (K.point (K.graph.src K.closureEdge) = u ∧ K.point (K.graph.dst K.closureEdge) = v) ∨
        (K.point (K.graph.src K.closureEdge) = v ∧ K.point (K.graph.dst K.closureEdge) = u) := by
      rcases hc with h|h
      · exact Or.inl ⟨hsrc.trans ((congrArg D.point h.1).trans D.closure_finish_point),
          hdst.trans ((congrArg D.point h.2).trans D.closure_start_point)⟩
      · exact Or.inr ⟨hsrc.trans ((congrArg D.point h.1).trans D.closure_start_point),
          hdst.trans ((congrArg D.point h.2).trans D.closure_finish_point)⟩
    rcases hi with h|h
    · rw [h.1,h.2] at hcases
      exact hcases.elim (fun hz => Or.inl hz.symm) (fun hz => Or.inr hz.symm)
    · rw [h.1,h.2] at hcases
      exact hcases.elim Or.inr Or.inl
  have oriented : ∃ A : GraphPath K.graph, K.point A.start = v ∧ K.point A.finish = u ∧
      A.vertexSet = K.cycle.vertexSet ∧ A.edgeSet = K.cycle.edgeSet \ {K.closureEdge} := by
    rcases orientation with h|h
    · exact ⟨P,h.1,h.2,hPV,hPE'⟩
    · obtain ⟨F,_,hfs,hft,hfv,hfe⟩ := graphPath_reverse_exists P
      exact ⟨F,(congrArg K.point hfs).trans h.2,(congrArg K.point hft).trans h.1,
        hfv.trans hPV,hfe.trans hPE'⟩
  obtain ⟨A,ha,hb,hVA,hEA⟩ := oriented
  have label_exists (i : Fin A.length) :
      ∃ e : Edge, D.label (K.edgeLabel (A.edge i)) = some e := by
    have he : A.edge i ∈ K.cycle.edgeSet \ {K.closureEdge} :=
      hEA ▸ (show A.edge i ∈ A.edgeSet from ⟨i,rfl⟩)
    have hp : K.edgeLabel (A.edge i) ∈ C.edgeSet \ D.zero :=
      K.paid_exact ▸ (show K.edgeLabel (A.edge i) ∈ K.edgeLabel '' K.cycle.edgeSet from ⟨_,he.1,rfl⟩)
    exact (D.label_some_iff _).mpr ⟨hp.2,fun hn =>
      he.2 (K.edgeLabel.injective (hn.trans K.closure_exact.symm))⟩
  have step_pair (i : Fin A.length) {e : Edge}
      (he : D.label (K.edgeLabel (A.edge i)) = some e) :
      e.val = s(K.point (A.vertex i.castSucc),K.point (A.vertex i.succ)) := by
    have h := D.label_endpoints _ _ he
    rw [← K.point_src, ← K.point_dst] at h
    rcases A.incidence i with w|w
    · simpa only [w.1,w.2] using h
    · rw [w.1,w.2] at h
      exact h.trans Sym2.eq_swap
  let γ : SAW v A.length := {
    vertices := K.point ∘ A.vertex
    start := ha
    adjacent := fun i => by
      obtain ⟨e,he⟩ := label_exists i
      exact edge_endpoint_adj (step_pair i he)
    injective := by
      intro i j hij
      apply A.vertex_injective
      apply K.point_inj (_ : A.vertex i ∈ K.cycle.vertexSet)
        (_ : A.vertex j ∈ K.cycle.vertexSet) hij
      · exact hVA ▸ (show A.vertex i ∈ A.vertexSet from ⟨i,rfl⟩)
      · exact hVA ▸ (show A.vertex j ∈ A.vertexSet from ⟨j,rfl⟩) }
  have hstep (i : Fin A.length) {e : Edge}
      (he : D.label (K.edgeLabel (A.edge i)) = some e) :
      edgeOfAdjacent _ _ (γ.adjacent i) = e := Subtype.ext (step_pair i he).symm
  exact ⟨{
    walk := ⟨_,γ⟩
    finish := hb
    vertices := by
      change Set.range (K.point ∘ A.vertex) = D.point '' C.vertexSet
      rw [Set.range_comp, ← GraphPath.vertexSet, hVA, K.point_exact]
    edges := by
      ext e
      change e ∈ walkEdges γ ↔ e ∈ D.carried C
      simp only [walkEdges, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨f,hf⟩ := label_exists i
        have he : A.edge i ∈ K.cycle.edgeSet \ {K.closureEdge} :=
          hEA ▸ (show A.edge i ∈ A.edgeSet from ⟨i,rfl⟩)
        have hC : K.edgeLabel (A.edge i) ∈ C.edgeSet \ D.zero :=
          K.paid_exact ▸ (show K.edgeLabel (A.edge i) ∈ K.edgeLabel '' K.cycle.edgeSet from ⟨_,he.1,rfl⟩)
        exact ⟨_,hC.1,(hstep i hf).symm ▸ hf⟩
      · rintro ⟨f,hf,he⟩
        have hp := (D.label_some_iff f).mp ⟨e,he⟩
        have hx : f ∈ K.edgeLabel '' K.cycle.edgeSet :=
          K.paid_exact.symm ▸ (show f ∈ C.edgeSet \ D.zero from ⟨hf,hp.1⟩)
        obtain ⟨x,hx, rfl⟩ := hx
        have hx' : x ∈ A.edgeSet := hEA.symm ▸
          (show x ∈ K.cycle.edgeSet \ {K.closureEdge} from
            ⟨hx,fun hh => hp.2 ((congrArg K.edgeLabel hh).trans K.closure_exact)⟩)
        obtain ⟨i,hi⟩ := hx'
        exact ⟨i,hstep i ((congrArg K.edgeLabel hi).symm ▸ he)⟩
  }⟩

/-- Exact public recovery result, independently of embedding and geometry. -/
theorem recover : ∀ C : GraphCycle G, TerminalCycle G D.terminals C → Nonempty (D.Recovered C) :=
  D.recover_of_stages (D.contract_paid) (D.cut_to_saw)

end ProtectedCycleEncoding
end Q23.Repair
#print axioms Q23.Repair.ProtectedCycleEncoding.cut_to_saw
#print axioms Q23.Repair.ProtectedCycleEncoding.recover
