import RepairCombedProtectedRecoverCut

open Set
namespace Q23.Repair

namespace ProtectedCycleEncoding

variable {G : FiniteMultigraph} {v u : Vertex} (D : ProtectedCycleEncoding G v u)

private theorem two_distinct_edges (C : GraphCycle G) {x : G.Vertex} (hx : x ∈ C.vertexSet) :
    ∃ f ∈ C.edgeSet, ∃ g ∈ C.edgeSet, f ≠ g ∧ G.IncidentAt f x ∧ G.IncidentAt g x := by
  obtain ⟨i,rfl⟩ := hx
  let p : Fin C.length := ⟨if i.val = 0 then C.length-1 else i.val-1, by
    have h₁ := i.isLt
    have h₂ := C.length_ge_two
    split <;> omega⟩
  have hprev : cycleNext C.length (by have := C.length_ge_two; omega) p = i := by
    apply Fin.ext
    change (p.val+1)%C.length = i.val
    have h₁ := i.isLt
    have h₂ := C.length_ge_two
    by_cases h : i.val = 0
    · have hp : p.val+1 = C.length := by simp [p,h]; omega
      rw [hp,Nat.mod_self,h]
    · have hp : p.val+1 = i.val := by simp [p,h]; omega
      rw [hp,Nat.mod_eq_of_lt h₁]
  refine ⟨C.edge i,⟨i,rfl⟩,C.edge p,⟨p,rfl⟩,?_,?_,?_⟩
  · intro he
    have hi := congrArg Fin.val (C.edge_injective he)
    have hn := C.length_ge_two
    change i.val = (if i.val = 0 then C.length-1 else i.val-1) at hi
    split at hi <;> omega
  · exact (C.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  · rw [← hprev]
    exact (C.incidence p).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

theorem halves_used (C : GraphCycle G) (hC : TerminalCycle G D.terminals C)
    (x : G.Vertex) (hx : x ∉ D.physical) :
    D.half x hx ∈ C.edgeSet ∧ D.paid x hx ∈ C.edgeSet := by
  obtain ⟨f,hf,g,hg,hne,hfx,hgx⟩ := two_distinct_edges C (hC hx)
  rcases D.degree_two x hx f hfx with rfl | rfl <;>
    rcases D.degree_two x hx g hgx with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨hf,hg⟩
  · exact ⟨hg,hf⟩
  · exact (hne rfl).elim

theorem paid_used (C : GraphCycle G) (hC : TerminalCycle G D.terminals C)
    (x : G.Vertex) (hx : x ∉ D.physical) :
    D.paid x hx ∈ C.edgeSet := (D.halves_used C hC x hx).2

theorem physical_owner (x : G.Vertex) (hx : x ∈ D.physical) : D.owner x = x :=
  D.point_inj (D.owner_physical x) hx (D.owner_point x)

theorem graph_path_constant_of_zero (P : GraphPath G) (hP : P.edgeSet ⊆ D.zero)
    {x y : G.Vertex} (hx : x ∈ P.vertexSet) (hy : y ∈ P.vertexSet) :
    D.point x = D.point y := by
  have h (i : Fin (P.length+1)) : D.point (P.vertex i) = D.point P.start := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hz := D.zero_point _ (hP ⟨i,rfl⟩)
      have he : D.point (P.vertex i.castSucc) = D.point (P.vertex i.succ) := by
        rcases P.incidence i with h | h
        · simpa only [h.1,h.2] using hz
        · simpa only [h.1,h.2] using hz.symm
      exact he.symm.trans ih
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact (h i).trans (h j).symm

private theorem second_paid (C : GraphCycle G) (hC : TerminalCycle G D.terminals C) :
    ∃ f ∈ C.edgeSet \ D.zero, D.closure ≠ f := by
  classical
  obtain ⟨j,hj⟩ := (show D.closure ∈ C.edgeSet from D.paid_used C hC D.ghost D.ghost_not_physical)
  obtain ⟨P,hs,ht,_,he⟩ := protected_cut_exact C j
  by_contra! hn
  have hz : P.edgeSet ⊆ D.zero := by
    intro f hf
    by_contra hfz
    have hm : f ∈ C.edgeSet \ {C.edge j} := he ▸ hf
    exact hm.2 ((hn f ⟨hm.1,hfz⟩).symm.trans hj.symm)
  have h := D.graph_path_constant_of_zero P hz
    (show P.start ∈ P.vertexSet from ⟨0,rfl⟩)
    (show P.finish ∈ P.vertexSet from ⟨Fin.last _,rfl⟩)
  have hi := C.incidence j
  have hc := D.closure_incidence
  change G.Incident D.closure D.ghost D.closure_start at hc
  rw [hj, ← hs, ← ht] at hi
  have hh : D.point D.closure_start = D.point D.ghost := by
    rcases hi with hi|hi <;> rcases hc with hc|hc
    · exact (congrArg D.point (hc.2.symm.trans hi.2)).trans
        (h.trans (congrArg D.point (hi.1.symm.trans hc.1)))
    · exact (congrArg D.point (hc.1.symm.trans hi.1)).trans
        (h.symm.trans (congrArg D.point (hi.2.symm.trans hc.2)))
    · exact (congrArg D.point (hc.2.symm.trans hi.2)).trans
        (h.symm.trans (congrArg D.point (hi.1.symm.trans hc.1)))
    · exact (congrArg D.point (hc.1.symm.trans hi.1)).trans
        (h.trans (congrArg D.point (hi.2.symm.trans hc.2)))
  exact D.endpoints_ne (D.closure_start_point.symm.trans (hh.trans D.closure_finish_point))

/-- Quotient only the coordinate-constant halves of the actual terminal
cycle.  Original paid edge identities and all physical sites survive. -/
theorem contract_paid (C : GraphCycle G) (hC : TerminalCycle G D.terminals C) :
    Nonempty (D.PaidCycle C) := by
  classical
  have hcl : D.closure ∈ C.edgeSet := D.paid_used C hC D.ghost D.ghost_not_physical
  have hncl : D.closure ∉ D.zero := D.paid_nonzero D.ghost D.ghost_not_physical
  obtain ⟨j,hj⟩ := (show D.closure ∈ C.edgeSet from hcl)
  obtain ⟨B⟩ := closedEdgeBranchPartition_of_omittedEdge D.zero C j (hj.symm ▸ hncl)
  obtain ⟨f,hf,hfne⟩ := D.second_paid C hC
  obtain ⟨O⟩ := PendantGraphInput.exists_spliceOrder B ⟨D.closure,⟨hcl,hncl⟩,f,hf,hfne⟩
  have same_in_branch (i : Fin B.count) {x y : G.Vertex}
      (hx : x ∈ (B.branch i).vertexSet) (hy : y ∈ (B.branch i).vertexSet) :
      D.point x = D.point y :=
    D.graph_path_constant_of_zero (B.branch i) (fun e he => (B.edges_on_cycle i he).2) hx hy
  have point_owner_branch (i : Fin B.count) {x : G.Vertex} (hx : x ∈ (B.branch i).vertexSet) :
      D.owner x ∈ (B.branch i).vertexSet := by
    by_cases hp : x ∈ D.physical
    · rwa [D.physical_owner x hp]
    · have hz := (D.halves_used C hC x hp).1
      obtain ⟨k,hk⟩ := B.cover_edges (D.half x hp) ⟨hz,D.half_zero x hp⟩
      obtain ⟨l,hl⟩ := hk
      have hsrc (y : G.Vertex) (hy : G.IncidentAt (D.half x hp) y) :
          y ∈ (B.branch k).vertexSet := by
        rw [← hl] at hy
        rcases (B.branch k).incidence l with h | h <;> rcases hy with hy | hy
        · exact ⟨l.castSucc,h.1.symm.trans hy⟩
        · exact ⟨l.succ,h.2.symm.trans hy⟩
        · exact ⟨l.succ,h.1.symm.trans hy⟩
        · exact ⟨l.castSucc,h.2.symm.trans hy⟩
      have hxk := hsrc x ((D.half_incidence x hp).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
      have hyk := hsrc (D.owner x)
        ((D.half_incidence x hp).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
      exact (B.annular_branch_eq hxk hx) ▸ hyk
  have key_same (x y : G.Vertex) (h : B.augVertex x = B.augVertex y) :
      D.point x = D.point y := by
    have hKey := B.augEquiv.injective h
    cases hh : B.augKey y with
    | inl i =>
      exact same_in_branch i (B.augKey_eq_inl.mp (hKey.trans hh)) (B.augKey_eq_inl.mp hh)
    | inr z =>
      exact congrArg D.point ((B.augKey_eq_inr.mp (hKey.trans hh)).trans
        (B.augKey_eq_inr.mp hh).symm)
  have point_same (x y : G.Vertex) (hx : x ∈ C.vertexSet) (hy : y ∈ C.vertexSet)
      (h : D.point x = D.point y) : B.augVertex x = B.augVertex y := by
    obtain ⟨i,hxi⟩ := B.cover_vertices x hx
    obtain ⟨j,hyj⟩ := B.cover_vertices y hy
    have howner : D.owner x = D.owner y := D.point_inj (D.owner_physical x) (D.owner_physical y)
      ((D.owner_point x).trans (h.trans (D.owner_point y).symm))
    have hisj := B.annular_branch_eq (point_owner_branch i hxi)
      (howner.symm ▸ point_owner_branch j hyj)
    exact congrArg B.augEquiv ((B.augKey_eq_inl.mpr hxi).trans
      ((congrArg Sum.inl hisj).trans (B.augKey_eq_inl.mpr hyj).symm))
  let Q := B.augSource O
  let rep : B.augGraph.Vertex → G.Vertex := fun x => Classical.choose (B.augVertex_surjective x)
  have hrep (x : B.augGraph.Vertex) : B.augVertex (rep x) = x :=
    Classical.choose_spec (B.augVertex_surjective x)
  let p : B.augGraph.Vertex → Vertex := fun x => D.point (rep x)
  have hq (x : G.Vertex) : p (B.augVertex x) = D.point x := key_same _ _ (hrep _)
  have hEdges : (show Set G.Edge from Q.edgeSet) = C.edgeSet \ D.zero := B.augSource_edges O
  have hm := hEdges.symm ▸ (show D.closure ∈ C.edgeSet \ D.zero from ⟨hcl,hncl⟩)
  let lab : B.augGraph.Edge ↪ G.Edge := ⟨fun x => x,fun _ _ h => h⟩
  exact ⟨{
    graph := B.augGraph
    cycle := Q
    point := p
    point_inj := by
      intro x hx y hy hxy
      have hx' : rep x ∈ C.vertexSet := (B.augSource_vertex_iff O _).mp ((hrep x).symm ▸ hx)
      have hy' : rep y ∈ C.vertexSet := (B.augSource_vertex_iff O _).mp ((hrep y).symm ▸ hy)
      exact (hrep x).symm.trans ((point_same _ _ hx' hy' hxy).trans (hrep y))
    point_exact := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨rep x, (B.augSource_vertex_iff O _).mp ((hrep x).symm ▸ hx), rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨B.augVertex x, (B.augSource_vertex_iff O _).mpr hx, hq x⟩
    edgeLabel := lab
    paid_exact := by
      refine Eq.trans ?_ hEdges
      ext f
      exact ⟨fun ⟨g,hg,hh⟩ => hh ▸ hg, fun hf => ⟨f,hf,rfl⟩⟩
    point_src := fun f => hq (G.src (lab f))
    point_dst := fun f => hq (G.dst (lab f))
    closureEdge := D.closure
    closure_used := hm
    closure_exact := rfl
  }⟩

end ProtectedCycleEncoding
end Q23.Repair
#print axioms Q23.Repair.ProtectedCycleEncoding.paid_used
#print axioms Q23.Repair.ProtectedCycleEncoding.contract_paid
