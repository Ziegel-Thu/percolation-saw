import RepairPositiveRiverStrictRouting
import RepairPathOps

open Set
namespace Q23.Repair

/-- Reverse the actual index sequence; a first-contact prefix of this
path is a suffix of the original, oriented from the inner root. -/
def positiveRiver_reverse {G : FiniteMultigraph} (P : GraphPath G) : GraphPath G :=
  ⟨P.length,(fun i => P.vertex i.rev),(fun i => P.edge i.rev),
    P.vertex_injective.comp Fin.rev_injective, by
      intro i
      have h := P.incidence i.rev
      simp only [Fin.rev_castSucc,Fin.rev_succ]
      exact h.elim Or.inr Or.inl⟩

theorem positiveRiver_reverse_support {G : FiniteMultigraph} (P : GraphPath G) :
    (positiveRiver_reverse P).start = P.finish ∧
      (positiveRiver_reverse P).finish = P.start ∧
      (positiveRiver_reverse P).vertexSet = P.vertexSet ∧
      (positiveRiver_reverse P).edgeSet = P.edgeSet := by
  refine ⟨by
    change P.vertex ((0 : Fin (P.length+1)).rev) = P.vertex (Fin.last P.length)
    rw [Fin.rev_zero],
    by simp [positiveRiver_reverse,GraphPath.start,GraphPath.finish], ?_,?_⟩
  · ext v
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.rev,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j.rev,by simp [positiveRiver_reverse]⟩
  · ext e
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.rev,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j.rev,by simp [positiveRiver_reverse]⟩

private theorem routing_mem_boundary {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) {v : G.Vertex} (h : v ∈ J.cycle.vertexSet) :
    d.vertexPoint v ∈ J.disk.closedDisk ∧ d.vertexPoint v ∉ J.disk.openDisk := by
  have H := (J.mem_boundary_iff_vertex v).mpr h
  rwa [J.disk.boundary_eq_closed_sdiff_open] at H

/-- With an endpoint strictly inside a circle the whole drawn edge lies
in its closed disk, even if the other endpoint belongs to the circle. -/
theorem positiveRiver_edge_closedInterior {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) {e : G.Edge} (he : e ∈ d.localEdges)
    {u v : G.Vertex} (hi : G.Incident e u v)
    (hu : d.vertexPoint u ∈ J.disk.openDisk) : d.edgeImage e ⊆ J.disk.closedDisk := by
  obtain ⟨he', h⟩ := J.innerEdge_of_incident_inner he hi hu
  have hfull := d.edge_range_subset_of_open_subset_closed e he' J.disk.closedDisk_isClosed
    (h.trans (combing_openDisk_subset_closedDisk _))
  intro x hx
  obtain ⟨he'', hx'⟩ := Set.mem_iUnion.mp hx
  exact hfull hx'

/-- The inner first contact is a graph vertex. The whole prefix, including
its last incident edge, stays in the closed inner side. -/
theorem positiveRiver_first_contact_from_inside {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) (P : GraphPath G)
    (hl : P.edgeSet ⊆ d.localEdges)
    (hs : d.vertexPoint P.start ∈ J.disk.openDisk)
    (ht : d.vertexPoint P.finish ∉ J.disk.closedDisk) :
    ∃ j : Fin (P.length+1),
      P.vertex j ∈ J.cycle.vertexSet ∧
      (∀ k : Fin (P.length+1), k.val < j.val → P.vertex k ∉ J.cycle.vertexSet) ∧
      d.pathImage (positiveRiver_prefix P j) ⊆ J.disk.closedDisk := by
  classical
  let I := Finset.univ.filter (fun j : Fin (P.length+1) => P.vertex j ∈ J.cycle.vertexSet)
  have hI : I.Nonempty := by
    obtain ⟨j,_,_,hj⟩ := J.path_vertex_between_sides P hl 0 (Fin.last P.length)
      (Nat.zero_le _) (Or.inr ⟨hs,ht⟩)
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let j := I.min' hI
  have hj := (Finset.mem_filter.mp (I.min'_mem hI)).2
  have hfirst (k : Fin (P.length+1)) (hk : k.val < j.val) : P.vertex k ∉ J.cycle.vertexSet :=
    fun h => Nat.not_le_of_lt hk (I.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hinside (k : Fin (P.length+1)) (hk : k.val < j.val) :
      d.vertexPoint (P.vertex k) ∈ J.disk.openDisk :=
    (J.circle_inside_iff_path_interval P 0 k (fun u _ hu => hfirst u (lt_of_le_of_lt hu hk))
      (fun u _ _ => hl ⟨u,rfl⟩) k (Nat.zero_le _) le_rfl).mp hs
  refine ⟨j,hj,hfirst,?_⟩
  intro x hx
  rcases hx with ⟨v,hv,rfl⟩ | hx
  · rw [(positiveRiver_prefix_support P j).2.2.1] at hv
    obtain ⟨k,hkj,rfl⟩ := hv
    rcases lt_or_eq_of_le hkj with h | h
    · exact combing_openDisk_subset_closedDisk _ (hinside k h)
    · have he : k = j := Fin.ext h
      subst k
      exact (routing_mem_boundary J hj).1
  · obtain ⟨e,h⟩ := Set.mem_iUnion.mp hx
    obtain ⟨he,hx⟩ := Set.mem_iUnion.mp h
    rw [(positiveRiver_prefix_support P j).2.2.2] at he
    obtain ⟨k,hk,rfl⟩ := he
    exact positiveRiver_edge_closedInterior J (hl ⟨k,rfl⟩) (P.incidence k)
      (hinside k.castSucc hk) hx

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_reverse_support
#print axioms Q23.Repair.positiveRiver_first_contact_from_inside

namespace Q23.Repair

/-- The actual inner work-root prefix, stopping at the first graph vertex
on the prescribed circle. Every strictly intermediate work row is met. -/
theorem positiveRiver_inner_cut_prefix
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (i : Fin cut.count) (target : Fin a)
    (ho : (R.toWeakRailedAnnulus.trimOuterIndex 1 cut.work_fit).val < target.val)
    (hz : target.val < (R.toWeakRailedAnnulus.trimInnerIndex 1 cut.work_fit).val) :
    ∃ j : Fin ((cut.river i).length+1),
      let P := positiveRiver_reverse (cut.river i)
      let Q := positiveRiver_prefix P j
      P.vertex j ∈ (R.circle target).cycle.vertexSet ∧
      (∀ k : Fin (P.length+1), k.val < j.val → P.vertex k ∉ (R.circle target).cycle.vertexSet) ∧
      0 < Q.length ∧
      Q.vertexSet ⊆ (cut.river i).vertexSet ∧
      (cut.river i).start ∉ Q.vertexSet ∧
      Q.vertexSet ∩ riverRetainedVertices S cut.river = {(cut.river i).finish} ∧
      (∀ c : Fin a, target.val ≤ c.val →
        c.val < (R.toWeakRailedAnnulus.trimInnerIndex 1 cut.work_fit).val →
        (Q.vertexSet ∩ (R.circle c).cycle.vertexSet).Nonempty) ∧
      A.drawing.pathImage Q ⊆ (R.circle target).disk.closedDisk := by
  let W := R.toWeakRailedAnnulus
  let o := W.trimOuterIndex 1 cut.work_fit
  let z := W.trimInnerIndex 1 cut.work_fit
  let J := cut.river i
  let P := positiveRiver_reverse J
  have hSupp := positiveRiver_reverse_support J
  have hloc : P.edgeSet ⊆ A.drawing.localEdges := by
    change (positiveRiver_reverse J).edgeSet ⊆ _
    rw [hSupp.2.2.2]
    exact cut.river_edges_local i
  have hStart (c : Fin a) (hcz : c.val < z.val) :
      A.drawing.vertexPoint P.start ∈ (R.circle c).disk.openDisk := by
    change A.drawing.vertexPoint (positiveRiver_reverse J).start ∈ _
    rw [hSupp.1]
    exact R.nested c z hcz (routing_mem_boundary (R.circle z) (cut.river_finish_on_inner i)).1
  have hFinish (c : Fin a) (hoc : o.val < c.val) :
      A.drawing.vertexPoint P.finish ∉ (R.circle c).disk.closedDisk := by
    change A.drawing.vertexPoint (positiveRiver_reverse J).finish ∉ _
    rw [hSupp.2.1]
    exact fun h => (routing_mem_boundary (R.circle o) (cut.river_start_on_outer i)).2
      (R.nested o c hoc h)
  obtain ⟨j,hj,hfirst,htrace⟩ := positiveRiver_first_contact_from_inside (R.circle target) P
    hloc (hStart target hz) (hFinish target ho)
  let Q := positiveRiver_prefix P j
  have hQ := positiveRiver_prefix_support P j
  have hQsub : Q.vertexSet ⊆ J.vertexSet := by
    change (positiveRiver_prefix P j).vertexSet ⊆ J.vertexSet
    rw [hQ.2.2.1,← hSupp.2.2.1]
    rintro _ ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  have hNo : J.start ∉ Q.vertexSet := by
    intro hi
    apply hFinish target ho
    rw [show P.finish = J.start from hSupp.2.1]
    exact htrace (Or.inl ⟨_,hi,rfl⟩)
  have hPos : 0 < Q.length := by
    by_contra! h
    change j.val ≤ 0 at h
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    rw [hj0] at hj
    exact (routing_mem_boundary (R.circle target) hj).2 (hStart target hz)
  refine ⟨j,hj,hfirst,hPos,hQsub,hNo, ?_,?_,htrace⟩
  · change Q.vertexSet ∩ riverRetainedVertices S cut.river = {J.finish}
    ext v
    constructor
    · rintro ⟨hv,_,hret⟩
      by_contra hn
      apply hret
      refine Set.mem_iUnion.mpr ⟨i, hQsub hv,?_⟩
      rintro (h | h)
      · exact hNo (h ▸ hv)
      · exact hn h
    · intro hv
      have hv' : v = J.finish := hv
      subst v
      have hh : Q.start = J.finish := hQ.1.trans hSupp.1
      have hq : J.finish ∈ Q.vertexSet := ⟨0,hh⟩
      have hj : J.finish ∈ J.vertexSet := ⟨Fin.last _,rfl⟩
      refine ⟨hq,cut.river_vertices_in_cycle i hj,?_⟩
      intro he
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp he
      by_cases hki : k = i
      · subst k
        exact hk.2 (Or.inr rfl)
      · exact Set.disjoint_left.mp (cut.rivers_meet_only_at_ends k i hki) hk hj
  · intro c htc hcz
    rcases lt_or_eq_of_le htc with hc | he
    · have hout : A.drawing.vertexPoint (P.vertex j) ∉ (R.circle c).disk.closedDisk :=
        fun h => (routing_mem_boundary (R.circle target) hj).2 (R.nested target c hc h)
      obtain ⟨k,_,hk,hkc⟩ := (R.circle c).path_vertex_between_sides P hloc 0 j
        (Nat.zero_le _) (Or.inr ⟨hStart c hcz,hout⟩)
      exact ⟨_,hQ.2.2.1.symm ▸ ⟨k,hk.le,rfl⟩,hkc⟩
    · have hEq : c = target := (Fin.ext he).symm
      subst c
      exact ⟨_,hQ.2.2.1.symm ▸ ⟨j,le_rfl,rfl⟩,hj⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_inner_cut_prefix

namespace Q23.Repair

/-- Exact routing strip using only the chosen rails, oriented toward their outward contacts. -/
structure PositiveRiverInnerStrip {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2 * b + 2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (chosen : Fin cut.count ↪ Fin s)
    (m : ℕ) (hm : 2 ≤ m) (hdeep : b < a-b-m) where
  P : Fin cut.count → GraphPath G
  Q : Fin cut.count → GraphPath G
  index : (i : Fin cut.count) → Fin ((cut.river i).length+1)
  prefix_support : ∀ i, P i = positiveRiver_prefix (positiveRiver_reverse (cut.river i)) (index i)
  prefix_starts : ∀ i, (P i).start = (cut.river i).finish
  prefix_positive : ∀ i, 0 < (P i).length
  prefix_contacts : ∀ i,
    (P i).finish ∈ (R.circle ⟨a-b-m,by omega⟩).cycle.vertexSet
  prefix_first : ∀ i (j : Fin ((P i).length+1)), j.val < (P i).length →
    (P i).vertex j ∉ (R.circle ⟨a-b-m,by omega⟩).cycle.vertexSet
  prefixes_meet_only_at_roots : ∀ i j, i ≠ j →
    Disjoint ((P i).vertexSet \ {(P i).start}) (P j).vertexSet
  prefix_hits : ∀ i (j : Fin m),
    ((P i).vertexSet ∩ (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle.vertexSet).Nonempty
  rail_hits : ∀ i (j : Fin m),
    ((Q i).vertexSet ∩ (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle.vertexSet).Nonempty
  rail_vertices : ∀ i, (Q i).vertexSet ⊆ (R.rail (chosen i)).vertexSet
  rail_edges : ∀ i, (Q i).edgeSet ⊆ (R.rail (chosen i)).edgeSet
  rail_endpoints : ∀ i, ∃ lo hi : Fin ((R.rail (chosen i)).length+1),
    (Q i).finish = (R.rail (chosen i)).vertex lo ∧ (Q i).start = (R.rail (chosen i)).vertex hi ∧
    (R.rail (chosen i)).vertex lo ∈ (R.circle ⟨a-b-m,by omega⟩).cycle.vertexSet ∧
    (R.rail (chosen i)).vertex hi ∈ (R.circle ⟨a-1-b,by omega⟩).cycle.vertexSet ∧
    (∀ k, (R.rail (chosen i)).vertex k ∈ (R.circle ⟨a-b-m,by omega⟩).cycle.vertexSet → lo.val ≤ k.val) ∧
    (∀ k, (R.rail (chosen i)).vertex k ∈ (R.circle ⟨a-1-b,by omega⟩).cycle.vertexSet → k.val ≤ hi.val)
  prefix_retained : ∀ i, (P i).vertexSet ∩ riverRetainedVertices S cut.river = {(P i).start}
  circle_retained : ∀ j : Fin m,
    Disjoint (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle.vertexSet
      (riverRetainedVertices S cut.river)
  rail_retained : ∀ i, Disjoint (Q i).vertexSet (riverRetainedVertices S cut.river)
  retained : positiveRiver_routeVertices P
      (fun j : Fin m => (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle) Q ∩
        riverRetainedVertices S cut.river = Set.range (fun i => (cut.river i).finish)
  trace : ∀ L : GraphPath G, (∃ i, L.start = (cut.river i).finish) →
    L.edgeSet ⊆ positiveRiver_routeEdges P
      (fun j : Fin m => (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle) Q →
    A.drawing.pathImage L ⊆ (R.circle ⟨a-b-m,by omega⟩).disk.closedDisk
  work_trace : ∀ L : GraphPath G, (∃ i, L.start = (cut.river i).finish) →
    L.edgeSet ⊆ positiveRiver_routeEdges P
      (fun j : Fin m => (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle) Q →
    A.drawing.pathImage L ⊆ R.toWeakRailedAnnulus.trimClosed 1 cut.work_fit

/-- Checked composition: each specified outlet is used exactly once. -/
theorem positiveRiver_inner_routing_of_strip_first {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {cut : AnnularRiverCut R S b hfit} {chosen : Fin cut.count ↪ Fin s}
    {m : ℕ} {hm : 2 ≤ m} {hdeep : b < a-b-m} (strip : PositiveRiverInnerStrip cut chosen m hm hdeep)
    (hrm : cut.count ≤ m) :
    ∃ (out : Fin cut.count ≃ Fin cut.count) (L : Fin cut.count → GraphPath G),
      (∀ i, (L i).start = (cut.river i).finish ∧ (L i).finish = (strip.Q (out i)).finish ∧
        (L i).edgeSet ⊆ positiveRiver_routeEdges strip.P
          (fun j : Fin m => (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle) strip.Q ∧
        Disjoint ((L i).vertexSet \ {(L i).start}) (riverRetainedVertices S cut.river) ∧
        A.drawing.pathImage (L i) ⊆ (R.circle ⟨a-b-m,by omega⟩).disk.closedDisk) ∧
      (∀ i j, i ≠ j → Disjoint ((L i).vertexSet \ {(L i).start}) (L j).vertexSet) ∧
      (∀ i, ∃ (h : 0 < (L i).length) (hr : 0 < (cut.river i).length),
        (L i).edge ⟨0,h⟩ = (positiveRiver_reverse (cut.river i)).edge ⟨0,hr⟩) := by
  let D (j : Fin m) : Fin a := ⟨a-b-m+j.val,by have := j.isLt; omega⟩
  let C (j : Fin m) := (R.circle (D j)).cycle
  let V := riverRetainedVertices S cut.river
  have hCd (i j : Fin m) (hne : i ≠ j) : Disjoint (C i).vertexSet (C j).vertexSet :=
    R.circle_vertices_disjoint _ _ (fun h => by
      apply hne
      have he := congrArg Fin.val h
      change a-b-m+i.val = a-b-m+j.val at he
      exact Fin.ext (by omega))
  have hQd (i j : Fin cut.count) (hne : i ≠ j) :
      Disjoint (strip.Q i).vertexSet (strip.Q j).vertexSet :=
    Disjoint.mono (strip.rail_vertices i) (strip.rail_vertices j) (R.rails_disjoint _ _ (fun h => hne (chosen.injective h)))
  obtain ⟨F,hAttach⟩ := positiveRiver_build_split_carriers_first strip.P C strip.Q V strip.prefix_positive
    strip.prefix_retained strip.prefixes_meet_only_at_roots strip.circle_retained strip.rail_retained
    hCd hQd strip.prefix_hits strip.rail_hits
  obtain ⟨out,L,hL,hLd,hFirst⟩ := positiveRiver_consume_split_carriers_first F strip.prefix_positive hAttach hrm le_rfl
  let perm := Equiv.ofBijective out ⟨out.injective,Finite.surjective_of_injective out.injective⟩
  refine ⟨perm,L,?_,hLd,?_⟩
  · intro i
    have hs := (hL i).1.trans (strip.prefix_starts i)
    exact ⟨hs,(hL i).2.1,(hL i).2.2.1,(hL i).2.2.2,
      strip.trace (L i) ⟨i,hs⟩ (hL i).2.2.1⟩

  · intro i
    obtain ⟨h,he⟩ := hFirst i
    have hp := strip.prefix_positive i
    have hlen : (strip.P i).length = (strip.index i).val :=
      congrArg GraphPath.length (strip.prefix_support i)
    have hr : 0 < (cut.river i).length := by
      have := (strip.index i).isLt
      omega
    exact ⟨h,hr,he.trans (positiveRiver_firstEdge_of_prefix (strip.prefix_support i) hp hr)⟩


theorem positiveRiver_inner_routing_of_strip {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {cut : AnnularRiverCut R S b hfit} {chosen : Fin cut.count ↪ Fin s}
    {m : ℕ} {hm : 2 ≤ m} {hdeep : b < a-b-m} (strip : PositiveRiverInnerStrip cut chosen m hm hdeep)
    (hrm : cut.count ≤ m) :
    ∃ (out : Fin cut.count ≃ Fin cut.count) (L : Fin cut.count → GraphPath G),
      (∀ i, (L i).start = (cut.river i).finish ∧ (L i).finish = (strip.Q (out i)).finish ∧
        (L i).edgeSet ⊆ positiveRiver_routeEdges strip.P
          (fun j : Fin m => (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle) strip.Q ∧
        Disjoint ((L i).vertexSet \ {(L i).start}) (riverRetainedVertices S cut.river) ∧
        A.drawing.pathImage (L i) ⊆ (R.circle ⟨a-b-m,by omega⟩).disk.closedDisk) ∧
      (∀ i j, i ≠ j → Disjoint ((L i).vertexSet \ {(L i).start}) (L j).vertexSet) := by
  obtain ⟨out,L,hL,hLd,-⟩ := positiveRiver_inner_routing_of_strip_first strip hrm
  exact ⟨out,L,hL,hLd⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_inner_routing_of_strip

namespace Q23.Repair

/-- The actual geometric inner strip, with only the indicated required
outlet rails and no other edge of the ambient graph. -/
theorem positiveRiver_inner_strip {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (chosen : Fin cut.count ↪ Fin s)
    (m : ℕ) (hb : 1 < b) (hm : 2 ≤ m) (hdeep : b < a-b-m) :
    Nonempty (PositiveRiverInnerStrip cut chosen m hm hdeep) := by
  classical
  let W := R.toWeakRailedAnnulus
  let c : Fin a := ⟨a-b-m,by omega⟩
  let d : Fin a := ⟨a-1-b,by omega⟩
  let D (j : Fin m) : Fin a := ⟨a-b-m+j.val,by have := j.isLt; omega⟩
  let C (j : Fin m) := (R.circle (D j)).cycle
  let V := riverRetainedVertices S cut.river
  let o := W.trimOuterIndex 1 cut.work_fit
  let z := W.trimInnerIndex 1 cut.work_fit
  have hoc : o.val < c.val := by dsimp [o,W,c,WeakRailedAnnulus.trimOuterIndex]; omega
  have hcz : c.val < z.val := by dsimp [c,z,W,WeakRailedAnnulus.trimInnerIndex]; omega
  choose j hj hFirst hPos hPsub hPno hV hMeet hPimg using
    fun i => positiveRiver_inner_cut_prefix cut i c hoc hcz
  let P (i : Fin cut.count) := positiveRiver_prefix (positiveRiver_reverse (cut.river i)) (j i)
  have hPS (i) : (P i).start = (cut.river i).finish :=
    (positiveRiver_reverse_support (cut.river i)).1
  have hPMeet (i) (k : Fin m) :
      ((P i).vertexSet ∩ (C k).vertexSet).Nonempty :=
    hMeet i (D k) (by dsimp [D,c]; omega)
      (by dsimp [D,z,W,WeakRailedAnnulus.trimInnerIndex]; have := k.isLt; omega)
  have hcd : c.val < d.val := by dsimp [c,d]; omega
  choose lo hi Q₀ hlo hhi hmin hmax hQ₀s hQ₀t hQ₀V hQ₀E hQ₀Meet hQ₀img using
    fun i => positiveRiver_rail_span R (chosen i) c d hcd
  let Q (i : Fin cut.count) := positiveRiver_reverse (Q₀ i)
  have hQ (i) := positiveRiver_reverse_support (Q₀ i)
  have hQeq (i) : A.drawing.pathImage (Q i) = A.drawing.pathImage (Q₀ i) := by
    unfold LocalDrawing.pathImage
    dsimp only [Q]
    rw [(hQ i).2.2.1,(hQ i).2.2.2]
  have hQimg (i) : A.drawing.pathImage (Q i) ⊆ closedAnnulus (R.circle c).disk (R.circle d).disk :=
    (hQeq i).symm ▸ hQ₀img i
  have hQin (i) : A.drawing.pathImage (Q i) ⊆ (R.circle c).disk.closedDisk :=
    fun _ hx => (hQimg i hx).1
  have hCin (k : Fin m) : A.drawing.cycleImage (C k) ⊆ (R.circle c).disk.closedDisk := by
    intro x hx
    change x ∈ A.drawing.cycleImage (R.circle (D k)).cycle at hx
    rw [(R.circle (D k)).image_eq_boundary,(R.circle (D k)).disk.boundary_eq_closed_sdiff_open] at hx
    have hk : c.val ≤ (D k).val := Nat.le_add_right _ _
    rcases lt_or_eq_of_le hk with hlt | he
    · exact combing_openDisk_subset_closedDisk _ (R.nested c (D k) hlt hx.1)
    · have he' : c = D k := Fin.ext he
      rw [← he'] at hx
      exact hx.1
  let e := W.trimOuterIndex b hfit
  have hec : e.val < c.val := hdeep
  have hQtrim (i) : A.drawing.pathImage (Q i) ⊆ W.trimClosed b hfit := by
    intro x hx
    have hh := hQimg i hx
    exact ⟨combing_openDisk_subset_closedDisk _ (R.nested e c hec hh.1),hh.2⟩
  have hCtrim (k : Fin m) : A.drawing.cycleImage (C k) ⊆ W.trimClosed b hfit := by
    intro x hx
    refine ⟨combing_openDisk_subset_closedDisk _ (R.nested e c hec (hCin k hx)),?_⟩
    change x ∈ A.drawing.cycleImage (R.circle (D k)).cycle at hx
    rw [(R.circle (D k)).image_eq_boundary,(R.circle (D k)).disk.boundary_eq_closed_sdiff_open] at hx
    have hLe : (D k).val ≤ d.val := by dsimp [D,d]; have := k.isLt; omega
    rcases lt_or_eq_of_le hLe with hLt | he
    · exact fun h => hx.2 (R.nested (D k) d hLt (combing_openDisk_subset_closedDisk _ h))
    · change x ∉ (R.circle d).disk.openDisk
      exact (show D k = d from Fin.ext he) ▸ hx.2
  have hCV (k : Fin m) : Disjoint (C k).vertexSet V :=
    Set.disjoint_left.mpr (fun v hc hv => Set.disjoint_left.mp cut.retained_avoids_trim
      (Or.inl ⟨v,hv,rfl⟩) (hCtrim k (Or.inl ⟨v,hc,rfl⟩)))
  have hQV (i) : Disjoint (Q i).vertexSet V :=
    Set.disjoint_left.mpr (fun v hc hv => Set.disjoint_left.mp cut.retained_avoids_trim
      (Or.inl ⟨v,hv,rfl⟩) (hQtrim i (Or.inl ⟨v,hc,rfl⟩)))
  refine ⟨⟨P,Q,j,(fun _ => rfl),hPS,hPos, ?_,?_,?_,hPMeet,
    ?_,?_,?_,?_,?_,hCV,hQV,?_,?_,?_⟩⟩
  · intro i
    exact hj i
  · intro i k hk
    exact hFirst i ⟨k.val,lt_trans hk (j i).isLt⟩ hk
  · intro i k hne
    refine Set.disjoint_left.mpr ?_
    intro v hv hv'
    apply Set.disjoint_left.mp (cut.rivers_meet_only_at_ends i k hne) _ (hPsub k hv')
    exact ⟨hPsub i hv.1,fun h => h.elim (fun he => hPno i (he ▸ hv.1))
      (fun he => hv.2 (he.trans (hPS i).symm))⟩
  · intro i k
    have hh : ((Q₀ i).vertexSet ∩ (C k).vertexSet).Nonempty :=
      hQ₀Meet i (D k) (Nat.le_add_right _ _) (by dsimp [D,d]; have := k.isLt; omega)
    change ((positiveRiver_reverse (Q₀ i)).vertexSet ∩ (C k).vertexSet).Nonempty
    rwa [(hQ i).2.2.1]
  · intro i
    change (positiveRiver_reverse (Q₀ i)).vertexSet ⊆ _
    rw [(hQ i).2.2.1]
    exact hQ₀V i
  · intro i
    change (positiveRiver_reverse (Q₀ i)).edgeSet ⊆ _
    rw [(hQ i).2.2.2]
    exact hQ₀E i
  · intro i
    exact ⟨lo i,hi i,(hQ i).2.1.trans (hQ₀s i),(hQ i).1.trans (hQ₀t i),
      hlo i,hhi i,hmin i,hmax i⟩
  · intro i
    rw [hPS]
    exact hV i
  · have hh (i) : (P i).vertexSet ∩ V = {(P i).start} := by
      rw [hPS]
      exact hV i
    simpa only [hPS] using positiveRiver_strict_retained P C Q V hh hCV hQV
  · rintro L ⟨i,hi'⟩ hs
    exact positiveRiver_strict_trace A.drawing P C Q _ hPimg hCin hQin L
      (Or.inr (Set.mem_iUnion.mpr ⟨i,⟨0,(hPS i).trans hi'.symm⟩⟩)) hs
  · rintro L ⟨i,hi'⟩ hs
    have hPwork (k : Fin cut.count) :
        A.drawing.pathImage (P k) ⊆ W.trimClosed 1 cut.work_fit := by
      have hRev := positiveRiver_reverse_support (cut.river k)
      have hImage : A.drawing.pathImage (positiveRiver_reverse (cut.river k)) =
          A.drawing.pathImage (cut.river k) := by
        unfold LocalDrawing.pathImage
        rw [hRev.2.2.1,hRev.2.2.2]
      have hvv : (P k).vertexSet ⊆ (positiveRiver_reverse (cut.river k)).vertexSet := by
        dsimp only [P]
        rw [(positiveRiver_prefix_support _ _).2.2.1]
        rintro _ ⟨j,_,rfl⟩; exact ⟨j,rfl⟩
      have hee : (P k).edgeSet ⊆ (positiveRiver_reverse (cut.river k)).edgeSet := by
        dsimp only [P]
        rw [(positiveRiver_prefix_support _ _).2.2.2]
        rintro _ ⟨j,_,rfl⟩; exact ⟨j,rfl⟩
      exact (A.drawing.pathImage_mono_support hvv hee).trans (hImage.symm ▸ cut.river_in_closed_work k)
    have hwork := W.trimClosed_subset_early_work hb hfit cut.work_fit
    exact positiveRiver_strict_trace A.drawing P C Q _ hPwork
      (fun k => (hCtrim k).trans hwork) (fun k => (hQtrim k).trans hwork) L
      (Or.inr (Set.mem_iUnion.mpr ⟨i,⟨0,(hPS i).trans hi'.symm⟩⟩)) hs

/-- Inner-end routing onto precisely the chosen outlet rails. This specializes
to the manuscript using m = 2τ+2 and b = 2τ+4. The returned permutation
is genuine output, not assumed to coincide with the outer-end permutation. -/
theorem positiveRiver_inner_routing_first {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (chosen : Fin cut.count ↪ Fin s)
    (m : ℕ) (hb : 1 < b) (hm : 2 ≤ m) (hdeep : b < a-b-m) (hrm : cut.count ≤ m) :
    ∃ (strip : PositiveRiverInnerStrip cut chosen m hm hdeep)
      (out : Fin cut.count ≃ Fin cut.count) (L : Fin cut.count → GraphPath G),
      (∀ i, (L i).start = (cut.river i).finish ∧ (L i).finish = (strip.Q (out i)).finish ∧
        (L i).edgeSet ⊆ positiveRiver_routeEdges strip.P
          (fun j : Fin m => (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle) strip.Q ∧
        Disjoint ((L i).vertexSet \ {(L i).start}) (riverRetainedVertices S cut.river) ∧
        A.drawing.pathImage (L i) ⊆ (R.circle ⟨a-b-m,by omega⟩).disk.closedDisk) ∧
      (∀ i j, i ≠ j → Disjoint ((L i).vertexSet \ {(L i).start}) (L j).vertexSet) ∧
      (∀ i, ∃ (h : 0 < (L i).length) (hr : 0 < (cut.river i).length),
        (L i).edge ⟨0,h⟩ = (positiveRiver_reverse (cut.river i)).edge ⟨0,hr⟩) := by
  obtain ⟨strip⟩ := positiveRiver_inner_strip cut chosen m hb hm hdeep
  obtain ⟨out,L,hL,hLd,hFirst⟩ := positiveRiver_inner_routing_of_strip_first strip hrm
  exact ⟨strip,out,L,hL,hLd,hFirst⟩


theorem positiveRiver_inner_routing {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (chosen : Fin cut.count ↪ Fin s)
    (m : ℕ) (hb : 1 < b) (hm : 2 ≤ m) (hdeep : b < a-b-m) (hrm : cut.count ≤ m) :
    ∃ (strip : PositiveRiverInnerStrip cut chosen m hm hdeep)
      (out : Fin cut.count ≃ Fin cut.count) (L : Fin cut.count → GraphPath G),
      (∀ i, (L i).start = (cut.river i).finish ∧ (L i).finish = (strip.Q (out i)).finish ∧
        (L i).edgeSet ⊆ positiveRiver_routeEdges strip.P
          (fun j : Fin m => (R.circle ⟨a-b-m+j.val,by have := j.isLt; omega⟩).cycle) strip.Q ∧
        Disjoint ((L i).vertexSet \ {(L i).start}) (riverRetainedVertices S cut.river) ∧
        A.drawing.pathImage (L i) ⊆ (R.circle ⟨a-b-m,by omega⟩).disk.closedDisk) ∧
      (∀ i j, i ≠ j → Disjoint ((L i).vertexSet \ {(L i).start}) (L j).vertexSet) := by
  obtain ⟨strip,out,L,hL,hLd,-⟩ := positiveRiver_inner_routing_first cut chosen m hb hm hdeep hrm
  exact ⟨strip,out,L,hL,hLd⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_inner_strip
#print axioms Q23.Repair.positiveRiver_inner_routing

#print axioms Q23.Repair.positiveRiver_inner_routing_of_strip_first

#print axioms Q23.Repair.positiveRiver_inner_routing_first
