import RepairPositiveRiverFirstContact
import RepairPositiveRiverSplit
import RepairPositiveRiverMenger
import RepairRailOrderedContacts
import RepairConvexLinkageEdges
import RepairDryWellArmOrder

open Set
namespace Q23.Repair

private theorem positiveRiver_cycle_edgeEnds {G : FiniteMultigraph} (S : GraphCycle G)
    {e : G.Edge} (he : e ∈ S.edgeSet) :
    G.src e ∈ S.vertexSet ∧ G.dst e ∈ S.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases S.incidence i with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact ⟨⟨i,hs.symm⟩,⟨_,ht.symm⟩⟩
  · exact ⟨⟨_,hs.symm⟩,⟨i,ht.symm⟩⟩

/-- With one endpoint strictly outside a circle, the whole drawn edge lies
outside its open disk. The opposite endpoint may be in a contact. -/
theorem positiveRiver_edge_closedExterior {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) {e : G.Edge} (he : e ∈ d.localEdges)
    {u v : G.Vertex} (hi : G.Incident e u v)
    (hu : d.vertexPoint u ∉ J.disk.closedDisk) :
    d.edgeImage e ⊆ J.disk.openDiskᶜ := by
  have hne : e ∉ J.cycle.edgeSet := by
    intro h
    have hend := positiveRiver_cycle_edgeEnds J.cycle h
    have huv : u ∈ J.cycle.vertexSet := by
      rcases hi with ⟨hs,_⟩ | ⟨_,ht⟩
      · exact hs ▸ hend.1
      · exact ht ▸ hend.2
    have hb := (J.mem_boundary_iff_vertex u).mpr huv
    rw [J.disk.boundary_eq_closed_sdiff_open] at hb
    exact hu hb.1
  have hr : Set.range (d.edgeArc e he) ⊆ J.disk.openDiskᶜ := by
    rcases J.edge_open_side e he hne with h | h
    · have hp : Set.range (d.edgeArc e he) ⊆ J.disk.closedDisk :=
        d.edge_range_subset_of_open_subset_closed e he J.disk.closedDisk_isClosed
          (h.trans (combing_openDisk_subset_closedDisk _))
      exact (hu (hp (d.incident_ends_in_edge_range he hi).1)).elim
    · exact d.edge_range_subset_of_open_subset_closed e he J.disk.openDisk_isOpen.isClosed_compl
        (h.trans fun _ hz ho => hz (combing_openDisk_subset_closedDisk _ ho))
  intro p hp
  obtain ⟨he', ht⟩ := Set.mem_iUnion.mp hp
  exact hr ht

/-- A first-contact prefix lies in the closed exterior of its actual target
circle, including the whole arc of its final edge. -/
theorem positiveRiver_prefix_closedExterior {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) (P : GraphPath G)
    (hl : P.edgeSet ⊆ d.localEdges) (j : Fin (P.length+1))
    (hj : P.vertex j ∈ J.cycle.vertexSet)
    (hfirst : ∀ k : Fin (P.length+1), k.val < j.val → P.vertex k ∉ J.cycle.vertexSet)
    (hstart : d.vertexPoint P.start ∉ J.disk.closedDisk) :
    d.pathImage (positiveRiver_prefix P j) ⊆ J.disk.openDiskᶜ := by
  have hvert (k : Fin (P.length + 1)) (hk : k.val < j.val) :
      d.vertexPoint (P.vertex k) ∉ J.disk.closedDisk := by
    rcases J.path_interval_one_side P 0 k (fun u _ hu => hfirst u (lt_of_le_of_lt hu hk))
      (fun u _ _ => hl ⟨u,rfl⟩) with h | h
    · exact (hstart (combing_openDisk_subset_closedDisk _ (h.1 0 le_rfl (Nat.zero_le _)))).elim
    · exact h.1 k (Nat.zero_le _) le_rfl
  have hv := (positiveRiver_prefix_support P j).2.2.1
  have he := (positiveRiver_prefix_support P j).2.2.2
  intro p hp
  rcases hp with ⟨v,h,rfl⟩ | h
  · rw [hv] at h
    obtain ⟨k,hkj,rfl⟩ := h
    rcases lt_or_eq_of_le hkj with hlt | heq
    · exact fun hin => hvert k hlt (combing_openDisk_subset_closedDisk _ hin)
    · have hk : k = j := Fin.ext heq
      subst k
      have hb := (J.mem_boundary_iff_vertex _).mpr hj
      rw [J.disk.boundary_eq_closed_sdiff_open] at hb
      exact hb.2
  · obtain ⟨e,hh⟩ := Set.mem_iUnion.mp h
    obtain ⟨heP,hp⟩ := Set.mem_iUnion.mp hh
    rw [he] at heP
    obtain ⟨i,hi,rfl⟩ := heP
    exact positiveRiver_edge_closedExterior J (hl ⟨i,rfl⟩) (P.incidence i)
      (hvert i.castSucc hi) hp

/-- Every source path endpoint used in a strict edge union belongs to the
advertised vertex support. This also applies to graphs with parallel edges. -/
private theorem positiveRiver_path_edgeEnds {G : FiniteMultigraph} (P : GraphPath G)
    {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact ⟨⟨i.castSucc,hs.symm⟩,⟨i.succ,ht.symm⟩⟩
  · exact ⟨⟨i.succ,hs.symm⟩,⟨i.castSucc,ht.symm⟩⟩

/-- Exact original (before copying roots) vertex support of the routing
graph, including the named roots at vertices that may be shared. -/
def positiveRiver_routeVertices {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G) (Q : Fin s → GraphPath G) :
    Set G.Vertex := (⋃ j, (C j).vertexSet) ∪ (⋃ k, (Q k).vertexSet) ∪ (⋃ i, (P i).vertexSet)

/-- The routed strip does not acquire an edge by taking an induced graph:
all incidences are justified by a literal input piece. -/
theorem positiveRiver_strict_support {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G) (Q : Fin s → GraphPath G)
    {e : G.Edge} (he : e ∈ positiveRiver_routeEdges P C Q) :
    G.src e ∈ positiveRiver_routeVertices P C Q ∧
      G.dst e ∈ positiveRiver_routeVertices P C Q := by
  rcases he with (hc | hq) | hp
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hc
    have hh := positiveRiver_cycle_edgeEnds _ hj
    exact ⟨Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j,hh.1⟩)),
      Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j,hh.2⟩))⟩
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hq
    have hh := positiveRiver_path_edgeEnds _ hk
    exact ⟨Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k,hh.1⟩)),
      Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k,hh.2⟩))⟩
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    have hh := positiveRiver_path_edgeEnds _ hi
    exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨i,hh.1⟩),Or.inr (Set.mem_iUnion.mpr ⟨i,hh.2⟩)⟩

theorem positiveRiver_strict_retained {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G) (Q : Fin s → GraphPath G)
    (V : Set G.Vertex)
    (hP : ∀ i, (P i).vertexSet ∩ V = {(P i).start})
    (hC : ∀ j, Disjoint (C j).vertexSet V) (hQ : ∀ k, Disjoint (Q k).vertexSet V) :
    positiveRiver_routeVertices P C Q ∩ V = Set.range (fun i => (P i).start) := by
  ext v
  constructor
  · rintro ⟨(hc | hq) | hp,hv⟩
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hc
      exact (Set.disjoint_left.mp (hC j) hj hv).elim
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hq
      exact (Set.disjoint_left.mp (hQ k) hk hv).elim
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
      have hh : v ∈ (P i).vertexSet ∩ V := ⟨hi,hv⟩
      rw [hP i] at hh
      exact ⟨i,hh.symm⟩
  · rintro ⟨i,rfl⟩
    have hi : (P i).start ∈ (P i).vertexSet ∩ V := by rw [hP i]; rfl
    exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨i,hi.1⟩),hi.2⟩

/-- Full drawn trace of every route in the literal routing edge union. A
zero-length path is allowed provided its vertex is in the same closed side. -/
theorem positiveRiver_strict_trace {G : FiniteMultigraph} {r m s : ℕ}
    (d : LocalDrawing G) (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G)
    (Q : Fin s → GraphPath G) (U : Set Plane)
    (hP : ∀ i, d.pathImage (P i) ⊆ U)
    (hC : ∀ j, d.cycleImage (C j) ⊆ U) (hQ : ∀ k, d.pathImage (Q k) ⊆ U)
    (L : GraphPath G) (hstart : L.start ∈ positiveRiver_routeVertices P C Q)
    (hL : L.edgeSet ⊆ positiveRiver_routeEdges P C Q) :
    d.pathImage L ⊆ U := by
  have hV (v : G.Vertex) (hv : v ∈ positiveRiver_routeVertices P C Q) :
      d.vertexPoint v ∈ U := by
    rcases hv with (hc | hq) | hp
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
      exact hC i (Or.inl ⟨v,hi,rfl⟩)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hq
      exact hQ i (Or.inl ⟨v,hi,rfl⟩)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
      exact hP i (Or.inl ⟨v,hi,rfl⟩)
  have hE (e : G.Edge) (h : e ∈ positiveRiver_routeEdges P C Q) : d.edgeImage e ⊆ U := by
    intro z hz
    rcases h with (hc | hq) | hp
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
      exact hC i (Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hi,hz⟩⟩))
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hq
      exact hQ i (Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hi,hz⟩⟩))
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
      exact hP i (Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hi,hz⟩⟩))
  rintro z (⟨v,⟨j,rfl⟩,rfl⟩ | hz)
  · apply hV
    by_cases hj : j.val = 0
    · exact (Fin.ext hj : j = 0).symm ▸ hstart
    · let i : Fin L.length := ⟨j.val - 1,by have := j.isLt; omega⟩
      have heq : i.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have hh := L.incidence i
      rw [heq] at hh
      have h := positiveRiver_strict_support P C Q (hL ⟨i,rfl⟩)
      rcases hh with ⟨_,ht⟩ | ⟨hs,_⟩
      · exact ht ▸ h.2
      · exact hs ▸ h.1
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hz
    obtain ⟨heL,hz⟩ := Set.mem_iUnion.mp he
    exact hE e (hL heL) hz

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_prefix_closedExterior
#print axioms Q23.Repair.positiveRiver_strict_retained
#print axioms Q23.Repair.positiveRiver_strict_trace

namespace Q23.Repair

/-- A connected rail contact contains every whole edge between consecutive
vertices of that contact. Consecutive contact vertices alone are not enough. -/
theorem positiveRiver_contact_edge {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) (P : GraphPath G) (i : Fin P.length)
    (hl : P.edge i ∈ d.localEdges)
    (hu : P.vertex i.castSucc ∈ J.cycle.vertexSet)
    (hv : P.vertex i.succ ∈ J.cycle.vertexSet)
    (hconn : IsPreconnected (d.cycleImage J.cycle ∩ d.pathImage P)) :
    P.edge i ∈ J.cycle.edgeSet := by
  classical
  by_contra hnot
  let VL : Set G.Vertex := {v | ∃ k : Fin (P.length+1), k.val ≤ i.val ∧ P.vertex k = v}
  let VR : Set G.Vertex := {v | ∃ k : Fin (P.length+1), i.val < k.val ∧ P.vertex k = v}
  let EL : Set G.Edge := {e | ∃ k : Fin P.length, k.val < i.val ∧ P.edge k = e}
  let ER : Set G.Edge := {e | ∃ k : Fin P.length, i.val < k.val ∧ P.edge k = e}
  let L := d.graphImage VL EL
  let R := d.graphImage VR ER
  have hEL : ∀ e ∈ EL, G.src e ∈ VL ∧ G.dst e ∈ VL := by
    rintro _ ⟨k,hk,rfl⟩
    have h₁ : P.vertex k.castSucc ∈ VL := ⟨k.castSucc,hk.le,rfl⟩
    have h₂ : P.vertex k.succ ∈ VL := ⟨k.succ,by change k.val+1 ≤ i.val; omega,rfl⟩
    rcases P.incidence k with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · exact ⟨hs.symm ▸ h₁,ht.symm ▸ h₂⟩
    · exact ⟨hs.symm ▸ h₂,ht.symm ▸ h₁⟩
  have hER : ∀ e ∈ ER, G.src e ∈ VR ∧ G.dst e ∈ VR := by
    rintro _ ⟨k,hk,rfl⟩
    have h₁ : P.vertex k.castSucc ∈ VR := ⟨k.castSucc,hk,rfl⟩
    have h₂ : P.vertex k.succ ∈ VR := ⟨k.succ,by change i.val < k.val+1; omega,rfl⟩
    rcases P.incidence k with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · exact ⟨hs.symm ▸ h₁,ht.symm ▸ h₂⟩
    · exact ⟨hs.symm ▸ h₂,ht.symm ▸ h₁⟩
  have hV : Disjoint VL VR := by
    apply Set.disjoint_left.mpr
    rintro v ⟨j,hj,hvj⟩ ⟨k,hk,hvk⟩
    have h := congrArg Fin.val (P.vertex_injective (hvj.trans hvk.symm))
    omega
  have hE : Disjoint EL ER := by
    apply Set.disjoint_left.mpr
    intro e he he'
    exact Set.disjoint_left.mp hV (hEL e he).1 (hER e he').1
  have hLR : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh : x ∈ d.graphImage VL EL ∩ d.graphImage VR ER := ⟨hx,hy⟩
    rw [drawing_graphImage_inter_of_edge_disjoint d VL VR EL ER hE hEL hER] at hh
    obtain ⟨_,hv,_⟩ := hh
    exact Set.disjoint_left.mp hV hv.1 hv.2
  have hcover : d.cycleImage J.cycle ∩ d.pathImage P ⊆ L ∪ R := by
    rintro x ⟨hxJ,(⟨v,⟨k,rfl⟩,rfl⟩ | hxE)⟩
    · by_cases hk : k.val ≤ i.val
      · exact Or.inl (Or.inl ⟨_,⟨k,hk,rfl⟩,rfl⟩)
      · exact Or.inr (Or.inl ⟨_,⟨k,lt_of_not_ge hk,rfl⟩,rfl⟩)
    · obtain ⟨e,h⟩ := Set.mem_iUnion.mp hxE
      obtain ⟨⟨k,rfl⟩,hx⟩ := Set.mem_iUnion.mp h
      obtain ⟨hk,t,rfl⟩ := Set.mem_iUnion.mp hx
      rcases lt_trichotomy k.val i.val with hki | hki | hki
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
          ⟨⟨k,hki,rfl⟩,Set.mem_iUnion.mpr ⟨hk,t,rfl⟩⟩⟩))
      · have hEq : k = i := Fin.ext hki
        subst k
        by_cases ht0 : t = intervalZero
        · subst t
          rw [d.arc_start] at *
          rcases P.incidence i with ⟨hs,_⟩ | ⟨hs,_⟩
          · exact Or.inl (Or.inl ⟨_,⟨i.castSucc,le_rfl,hs.symm⟩,rfl⟩)
          · exact Or.inr (Or.inl ⟨_,⟨i.succ,by change i.val < i.val+1; omega,hs.symm⟩,rfl⟩)
        · by_cases ht1 : t = intervalOne
          · subst t
            rw [d.arc_end] at *
            rcases P.incidence i with ⟨_,hs⟩ | ⟨_,hs⟩
            · exact Or.inr (Or.inl ⟨_,⟨i.succ,by change i.val < i.val+1; omega,hs.symm⟩,rfl⟩)
            · exact Or.inl (Or.inl ⟨_,⟨i.castSucc,le_rfl,hs.symm⟩,rfl⟩)
          · rw [J.image_eq_boundary] at hxJ
            exact (Set.disjoint_left.mp (J.edge_open_avoids_boundary _ hl hnot)
              ⟨t,⟨ht0,ht1⟩,rfl⟩ hxJ).elim
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
          ⟨⟨k,hki,rfl⟩,Set.mem_iUnion.mpr ⟨hk,t,rfl⟩⟩⟩))
  let x := d.vertexPoint (P.vertex i.castSucc)
  let y := d.vertexPoint (P.vertex i.succ)
  have hxL : x ∈ L := Or.inl ⟨_,⟨i.castSucc,le_rfl,rfl⟩,rfl⟩
  have hyR : y ∈ R := Or.inl ⟨_,⟨i.succ,by change i.val < i.val+1; omega,rfl⟩,rfl⟩
  have hx : x ∈ d.cycleImage J.cycle ∩ d.pathImage P :=
    ⟨Or.inl ⟨_,hu,rfl⟩,Or.inl ⟨_,⟨i.castSucc,rfl⟩,rfl⟩⟩
  have hy : y ∈ d.cycleImage J.cycle ∩ d.pathImage P :=
    ⟨Or.inl ⟨_,hv,rfl⟩,Or.inl ⟨_,⟨i.succ,rfl⟩,rfl⟩⟩
  have hLC : IsClosed L := (d.isCompact_graphImage VL EL).isClosed
  have hRC : IsClosed R := (d.isCompact_graphImage VR ER).isClosed
  have hcover' : d.cycleImage J.cycle ∩ d.pathImage P ⊆ Rᶜ ∪ Lᶜ := by
    intro p hp
    rcases hcover hp with h | h
    · exact Or.inl (fun hh => Set.disjoint_left.mp hLR h hh)
    · exact Or.inr (fun hh => Set.disjoint_left.mp hLR hh h)
  obtain ⟨p,hp,hpR,hpL⟩ := hconn Rᶜ Lᶜ hRC.isOpen_compl hLC.isOpen_compl hcover'
    ⟨x,hx,fun hh => Set.disjoint_left.mp hLR hxL hh⟩
    ⟨y,hy,fun hh => Set.disjoint_left.mp hLR hh hyR⟩
  exact (hcover hp).elim hpL hpR

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_contact_edge

namespace Q23.Repair

private theorem positiveRiver_vertex_of_boundary {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) {v : G.Vertex} (hv : v ∈ J.cycle.vertexSet) :
    d.vertexPoint v ∈ J.disk.closedDisk ∧ d.vertexPoint v ∉ J.disk.openDisk := by
  have hh := (J.mem_boundary_iff_vertex v).mpr hv
  rwa [J.disk.boundary_eq_closed_sdiff_open] at hh

/-- Whole physical span of one rail from the earliest contact with the
outer circle to the latest contact with the inner one. Both supports are the
original inclusive index intervals; no edge of the ambient induced graph
is added. -/
theorem positiveRiver_rail_span {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (r : Fin s) (c d : Fin a)
    (hcd : c.val < d.val) :
    ∃ (lo hi : Fin ((R.rail r).length+1)) (Q : GraphPath G),
      (R.rail r).vertex lo ∈ (R.circle c).cycle.vertexSet ∧
      (R.rail r).vertex hi ∈ (R.circle d).cycle.vertexSet ∧
      (∀ i, (R.rail r).vertex i ∈ (R.circle c).cycle.vertexSet → lo.val ≤ i.val) ∧
      (∀ i, (R.rail r).vertex i ∈ (R.circle d).cycle.vertexSet → i.val ≤ hi.val) ∧
      Q.start = (R.rail r).vertex lo ∧ Q.finish = (R.rail r).vertex hi ∧
      Q.vertexSet ⊆ (R.rail r).vertexSet ∧ Q.edgeSet ⊆ (R.rail r).edgeSet ∧
      (∀ j : Fin a, c.val ≤ j.val → j.val ≤ d.val →
        (Q.vertexSet ∩ (R.circle j).cycle.vertexSet).Nonempty) ∧
      A.drawing.pathImage Q ⊆ closedAnnulus (R.circle c).disk (R.circle d).disk := by
  classical
  let P := R.rail r
  let ix (j : Fin a) := Finset.univ.filter (fun k : Fin (P.length+1) =>
    P.vertex k ∈ (R.circle j).cycle.vertexSet)
  obtain ⟨p,hp,_⟩ := R.circles_met_in_order r
  have hix (j : Fin a) : (ix j).Nonempty := ⟨p j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp j⟩⟩
  let lo := (ix c).min' (hix c)
  let hi := (ix d).max' (hix d)
  have hlo := (Finset.mem_filter.mp ((ix c).min'_mem (hix c))).2
  have hhi := (Finset.mem_filter.mp ((ix d).max'_mem (hix d))).2
  have hlomin (i) (hh : P.vertex i ∈ (R.circle c).cycle.vertexSet) : lo.val ≤ i.val :=
    (ix c).min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hhimax (i) (hh : P.vertex i ∈ (R.circle d).cycle.vertexSet) : i.val ≤ hi.val :=
    (ix d).le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hlt := R.toWeakRailedAnnulus.contact_indices_lt c d hcd r lo hi hlo hhi
  obtain ⟨Q,_,hQs,hQt,hQV,hQE⟩ := P.interval_exact lo hi hlt.le
  refine ⟨lo,hi,Q,hlo,hhi,hlomin,hhimax,hQs,hQt, ?_,?_,?_,?_⟩
  · rw [hQV]
    rintro _ ⟨i,_,_,rfl⟩
    exact ⟨i,rfl⟩
  · rw [hQE]
    rintro _ ⟨i,_,_,rfl⟩
    exact ⟨i,rfl⟩
  · intro j hcl hjd
    have hl : lo.val ≤ (p j).val := by
      rcases lt_or_eq_of_le hcl with h | h
      · exact (R.toWeakRailedAnnulus.contact_indices_lt c j h r lo (p j) hlo (hp j)).le
      · have he : j = c := (Fin.ext h).symm
        subst j
        exact hlomin _ (hp c)
    have hr : (p j).val ≤ hi.val := by
      rcases lt_or_eq_of_le hjd with h | h
      · exact (R.toWeakRailedAnnulus.contact_indices_lt j d h r (p j) hi (hp j) hhi).le
      · have he : j = d := Fin.ext h
        subst j
        exact hhimax _ (hp d)
    exact ⟨_,hQV.symm ▸ ⟨p j,hl,hr,rfl⟩,hp j⟩
  · have hlocal (i : Fin P.length) : P.edge i ∈ A.drawing.localEdges :=
      R.rail_edges_local r ⟨i,rfl⟩
    let o : Fin a := ⟨0,by have := R.circles_at_least_two; omega⟩
    let z : Fin a := ⟨a-1,by have := R.circles_at_least_two; omega⟩
    have heqZ := R.inner_boundary z (by dsimp [z]; have := R.circles_at_least_two; omega)
    have hStart : A.drawing.vertexPoint P.start ∉ (R.circle d).disk.closedDisk := by
      have ht : A.drawing.vertexPoint P.start ∈ A.drawing.cycleImage (R.circle o).cycle ∩
          A.drawing.pathImage (R.rail r) := by
        rw [R.outer_contact_endpoint o r rfl]
        rfl
      have hAbs := ht.1
      rw [(R.circle o).image_eq_boundary,(R.circle o).disk.boundary_eq_closed_sdiff_open] at hAbs
      exact fun h => hAbs.2 (R.nested o d (by dsimp [o]; omega) h)
    have hFinish : A.drawing.vertexPoint P.finish ∈ (R.circle c).disk.openDisk := by
      have hh := R.finish_on_inner r
      rw [A.inner.boundary_eq_closed_sdiff_open] at hh
      exact R.nested c z (by dsimp [z]; have := d.isLt; omega) (heqZ.symm ▸ hh.1)
    have inside (i : Fin (P.length+1)) (hli : lo.val ≤ i.val)
        (hOff : P.vertex i ∉ (R.circle c).cycle.vertexSet) :
        A.drawing.vertexPoint (P.vertex i) ∈ (R.circle c).disk.openDisk := by
      have havoid (k : Fin (P.length+1)) (hk : i.val ≤ k.val) :
          P.vertex k ∉ (R.circle c).cycle.vertexSet := by
        intro h
        exact hOff (R.toWeakRailedAnnulus.contact_indices_convex c r lo k i hli hk hlo h)
      have h := (R.circle c).circle_inside_iff_path_interval P i (Fin.last P.length)
        (fun k hk _ => havoid k hk) (fun k _ _ => hlocal k)
        (Fin.last P.length) (Nat.le_of_lt_succ i.isLt) le_rfl
      exact h.mpr hFinish
    have outside (i : Fin (P.length+1)) (hih : i.val ≤ hi.val)
        (hOff : P.vertex i ∉ (R.circle d).cycle.vertexSet) :
        A.drawing.vertexPoint (P.vertex i) ∉ (R.circle d).disk.closedDisk := by
      have havoid (k : Fin (P.length+1)) (hk : k.val ≤ i.val) :
          P.vertex k ∉ (R.circle d).cycle.vertexSet := by
        intro h
        exact hOff (R.toWeakRailedAnnulus.contact_indices_convex d r k hi i hk hih h hhi)
      rcases (R.circle d).path_interval_one_side P 0 i (fun k _ hk => havoid k hk)
        (fun k _ _ => hlocal k) with h | h
      · exact (hStart (combing_openDisk_subset_closedDisk _ (h.1 0 le_rfl (Nat.zero_le _)))).elim
      · exact h.1 i (Nat.zero_le _) le_rfl
    have hcEdge (i : Fin P.length) (hli : lo.val ≤ i.val) :
        A.drawing.edgeImage (P.edge i) ⊆ (R.circle c).disk.closedDisk := by
      have hg (v w : G.Vertex) (hinc : G.Incident (P.edge i) v w)
          (hv : A.drawing.vertexPoint v ∈ (R.circle c).disk.openDisk) :
          A.drawing.edgeImage (P.edge i) ⊆ (R.circle c).disk.closedDisk := by
        obtain ⟨he,h⟩ := (R.circle c).innerEdge_of_incident_inner (hlocal i) hinc hv
        have hR := A.drawing.edge_range_subset_of_open_subset_closed _ he
          (R.circle c).disk.closedDisk_isClosed (h.trans (combing_openDisk_subset_closedDisk _))
        intro x hx
        obtain ⟨he',hp'⟩ := Set.mem_iUnion.mp hx
        exact hR hp'
      by_cases h₁ : P.vertex i.castSucc ∈ (R.circle c).cycle.vertexSet
      · by_cases h₂ : P.vertex i.succ ∈ (R.circle c).cycle.vertexSet
        · have hE := positiveRiver_contact_edge (R.circle c) P i (hlocal i) h₁ h₂
            (R.circle_rail_connected c r).isPreconnected
          intro x hx
          have hx' : x ∈ A.drawing.cycleImage (R.circle c).cycle :=
            Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hE,hx⟩⟩)
          rw [(R.circle c).image_eq_boundary,(R.circle c).disk.boundary_eq_closed_sdiff_open] at hx'
          exact hx'.1
        · exact hg _ _ ((P.incidence i).elim Or.inr Or.inl)
            (inside i.succ (by change lo.val ≤ i.val+1; omega) h₂)
      · exact hg _ _ (P.incidence i) (inside i.castSucc hli h₁)
    have hdEdge (i : Fin P.length) (hih : i.val < hi.val) :
        A.drawing.edgeImage (P.edge i) ⊆ (R.circle d).disk.openDiskᶜ := by
      by_cases h₁ : P.vertex i.castSucc ∈ (R.circle d).cycle.vertexSet
      · by_cases h₂ : P.vertex i.succ ∈ (R.circle d).cycle.vertexSet
        · have hE := positiveRiver_contact_edge (R.circle d) P i (hlocal i) h₁ h₂
            (R.circle_rail_connected d r).isPreconnected
          intro x hx
          have hx' : x ∈ A.drawing.cycleImage (R.circle d).cycle :=
            Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hE,hx⟩⟩)
          rw [(R.circle d).image_eq_boundary,(R.circle d).disk.boundary_eq_closed_sdiff_open] at hx'
          exact hx'.2
        · exact positiveRiver_edge_closedExterior (R.circle d) (hlocal i)
            ((P.incidence i).elim Or.inr Or.inl)
            (outside i.succ (by change i.val+1 ≤ hi.val; omega) h₂)
      · exact positiveRiver_edge_closedExterior (R.circle d) (hlocal i)
          (P.incidence i) (outside i.castSucc hih.le h₁)
    rintro x (⟨v,hv,rfl⟩ | hx)
    · rw [hQV] at hv
      obtain ⟨i,hli,hih,rfl⟩ := hv
      refine ⟨?_,?_⟩
      · by_cases h : P.vertex i ∈ (R.circle c).cycle.vertexSet
        · exact (positiveRiver_vertex_of_boundary (R.circle c) h).1
        · exact combing_openDisk_subset_closedDisk _ (inside i hli h)
      · by_cases h : P.vertex i ∈ (R.circle d).cycle.vertexSet
        · exact (positiveRiver_vertex_of_boundary (R.circle d) h).2
        · exact fun hh => outside i hih h (combing_openDisk_subset_closedDisk _ hh)
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hx
      obtain ⟨heQ,hx⟩ := Set.mem_iUnion.mp he
      rw [hQE] at heQ
      obtain ⟨i,hli,hih,rfl⟩ := heQ
      exact ⟨hcEdge i hli hx,hdEdge i hih hx⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_rail_span

namespace Q23.Repair

theorem LocalDrawing.pathImage_mono_support {G : FiniteMultigraph} (d : LocalDrawing G)
    {P Q : GraphPath G} (hV : P.vertexSet ⊆ Q.vertexSet) (hE : P.edgeSet ⊆ Q.edgeSet) :
    d.pathImage P ⊆ d.pathImage Q := by
  intro x hx
  rcases hx with ⟨v,hv,rfl⟩ | h
  · exact Or.inl ⟨v,hV hv,rfl⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp h
    obtain ⟨he,ht⟩ := mem_iUnion.mp he
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hE he,ht⟩⟩)

theorem AnnularRiverCut.river_in_closed_work {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s b : ℕ} {R : RailedAnnulus A a s}
    {S : GraphCycle G} {hfit : 2*b+2 ≤ a} (cut : AnnularRiverCut R S b hfit)
    (i : Fin cut.count) : A.drawing.pathImage (cut.river i) ⊆
      R.toWeakRailedAnnulus.trimClosed 1 cut.work_fit := by
  let o := R.toWeakRailedAnnulus.trimOuterIndex 1 cut.work_fit
  let z := R.toWeakRailedAnnulus.trimInnerIndex 1 cut.work_fit
  have hoz : o.val < z.val := by
    have := cut.work_fit
    dsimp [o,z,WeakRailedAnnulus.trimOuterIndex,WeakRailedAnnulus.trimInnerIndex]
    omega
  intro p hp
  by_cases hs : p = A.drawing.vertexPoint (cut.river i).start
  · rw [hs]
    have h := (R.circle o).mem_boundary_iff_vertex _ |>.mpr (cut.river_start_on_outer i)
    rw [(R.circle o).disk.boundary_eq_closed_sdiff_open] at h
    exact ⟨h.1,fun h' => h.2 (R.nested o z hoz (combing_openDisk_subset_closedDisk _ h'))⟩
  by_cases hf : p = A.drawing.vertexPoint (cut.river i).finish
  · rw [hf]
    have h := (R.circle z).mem_boundary_iff_vertex _ |>.mpr (cut.river_finish_on_inner i)
    rw [(R.circle z).disk.boundary_eq_closed_sdiff_open] at h
    exact ⟨combing_openDisk_subset_closedDisk _ (R.nested o z hoz h.1),h.2⟩
  have h := cut.river_interior_in_work i ⟨hp,fun h => h.elim hs hf⟩
  exact ⟨combing_openDisk_subset_closedDisk _ h.1,
    fun h' => h.2 (combing_openDisk_subset_closedDisk _ h')⟩

theorem WeakRailedAnnulus.trimClosed_subset_early_work {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s b : ℕ} (R : WeakRailedAnnulus A a s)
    (hb : 1 < b) (hfit : 2*b+2 ≤ a) (hwork : 2*1+2 ≤ a) :
    R.trimClosed b hfit ⊆ R.trimClosed 1 hwork := by
  intro p hp
  refine ⟨combing_openDisk_subset_closedDisk _ (R.nested _ _ ?_ hp.1),?_⟩
  · dsimp [WeakRailedAnnulus.trimOuterIndex]; omega
  · intro h
    exact hp.2 (R.nested _ _ (by dsimp [WeakRailedAnnulus.trimInnerIndex]; omega)
      (combing_openDisk_subset_closedDisk _ h))

/-- Actual outer routing pieces from Step 4, before splitting root incidences.
The routing layer is allowed to start at the outer boundary of the retained
closed trim, while a river prefix may wander strictly outside that layer. -/
structure PositiveRiverOuterStrip {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2 * b + 2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (m : ℕ) (hroom : b + m ≤ a) (hm : 0 < m) where
  P : Fin cut.count → GraphPath G
  Q : Fin s → GraphPath G
  index : (i : Fin cut.count) → Fin ((cut.river i).length+1)
  prefix_support : ∀ i, P i = positiveRiver_prefix (cut.river i) (index i)
  prefix_starts : ∀ i, (P i).start = (cut.river i).start
  prefix_positive : ∀ i, 0 < (P i).length
  prefix_contacts : ∀ i,
    (P i).finish ∈ (R.circle ⟨b+m-1,by omega⟩).cycle.vertexSet
  prefix_first : ∀ i (j : Fin ((P i).length+1)), j.val < (P i).length →
    (P i).vertex j ∉ (R.circle ⟨b+m-1,by omega⟩).cycle.vertexSet
  prefixes_meet_only_at_roots : ∀ i j, i ≠ j →
    Disjoint ((P i).vertexSet \ {(P i).start}) (P j).vertexSet
  prefix_hits : ∀ i (j : Fin m),
    ((P i).vertexSet ∩ (R.circle ⟨b+j.val,by have := j.isLt; omega⟩).cycle.vertexSet).Nonempty
  rail_hits : ∀ i (j : Fin m),
    ((Q i).vertexSet ∩ (R.circle ⟨b+j.val,by have := j.isLt; omega⟩).cycle.vertexSet).Nonempty
  rail_vertices : ∀ i, (Q i).vertexSet ⊆ (R.rail i).vertexSet
  rail_edges : ∀ i, (Q i).edgeSet ⊆ (R.rail i).edgeSet
  rail_endpoints : ∀ i, ∃ lo hi : Fin ((R.rail i).length+1),
    (Q i).start = (R.rail i).vertex lo ∧ (Q i).finish = (R.rail i).vertex hi ∧
    (R.rail i).vertex lo ∈ (R.circle ⟨b,by omega⟩).cycle.vertexSet ∧
    (R.rail i).vertex hi ∈ (R.circle ⟨b+m-1,by omega⟩).cycle.vertexSet ∧
    (∀ k, (R.rail i).vertex k ∈ (R.circle ⟨b,by omega⟩).cycle.vertexSet → lo.val ≤ k.val) ∧
    (∀ k, (R.rail i).vertex k ∈ (R.circle ⟨b+m-1,by omega⟩).cycle.vertexSet → k.val ≤ hi.val)
  prefix_retained : ∀ i, (P i).vertexSet ∩ riverRetainedVertices S cut.river = {(P i).start}
  circle_retained : ∀ j : Fin m,
    Disjoint (R.circle ⟨b+j.val,by have := j.isLt; omega⟩).cycle.vertexSet
      (riverRetainedVertices S cut.river)
  rail_retained : ∀ i, Disjoint (Q i).vertexSet (riverRetainedVertices S cut.river)
  retained : positiveRiver_routeVertices P
      (fun j : Fin m => (R.circle ⟨b+j.val,by have := j.isLt; omega⟩).cycle) Q ∩
        riverRetainedVertices S cut.river = Set.range (fun i => (cut.river i).start)
  trace : ∀ L : GraphPath G, (∃ i, L.start = (cut.river i).start) →
    L.edgeSet ⊆ positiveRiver_routeEdges P
      (fun j : Fin m => (R.circle ⟨b+j.val,by have := j.isLt; omega⟩).cycle) Q →
    A.drawing.pathImage L ⊆ (R.circle ⟨b+m-1,by omega⟩).disk.openDiskᶜ
  work_trace : ∀ L : GraphPath G, (∃ i, L.start = (cut.river i).start) →
    L.edgeSet ⊆ positiveRiver_routeEdges P
      (fun j : Fin m => (R.circle ⟨b+j.val,by have := j.isLt; omega⟩).cycle) Q →
    A.drawing.pathImage L ⊆ R.toWeakRailedAnnulus.trimClosed 1 cut.work_fit

/-- Build the real first-end routing buffer. In manuscript notation the
application has b=2τ+4, m=2τ+2; using general indices leaves the layer
arithmetic transparent and strictly weaker than the available margin. -/
theorem positiveRiver_outer_strip {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (m : ℕ) (hb : 1 < b) (hm : 2 ≤ m)
    (hroom : b+m ≤ a) (hdeep : b+m-1 < a-1-b) :
    Nonempty (PositiveRiverOuterStrip cut m hroom (by omega)) := by
  classical
  let W := R.toWeakRailedAnnulus
  let c : Fin a := ⟨b,by omega⟩
  let d : Fin a := ⟨b+m-1,by omega⟩
  let D (j : Fin m) : Fin a := ⟨b+j.val,by have := j.isLt; omega⟩
  let C (j : Fin m) := (R.circle (D j)).cycle
  let V := riverRetainedVertices S cut.river
  let o := W.trimOuterIndex 1 cut.work_fit
  let z := W.trimInnerIndex 1 cut.work_fit
  have hod : o.val < d.val := by dsimp [o,W,d,WeakRailedAnnulus.trimOuterIndex]; omega
  have hdz : d.val < z.val := by dsimp [d,z,W,WeakRailedAnnulus.trimInnerIndex]; omega
  choose j hj hFirst hV hMeet using fun i => positiveRiver_cut_prefix cut i d hod hdz
  let P (i : Fin cut.count) := positiveRiver_prefix (cut.river i) (j i)
  have hPS (i) : (P i).start = (cut.river i).start := rfl
  have hStart (i) : A.drawing.vertexPoint (cut.river i).start ∉ (R.circle d).disk.closedDisk :=
    fun h => (positiveRiver_vertex_of_boundary (R.circle o) (cut.river_start_on_outer i)).2
      (R.nested o d hod h)
  have hFinish (i) : A.drawing.vertexPoint (cut.river i).finish ∈ (R.circle d).disk.openDisk :=
    R.nested d z hdz (positiveRiver_vertex_of_boundary (R.circle z) (cut.river_finish_on_inner i)).1
  have hPout (i) : A.drawing.pathImage (P i) ⊆ (R.circle d).disk.openDiskᶜ :=
    positiveRiver_prefix_closedExterior (R.circle d) (cut.river i)
      (cut.river_edges_local i) (j i) (hj i) (hFirst i) (hStart i)
  have hPsub (i) : (P i).vertexSet ⊆ (cut.river i).vertexSet := by
    rw [(positiveRiver_prefix_support (cut.river i) (j i)).2.2.1]
    rintro _ ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  have hPnofinish (i) : (cut.river i).finish ∉ (P i).vertexSet := by
    intro hh
    exact hPout i (Or.inl ⟨_,hh,rfl⟩) (hFinish i)
  have hPos (i) : 0 < (P i).length := by
    by_contra! hn
    change (j i).val ≤ 0 at hn
    have he : j i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hn)
    have hh := hj i
    rw [he] at hh
    exact hStart i (positiveRiver_vertex_of_boundary (R.circle d) hh).1
  have hPMeet (i) (k : Fin m) :
      ((P i).vertexSet ∩ (C k).vertexSet).Nonempty :=
    hMeet i (D k) (by dsimp [D,o,W,WeakRailedAnnulus.trimOuterIndex]; omega)
      (by dsimp [D,d]; have := k.isLt; omega)
  have hcd : c.val < d.val := by dsimp [c,d]; omega
  choose lo hi Q hlo hhi hmin hmax hQs hQt hQV hQE hQMeet hQimg using
    fun i => positiveRiver_rail_span R i c d hcd
  have hQout (i) : A.drawing.pathImage (Q i) ⊆ (R.circle d).disk.openDiskᶜ :=
    fun _ hx => (hQimg i hx).2
  have hCout (k : Fin m) : A.drawing.cycleImage (C k) ⊆ (R.circle d).disk.openDiskᶜ := by
    intro x hx
    change x ∈ A.drawing.cycleImage (R.circle (D k)).cycle at hx
    rw [(R.circle (D k)).image_eq_boundary,(R.circle (D k)).disk.boundary_eq_closed_sdiff_open] at hx
    have hk : (D k).val ≤ d.val := by dsimp [D,d]; have := k.isLt; omega
    rcases lt_or_eq_of_le hk with hlt | he
    · intro hh
      exact hx.2 (R.nested (D k) d hlt (combing_openDisk_subset_closedDisk _ hh))
    · have he' : D k = d := Fin.ext he
      rw [he'] at hx
      exact hx.2
  let e := W.trimInnerIndex b hfit
  have hde : d.val < e.val := hdeep
  have hQtrim (i) : A.drawing.pathImage (Q i) ⊆ W.trimClosed b hfit := by
    intro x hx
    have hh := hQimg i hx
    exact ⟨hh.1,fun h => hh.2 (R.nested d e hde (combing_openDisk_subset_closedDisk _ h))⟩
  have hCtrim (k : Fin m) : A.drawing.cycleImage (C k) ⊆ W.trimClosed b hfit := by
    intro x hx
    refine ⟨?_,fun h => hCout k hx (R.nested d e hde (combing_openDisk_subset_closedDisk _ h))⟩
    change x ∈ A.drawing.cycleImage (R.circle (D k)).cycle at hx
    rw [(R.circle (D k)).image_eq_boundary,(R.circle (D k)).disk.boundary_eq_closed_sdiff_open] at hx
    have hLe : c.val ≤ (D k).val := Nat.le_add_right _ _
    rcases lt_or_eq_of_le hLe with hLt | he
    · exact combing_openDisk_subset_closedDisk _ (R.nested c (D k) hLt hx.1)
    · change x ∈ (R.circle c).disk.closedDisk
      exact (show c = D k from Fin.ext he).symm ▸ hx.1
  have hCV (k : Fin m) : Disjoint (C k).vertexSet V :=
    Set.disjoint_left.mpr (fun v hc hv => Set.disjoint_left.mp cut.retained_avoids_trim
      (Or.inl ⟨v,hv,rfl⟩) (hCtrim k (Or.inl ⟨v,hc,rfl⟩)))
  have hQV' (i) : Disjoint (Q i).vertexSet V :=
    Set.disjoint_left.mpr (fun v hc hv => Set.disjoint_left.mp cut.retained_avoids_trim
      (Or.inl ⟨v,hv,rfl⟩) (hQtrim i (Or.inl ⟨v,hc,rfl⟩)))
  refine ⟨⟨P,Q,j,(fun _ => rfl),hPS,hPos, ?_,?_,?_,hPMeet,
    ?_,hQV,hQE,?_,hV,hCV,hQV',?_,?_,?_⟩⟩
  · intro i
    exact hj i
  · intro i k hk
    exact hFirst i ⟨k.val,by have := (j i).isLt; change k.val < (j i).val at hk; omega⟩ hk
  · intro i k hne
    refine Set.disjoint_left.mpr ?_
    intro v hv hv'
    apply Set.disjoint_left.mp (cut.rivers_meet_only_at_ends i k hne) _ (hPsub k hv')
    exact ⟨hPsub i hv.1,fun h => h.elim (fun he => hv.2 (he.trans (hPS i).symm))
      (fun he => hPnofinish i (he ▸ hv.1))⟩
  · intro i k
    exact hQMeet i (D k) (Nat.le_add_right _ _) (by dsimp [D,d]; have := k.isLt; omega)
  · intro i
    exact ⟨lo i,hi i,hQs i,hQt i,hlo i,hhi i,hmin i,hmax i⟩
  · simpa only [hPS] using positiveRiver_strict_retained P C Q V hV hCV hQV'
  · rintro L ⟨i,hi'⟩ hs
    exact positiveRiver_strict_trace A.drawing P C Q _ hPout hCout hQout L
      (Or.inr (Set.mem_iUnion.mpr ⟨i,⟨0,(hPS i).trans hi'.symm⟩⟩)) hs
  · rintro L ⟨i,hi'⟩ hs
    have hPwork (k : Fin cut.count) :
        A.drawing.pathImage (P k) ⊆ W.trimClosed 1 cut.work_fit := by
      apply (A.drawing.pathImage_mono_support (hPsub k) ?_).trans (cut.river_in_closed_work k)
      rw [(positiveRiver_prefix_support _ _).2.2.2]
      rintro _ ⟨j,_,rfl⟩
      exact ⟨j,rfl⟩
    have hwork := W.trimClosed_subset_early_work hb hfit cut.work_fit
    exact positiveRiver_strict_trace A.drawing P C Q _ hPwork
      (fun k => (hCtrim k).trans hwork) (fun k => (hQtrim k).trans hwork) L
      (Or.inr (Set.mem_iUnion.mpr ⟨i,⟨0,(hPS i).trans hi'.symm⟩⟩)) hs

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_outer_strip

namespace Q23.Repair

/-- Exact split-copy consumption interface. In addition to the Menger
carriers it records which original edges really occur and which old vertices
now disappear from all incidences. No output linkage is a field. -/
structure PositiveRiverSplitCarriers {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G) (Q : Fin s → GraphPath G)
    (V : Set G.Vertex) where
  E : Finset G.Edge
  E_exact : (↑E : Set G.Edge) = positiveRiver_routeEdges P C Q
  attach : Fin r ↪ E
  atSource : Fin r → Bool
  root_project : ∀ i,
    positiveRiver_unsplitVertex attach atSource (Fin.natAdd G.vertexCount i) = (P i).start
  splitP : Fin r → GraphPath (positiveRiver_strictSplit E attach atSource)
  splitC : Fin m → GraphCycle (positiveRiver_strictSplit E attach atSource)
  splitQ : Fin s → GraphPath (positiveRiver_strictSplit E attach atSource)
  P_start : ∀ i, (splitP i).start = Fin.natAdd G.vertexCount i
  Q_finish : ∀ i, (splitQ i).finish = Fin.castAdd r (Q i).finish
  P_dis : ∀ i j, i ≠ j → Disjoint (splitP i).vertexSet (splitP j).vertexSet
  C_dis : ∀ i j, i ≠ j → Disjoint (splitC i).vertexSet (splitC j).vertexSet
  Q_dis : ∀ i j, i ≠ j → Disjoint (splitQ i).vertexSet (splitQ j).vertexSet
  P_hits : ∀ i j, ((splitP i).vertexSet ∩ (splitC j).vertexSet).Nonempty
  Q_hits : ∀ i j, ((splitQ i).vertexSet ∩ (splitC j).vertexSet).Nonempty
  P_roots_retained : ∀ i, (P i).start ∈ V
  root_incidence : ∀ (u : G.Vertex), u ∈ V →
    ∀ e : (positiveRiver_strictSplit E attach atSource).Edge,
      ¬ (positiveRiver_strictSplit E attach atSource).IncidentAt e (Fin.castAdd r u)

/-- Menger in the strict split graph is consumed here, and its paths are
put back in the original graph. Only the roots can agree after projection;
the route never traverses an old retained vertex. -/
theorem positiveRiver_consume_split_carriers {G : FiniteMultigraph} {r m s : ℕ}
    {P : Fin r → GraphPath G} {C : Fin m → GraphCycle G} {Q : Fin s → GraphPath G}
    {V : Set G.Vertex} (F : PositiveRiverSplitCarriers P C Q V)
    (hrm : r ≤ m) (hrs : r ≤ s) :
    ∃ (out : Fin r ↪ Fin s) (L : Fin r → GraphPath G),
      (∀ i, (L i).start = (P i).start ∧ (L i).finish = (Q (out i)).finish ∧
        (L i).edgeSet ⊆ positiveRiver_routeEdges P C Q ∧
        Disjoint ((L i).vertexSet \ {(L i).start}) V) ∧
      (∀ i j, i ≠ j →
        Disjoint ((L i).vertexSet \ {(L i).start}) (L j).vertexSet) := by
  classical
  obtain ⟨out,L,hLt,hLd⟩ := positiveRiver_route_menger F.splitP F.splitC F.splitQ
    hrm hrs F.P_dis F.C_dis F.Q_dis F.P_hits F.Q_hits
  have hstart (i) : (L i).start = Fin.natAdd G.vertexCount i := (hLt i).1.trans (F.P_start i)
  have hfinish (i) : (L i).finish = Fin.castAdd r (Q (out i)).finish :=
    (hLt i).2.1.trans (F.Q_finish (out i))
  have hstep (i) (j : Fin ((L i).length+1)) (hj : j ≠ 0) (u : G.Vertex)
      (hu : (L i).vertex j = Fin.castAdd r u) : u ∉ V := by
    intro hv
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    let k : Fin (L i).length := ⟨j.val-1,by have := j.isLt; omega⟩
    have heq : k.succ = j := Fin.ext (by change j.val-1+1 = j.val; omega)
    have h := (L i).incidence k
    rw [heq,hu] at h
    exact F.root_incidence u hv _ (h.elim (fun a => Or.inr a.2) (fun a => Or.inl a.1))
  have hOld (i) (j : Fin ((L i).length+1)) (hj : j ≠ 0) :
      ∃ u : G.Vertex, (L i).vertex j = Fin.castAdd r u := by
    have hcases (w : Fin (G.vertexCount+r)) :
        (∃ u : G.Vertex,w = Fin.castAdd r u) ∨ ∃ i : Fin r,w = Fin.natAdd G.vertexCount i :=
      Fin.addCases (motive := fun w => (∃ u : G.Vertex,w = Fin.castAdd r u) ∨
        ∃ i : Fin r,w = Fin.natAdd G.vertexCount i)
        (fun u => Or.inl ⟨u,rfl⟩) (fun k => Or.inr ⟨k,rfl⟩) w
    rcases hcases ((L i).vertex j) with h | ⟨k,hk⟩
    · exact h
    · exfalso
      rcases positiveRiver_split_roots_only_endpoints F.E F.attach F.atSource (L i) k j hk with h | h
      · exact hj (Fin.ext h)
      · have he : j = Fin.last (L i).length := Fin.ext h
        have hh : Fin.castAdd r (Q (out i)).finish = Fin.natAdd G.vertexCount k :=
          (hfinish i).symm.trans (by unfold GraphPath.finish; rwa [← he])
        have h := congrArg Fin.val hh
        simp only [Fin.val_castAdd,Fin.val_natAdd] at h
        have := (Q (out i)).finish.isLt
        omega
  have hp i := positiveRiver_project_split_path F.E F.attach F.atSource (L i) i
    (Q (out i)).finish (hstart i) (hfinish i) (by
      intro j hj u hu he
      exact hstep i j hj u hu (he.symm ▸ (F.root_project i).symm ▸ F.P_roots_retained i))
  choose K hK hKV hKE hKs hKt using hp
  have hks (i) : (K i).start = (P i).start := (hKs i).trans (F.root_project i)
  have hLift (i) (u : G.Vertex) (hu : u ∈ (K i).vertexSet) (hno : u ≠ (K i).start) :
      Fin.castAdd r u ∈ (L i).vertexSet ∧ u ∉ V := by
    obtain ⟨k,hk⟩ := hu
    let j : Fin ((L i).length+1) := Fin.cast (congrArg (·+1) (hK i)) k
    have hj : j ≠ 0 := by
      intro hh
      have hzero : k = 0 := Fin.ext (by have := congrArg Fin.val hh; exact this)
      subst k
      exact hno hk.symm
    obtain ⟨v,hv⟩ := hOld i j hj
    have he := hKV i j
    have hjk : Fin.cast (congrArg (· + 1) (hK i).symm) j = k := Fin.ext rfl
    rw [hjk,hk,hv,positiveRiver_unsplitVertex,Fin.addCases_left] at he
    change u = v at he
    subst v
    exact ⟨⟨j,hv⟩,hstep i j hj u hv⟩
  refine ⟨out,K,?_,?_⟩
  · intro i
    refine ⟨hks i,hKt i,?_,Set.disjoint_left.mpr ?_⟩
    · rintro e ⟨k,rfl⟩
      have he := hKE i (Fin.cast (hK i) k)
      rw [show Fin.cast (hK i).symm (Fin.cast (hK i) k) = k from Fin.ext rfl] at he
      rw [← F.E_exact,he]
      exact (positiveRiver_strictEdgeEquiv F.E _).property
    · intro u hu huv
      exact (hLift i u hu.1 hu.2).2 huv
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro v hvi hvj
    have hi := hLift i v hvi.1 hvi.2
    have hvjn : v ≠ (K j).start := fun he => hi.2 (he.symm ▸ (hks j).symm ▸ F.P_roots_retained j)
    exact Set.disjoint_left.mp (hLd i j hij) hi.1 (hLift j v hvj hvjn).1


theorem positiveRiver_consume_split_carriers_first {G : FiniteMultigraph} {r m s : ℕ}
    {P : Fin r → GraphPath G} {C : Fin m → GraphCycle G} {Q : Fin s → GraphPath G}
    {V : Set G.Vertex} (F : PositiveRiverSplitCarriers P C Q V)
    (hPos : ∀ i, 0 < (P i).length)
    (hAttach : ∀ i, (F.attach i).val = (P i).edge ⟨0,hPos i⟩)
    (hrm : r ≤ m) (hrs : r ≤ s) :
    ∃ (out : Fin r ↪ Fin s) (L : Fin r → GraphPath G),
      (∀ i, (L i).start = (P i).start ∧ (L i).finish = (Q (out i)).finish ∧
        (L i).edgeSet ⊆ positiveRiver_routeEdges P C Q ∧
        Disjoint ((L i).vertexSet \ {(L i).start}) V) ∧
      (∀ i j, i ≠ j →
        Disjoint ((L i).vertexSet \ {(L i).start}) (L j).vertexSet) ∧
      (∀ i, ∃ h : 0 < (L i).length, (L i).edge ⟨0,h⟩ = (P i).edge ⟨0,hPos i⟩) := by
  classical
  obtain ⟨out,L,hLt,hLd⟩ := positiveRiver_route_menger F.splitP F.splitC F.splitQ
    hrm hrs F.P_dis F.C_dis F.Q_dis F.P_hits F.Q_hits
  have hstart (i) : (L i).start = Fin.natAdd G.vertexCount i := (hLt i).1.trans (F.P_start i)
  have hfinish (i) : (L i).finish = Fin.castAdd r (Q (out i)).finish :=
    (hLt i).2.1.trans (F.Q_finish (out i))
  have hstep (i) (j : Fin ((L i).length+1)) (hj : j ≠ 0) (u : G.Vertex)
      (hu : (L i).vertex j = Fin.castAdd r u) : u ∉ V := by
    intro hv
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    let k : Fin (L i).length := ⟨j.val-1,by have := j.isLt; omega⟩
    have heq : k.succ = j := Fin.ext (by change j.val-1+1 = j.val; omega)
    have h := (L i).incidence k
    rw [heq,hu] at h
    exact F.root_incidence u hv _ (h.elim (fun a => Or.inr a.2) (fun a => Or.inl a.1))
  have hOld (i) (j : Fin ((L i).length+1)) (hj : j ≠ 0) :
      ∃ u : G.Vertex, (L i).vertex j = Fin.castAdd r u := by
    have hcases (w : Fin (G.vertexCount+r)) :
        (∃ u : G.Vertex,w = Fin.castAdd r u) ∨ ∃ i : Fin r,w = Fin.natAdd G.vertexCount i :=
      Fin.addCases (motive := fun w => (∃ u : G.Vertex,w = Fin.castAdd r u) ∨
        ∃ i : Fin r,w = Fin.natAdd G.vertexCount i)
        (fun u => Or.inl ⟨u,rfl⟩) (fun k => Or.inr ⟨k,rfl⟩) w
    rcases hcases ((L i).vertex j) with h | ⟨k,hk⟩
    · exact h
    · exfalso
      rcases positiveRiver_split_roots_only_endpoints F.E F.attach F.atSource (L i) k j hk with h | h
      · exact hj (Fin.ext h)
      · have he : j = Fin.last (L i).length := Fin.ext h
        have hh : Fin.castAdd r (Q (out i)).finish = Fin.natAdd G.vertexCount k :=
          (hfinish i).symm.trans (by unfold GraphPath.finish; rwa [← he])
        have h := congrArg Fin.val hh
        simp only [Fin.val_castAdd,Fin.val_natAdd] at h
        have := (Q (out i)).finish.isLt
        omega
  have hp i := positiveRiver_project_split_path F.E F.attach F.atSource (L i) i
    (Q (out i)).finish (hstart i) (hfinish i) (by
      intro j hj u hu he
      exact hstep i j hj u hu (he.symm ▸ (F.root_project i).symm ▸ F.P_roots_retained i))
  choose K hK hKV hKE hKs hKt using hp
  have hks (i) : (K i).start = (P i).start := (hKs i).trans (F.root_project i)
  have hLift (i) (u : G.Vertex) (hu : u ∈ (K i).vertexSet) (hno : u ≠ (K i).start) :
      Fin.castAdd r u ∈ (L i).vertexSet ∧ u ∉ V := by
    obtain ⟨k,hk⟩ := hu
    let j : Fin ((L i).length+1) := Fin.cast (congrArg (·+1) (hK i)) k
    have hj : j ≠ 0 := by
      intro hh
      have hzero : k = 0 := Fin.ext (by have := congrArg Fin.val hh; exact this)
      subst k
      exact hno hk.symm
    obtain ⟨v,hv⟩ := hOld i j hj
    have he := hKV i j
    have hjk : Fin.cast (congrArg (· + 1) (hK i).symm) j = k := Fin.ext rfl
    rw [hjk,hk,hv,positiveRiver_unsplitVertex,Fin.addCases_left] at he
    change u = v at he
    subst v
    exact ⟨⟨j,hv⟩,hstep i j hj u hv⟩
  refine ⟨out,K,?_,?_,?_⟩
  · intro i
    refine ⟨hks i,hKt i,?_,Set.disjoint_left.mpr ?_⟩
    · rintro e ⟨k,rfl⟩
      have he := hKE i (Fin.cast (hK i) k)
      rw [show Fin.cast (hK i).symm (Fin.cast (hK i) k) = k from Fin.ext rfl] at he
      rw [← F.E_exact,he]
      exact (positiveRiver_strictEdgeEquiv F.E _).property
    · intro u hu huv
      exact (hLift i u hu.1 hu.2).2 huv
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro v hvi hvj
    have hi := hLift i v hvi.1 hvi.2
    have hvjn : v ≠ (K j).start := fun he => hi.2 (he.symm ▸ (hks j).symm ▸ F.P_roots_retained j)
    exact Set.disjoint_left.mp (hLd i j hij) hi.1 (hLift j v hvj hvjn).1

  · intro i
    have hpos : 0 < (L i).length := by
      by_contra! hi
      have he : (L i).start = (L i).finish := by
        unfold GraphPath.start GraphPath.finish
        congr 1
        apply Fin.ext
        simp
        omega
      have hh := congrArg Fin.val ((hstart i).symm.trans (he.trans (hfinish i)))
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
      have := (Q (out i)).finish.isLt
      omega
    let k : Fin (L i).length := ⟨0,hpos⟩
    have hinc := (L i).incidence k
    have hr : (L i).vertex k.castSucc = Fin.natAdd G.vertexCount i := hstart i
    rw [hr] at hinc
    have hAt : (positiveRiver_strictSplit F.E F.attach F.atSource).IncidentAt
        ((L i).edge k) (Fin.natAdd G.vertexCount i) :=
      hinc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have hEq := (positiveRiver_split_root_incident_iff F.E F.attach F.atSource _ i).mp hAt
    refine ⟨by rw [hK i]; exact hpos, ?_⟩
    exact (hKE i k).trans ((congrArg Subtype.val hEq).trans (hAttach i))

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_consume_split_carriers
#print axioms Q23.Repair.positiveRiver_consume_split_carriers_first

namespace Q23.Repair

/-- One finite edge identity per named first incidence, even if two named
roots are the same old vertex. -/
theorem positiveRiver_prefix_firstEdges_injective {G : FiniteMultigraph} {r : ℕ}
    (P : Fin r → GraphPath G) (hp : ∀ i, 0 < (P i).length)
    (hd : ∀ i j, i ≠ j → Disjoint ((P i).vertexSet \ {(P i).start}) (P j).vertexSet) :
    Function.Injective (fun i => (P i).edge ⟨0,hp i⟩) := by
  intro i j he
  by_contra hij
  let k : Fin (P i).length := ⟨0,hp i⟩
  let l : Fin (P j).length := ⟨0,hp j⟩
  have hne : (P i).vertex k.succ ≠ (P i).start :=
    fun h => Nat.succ_ne_zero 0 (congrArg Fin.val ((P i).vertex_injective h))
  have hj := positiveRiver_path_edgeEnds (P j) (show (P i).edge k ∈ (P j).edgeSet from ⟨l,he.symm⟩)
  apply Set.disjoint_left.mp (hd i j hij) (show (P i).vertex k.succ ∈ _ from ⟨⟨k.succ,rfl⟩,hne⟩)
  rcases (P i).incidence k with ⟨_,hdst⟩ | ⟨hsrc,_⟩
  · exact hdst ▸ hj.2
  · exact hsrc ▸ hj.1

/-- Every edge in the outer strict union that still touches a retained vertex
is the first edge of one of the named river prefixes, at its designated root.
This is the exact isolation premise needed when the incidence is copied. -/
theorem positiveRiver_strict_incidence_is_first {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G) (Q : Fin s → GraphPath G)
    (V : Set G.Vertex) (hp : ∀ i, 0 < (P i).length)
    (hP : ∀ i, (P i).vertexSet ∩ V = {(P i).start})
    (hC : ∀ j, Disjoint (C j).vertexSet V) (hQ : ∀ k, Disjoint (Q k).vertexSet V)
    {e : G.Edge} {v : G.Vertex} (he : e ∈ positiveRiver_routeEdges P C Q)
    (hv : v ∈ V) (hInc : G.IncidentAt e v) :
    ∃ i, (P i).edge ⟨0,hp i⟩ = e ∧ (P i).start = v := by
  rcases he with (hc | hq) | h
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hc
    have hh := positiveRiver_cycle_edgeEnds _ hj
    exact (Set.disjoint_left.mp (hC j) (hInc.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2)) hv).elim
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hq
    have hh := positiveRiver_path_edgeEnds _ hk
    exact (Set.disjoint_left.mp (hQ k) (hInc.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2)) hv).elim
  · obtain ⟨i,⟨k,rfl⟩⟩ := Set.mem_iUnion.mp h
    have hh := positiveRiver_path_edgeEnds (P i) (show (P i).edge k ∈ (P i).edgeSet from ⟨k,rfl⟩)
    have hvP : v ∈ (P i).vertexSet := hInc.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2)
    have hEq : v ∈ (P i).vertexSet ∩ V := ⟨hvP,hv⟩
    rw [hP i] at hEq
    have hvEq : v = (P i).start := hEq
    have hok : (P i).vertex k.castSucc = (P i).start ∨ (P i).vertex k.succ = (P i).start := by
      rcases (P i).incidence k with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        rcases hInc with hu | hu
      · exact Or.inl (ha.symm.trans (hu.trans hvEq))
      · exact Or.inr (hb.symm.trans (hu.trans hvEq))
      · exact Or.inr (ha.symm.trans (hu.trans hvEq))
      · exact Or.inl (hb.symm.trans (hu.trans hvEq))
    have hk0 : k.val = 0 := by
      rcases hok with h | h
      · exact congrArg Fin.val ((P i).vertex_injective h)
      · have hh := congrArg Fin.val ((P i).vertex_injective h)
        change k.val + 1 = 0 at hh
        omega
    have hk : k = ⟨0,hp i⟩ := Fin.ext hk0
    exact ⟨i,congrArg (P i).edge hk.symm,hvEq.symm⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_prefix_firstEdges_injective
#print axioms Q23.Repair.positiveRiver_strict_incidence_is_first

namespace Q23.Repair

private theorem positiveRiver_path_edge_ne_loop {G : FiniteMultigraph}
    (P : GraphPath G) {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ≠ G.dst e := by
  obtain ⟨i,rfl⟩ := he
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have he := congrArg Fin.val h
    simp at he
  rcases P.incidence i with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact fun he => hne (P.vertex_injective (ha.symm.trans (he.trans hb)))
  · exact fun he => hne (P.vertex_injective (hb.symm.trans (he.symm.trans ha)))

private theorem positiveRiver_prefix_edges_disjoint {G : FiniteMultigraph} {r : ℕ}
    (P : Fin r → GraphPath G)
    (hd : ∀ i j, i ≠ j → Disjoint ((P i).vertexSet \ {(P i).start}) (P j).vertexSet) :
    ∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro e he he'
  have hl := positiveRiver_path_edgeEnds (P i) he
  have hr := positiveRiver_path_edgeEnds (P j) he'
  by_cases h : G.src e = (P i).start
  · exact Set.disjoint_left.mp (hd i j hij)
      ⟨hl.2,fun hh => positiveRiver_path_edge_ne_loop (P i) he (h.trans hh.symm)⟩ hr.2
  · exact Set.disjoint_left.mp (hd i j hij) ⟨hl.1,h⟩ hr.1

/-- Actual strict split carrier construction. Every attached edge is the
first edge of its own original prefix; each source graph vertex in V is
isolated after the copied incidences are detached. -/
theorem positiveRiver_build_split_carriers_first {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G) (Q : Fin s → GraphPath G)
    (V : Set G.Vertex)
    (hPos : ∀ i, 0 < (P i).length)
    (hPv : ∀ i, (P i).vertexSet ∩ V = {(P i).start})
    (hPd : ∀ i j, i ≠ j → Disjoint ((P i).vertexSet \ {(P i).start}) (P j).vertexSet)
    (hCv : ∀ i, Disjoint (C i).vertexSet V)
    (hQv : ∀ i, Disjoint (Q i).vertexSet V)
    (hCd : ∀ i j, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet)
    (hQd : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet)
    (hPC : ∀ i j, ((P i).vertexSet ∩ (C j).vertexSet).Nonempty)
    (hQC : ∀ i j, ((Q i).vertexSet ∩ (C j).vertexSet).Nonempty) :
    ∃ F : PositiveRiverSplitCarriers P C Q V, ∀ i, (F.attach i).val = (P i).edge ⟨0,hPos i⟩ := by
  classical
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  let U := positiveRiver_routeEdges P C Q
  let E := U.toFinite.toFinset
  have hE : (↑E : Set G.Edge) = U := Set.Finite.coe_toFinset _
  have hUE {e : G.Edge} (he : e ∈ U) : e ∈ E := by
    change e ∈ (↑E : Set G.Edge)
    rw [hE]
    exact he
  let e₀ (i : Fin r) := (P i).edge ⟨0,hPos i⟩
  have hPe (i) : (P i).edgeSet ⊆ U := fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩)
  have hCe (i) : (C i).edgeSet ⊆ U := fun _ h => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩))
  have hQe (i) : (Q i).edgeSet ⊆ U := fun _ h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩))
  have he₀P (i) : e₀ i ∈ (P i).edgeSet := ⟨_,rfl⟩
  let attach : Fin r ↪ E := ⟨(fun i => ⟨e₀ i,hUE (hPe i (he₀P i))⟩),
    fun _ _ h => positiveRiver_prefix_firstEdges_injective P hPos hPd (congrArg Subtype.val h)⟩
  let side (i) := decide (G.src (e₀ i) = (P i).start)
  let endpoint (e : G.Edge) (sd : Bool) := if sd then G.src e else G.dst e
  have hRootV (i) : (P i).start ∈ V := by
    have h : (P i).start ∈ (P i).vertexSet ∩ V := by rw [hPv]; rfl
    exact h.2
  have hOutside (i) (v : G.Vertex) (hv : v ∈ (P i).vertexSet)
      (hne : v ≠ (P i).start) : v ∉ V := by
    intro hv'
    have h : v ∈ (P i).vertexSet ∩ V := ⟨hv,hv'⟩
    rw [hPv] at h
    exact hne h
  have hSide (i) : endpoint (e₀ i) (side i) = (P i).start := by
    have hinc := (P i).incidence ⟨0,hPos i⟩
    by_cases h : G.src (e₀ i) = (P i).start
    · simp [endpoint,side,h]
    · have hh : G.dst (e₀ i) = (P i).start :=
        hinc.elim (fun ha => (h ha.1).elim) (fun ha => ha.2)
      simp [endpoint,side,h,hh]
  have hSide_unique (i) (sd : Bool) (h : endpoint (e₀ i) sd = (P i).start) :
      side i = sd := by
    cases sd
    · have hn : G.src (e₀ i) ≠ (P i).start := fun hh =>
        positiveRiver_path_edge_ne_loop (P i) (he₀P i) (hh.trans h.symm)
      simp [side,hn]
    · change G.src (e₀ i) = (P i).start at h
      simp [side,h]
  let H := positiveRiver_strictSplit E attach side
  let old (v : G.Vertex) : H.Vertex := Fin.castAdd r v
  let fresh (i : Fin r) : H.Vertex := Fin.natAdd G.vertexCount i
  have hnold (v : G.Vertex) (i : Fin r) : old v ≠ fresh i := by
    intro h
    have hh := congrArg Fin.val h
    change v.val = G.vertexCount + i.val at hh
    omega
  have hRoot (i) : positiveRiver_unsplitVertex attach side (fresh i) = (P i).start := by
    rw [show fresh i = Fin.natAdd G.vertexCount i from rfl,positiveRiver_unsplitVertex,Fin.addCases_right]
    exact hSide i
  have hNew (i) (e : E) (sd : Bool)
      (he : (e : G.Edge) = e₀ i) (hv : endpoint e sd = (P i).start) :
      positiveRiver_splitPlace attach side e sd (endpoint e sd) = fresh i := by
    change _ = Fin.natAdd G.vertexCount i
    apply (positiveRiver_splitPlace_eq_copy_iff _ _ _ _ _ _).mpr
    exact ⟨Subtype.ext he.symm,hSide_unique i sd (he ▸ hv)⟩
  have hOld (e : E) (sd : Bool) (hv : endpoint e sd ∉ V) :
      positiveRiver_splitPlace attach side e sd (endpoint e sd) = old (endpoint e sd) := by
    unfold positiveRiver_splitPlace
    split
    · rename_i hh
      obtain ⟨i,he,hs⟩ := hh
      exfalso
      apply hv
      have he' : e₀ i = (e : G.Edge) := congrArg Subtype.val he
      rw [← he',← hs,hSide]
      exact hRootV i
    · rfl
  have hIso (u : G.Vertex) (hu : u ∈ V) (e : H.Edge) : ¬ H.IncidentAt e (old u) := by
    intro h
    let a := positiveRiver_strictEdgeEquiv E e
    have hea : (a : G.Edge) ∈ U := hE ▸ a.property
    have hSD (sd : Bool)
        (hh : positiveRiver_splitPlace attach side a sd (endpoint a sd) = old u) : False := by
      have hProj := congrArg (positiveRiver_unsplitVertex attach side) hh
      have hBase : positiveRiver_unsplitVertex attach side
          (positiveRiver_splitPlace attach side a sd (endpoint a sd)) = endpoint a sd := by
        unfold positiveRiver_splitPlace positiveRiver_unsplitVertex
        split
        · rename_i hx
          have hs := Classical.choose_spec hx
          rw [Fin.addCases_right]
          change endpoint _ _ = endpoint _ _
          rw [hs.2,hs.1]
        · rw [Fin.addCases_left]
          rfl
      have hId : positiveRiver_unsplitVertex attach side (old u) = u := by
        change positiveRiver_unsplitVertex attach side (Fin.castAdd r u) = u
        rw [positiveRiver_unsplitVertex,Fin.addCases_left]
        rfl
      have hu' : endpoint a sd = u := hBase.symm.trans (hProj.trans hId)
      have hInc : G.IncidentAt (a : G.Edge) u := by
        cases sd
        · exact Or.inr hu'
        · exact Or.inl hu'
      obtain ⟨i,hi,hi'⟩ := positiveRiver_strict_incidence_is_first P C Q V hPos hPv hCv hQv hea hu hInc
      exact hnold u i (hh.symm.trans (hNew i a sd hi.symm (hu'.trans hi'.symm)))
    rcases h with h | h
    · exact hSD true h
    · exact hSD false h
  let f (i : Fin r) (v : G.Vertex) : H.Vertex :=
    if v = (P i).start then fresh i else old v
  have hfinj i : Function.Injective (f i) := by
    intro u v h
    by_cases hu : u = (P i).start <;> by_cases hv : v = (P i).start
    · exact hu.trans hv.symm
    · exact (hnold v i (by simpa [f,hu,hv] using h.symm)).elim
    · exact (hnold u i (by simpa [f,hu,hv] using h)).elim
    · have he : old u = old v := by simpa [f,hu,hv] using h
      exact Fin.ext (congrArg (fun v : H.Vertex => v.val) he)
  let ed (e : G.Edge) (h : e ∈ U) : H.Edge :=
    (positiveRiver_strictEdgeEquiv E).symm ⟨e,hUE h⟩
  have hEd (e : G.Edge) (h : e ∈ U) :
      positiveRiver_strictEdgeEquiv E (ed e h) = ⟨e,hUE h⟩ :=
    (positiveRiver_strictEdgeEquiv E).apply_symm_apply _
  have hPlaceP (i) (e : G.Edge) (he : e ∈ (P i).edgeSet) (sd : Bool) :
      positiveRiver_splitPlace attach side ⟨e,hUE (hPe i he)⟩ sd (endpoint e sd) =
        f i (endpoint e sd) := by
    have hv : endpoint e sd ∈ (P i).vertexSet := by
      have hh := positiveRiver_path_edgeEnds _ he
      cases sd
      · exact hh.2
      · exact hh.1
    by_cases h : endpoint e sd = (P i).start
    · have hInc : G.IncidentAt e (P i).start := by
        cases sd
        · exact Or.inr h
        · exact Or.inl h
      obtain ⟨j,hje,-⟩ := positiveRiver_strict_incidence_is_first
        P C Q V hPos hPv hCv hQv (hPe i he) (hRootV i) hInc
      have hji : j = i := by
        by_contra! hne
        exact Set.disjoint_left.mp (positiveRiver_prefix_edges_disjoint P hPd j i hne)
          (hje ▸ he₀P j) he
      subst j
      rw [show f i (endpoint e sd) = fresh i by simp [f,h]]
      exact hNew i _ sd hje.symm h
    · rw [show f i (endpoint e sd) = old (endpoint e sd) by unfold f; exact if_neg h]
      exact hOld _ sd (hOutside i _ hv h)
  have hLiftP (i) (k : Fin (P i).length) :
      H.Incident (ed ((P i).edge k) (hPe i ⟨k,rfl⟩))
        (f i ((P i).vertex k.castSucc)) (f i ((P i).vertex k.succ)) := by
    have h₁ := hPlaceP i ((P i).edge k) ⟨k,rfl⟩ true
    have h₂ := hPlaceP i ((P i).edge k) ⟨k,rfl⟩ false
    change positiveRiver_splitPlace attach side _ true (G.src ((P i).edge k)) = _ at h₁
    change positiveRiver_splitPlace attach side _ false (G.dst ((P i).edge k)) = _ at h₂
    unfold FiniteMultigraph.Incident
    change (_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _)
    have hsrc : H.src (ed ((P i).edge k) (hPe i ⟨k,rfl⟩)) = f i (G.src ((P i).edge k)) := by
      change positiveRiver_splitPlace attach side _ true _ = _
      rw [hEd ((P i).edge k) (hPe i ⟨k,rfl⟩)]
      exact h₁
    have hdst : H.dst (ed ((P i).edge k) (hPe i ⟨k,rfl⟩)) = f i (G.dst ((P i).edge k)) := by
      change positiveRiver_splitPlace attach side _ false _ = _
      rw [hEd ((P i).edge k) (hPe i ⟨k,rfl⟩)]
      exact h₂
    rw [hsrc,hdst]
    rcases (P i).incidence k with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨congrArg _ ha,congrArg _ hb⟩
    · exact Or.inr ⟨congrArg _ ha,congrArg _ hb⟩
  have hLiftOld {e : G.Edge} {u v : G.Vertex} (he : e ∈ U)
      (hi : G.Incident e u v) (hu : u ∉ V) (hv : v ∉ V) :
      H.Incident (ed e he) (old u) (old v) := by
    have h₁ : G.src e ∉ V := hi.elim (fun h => h.1.symm ▸ hu) (fun h => h.1.symm ▸ hv)
    have h₂ : G.dst e ∉ V := hi.elim (fun h => h.2.symm ▸ hv) (fun h => h.2.symm ▸ hu)
    have hsrc : H.src (ed e he) = old (G.src e) := by
      change positiveRiver_splitPlace attach side _ true _ = _
      rw [hEd e he]
      exact hOld _ true h₁
    have hdst : H.dst (ed e he) = old (G.dst e) := by
      change positiveRiver_splitPlace attach side _ false _ = _
      rw [hEd e he]
      exact hOld _ false h₂
    unfold FiniteMultigraph.Incident
    rw [hsrc,hdst]
    rcases hi with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨congrArg _ ha,congrArg _ hb⟩
    · exact Or.inr ⟨congrArg _ ha,congrArg _ hb⟩
  have old_inj : Function.Injective old := fun _ _ h => Fin.ext (congrArg (fun v : H.Vertex => v.val) h)
  let P' (i) : GraphPath H := ⟨(P i).length,f i ∘ (P i).vertex,
    (fun k => ed ((P i).edge k) (hPe i ⟨k,rfl⟩)), (hfinj i).comp (P i).vertex_injective,hLiftP i⟩
  let C' (i) : GraphCycle H := ⟨(C i).length,(C i).length_ge_two,old ∘ (C i).vertex,
    (fun k => ed ((C i).edge k) (hCe i ⟨k,rfl⟩)), old_inj.comp (C i).vertex_injective,
    (by
      intro j k h
      have h₁ := congrArg (positiveRiver_strictEdgeEquiv E) h
      rw [hEd ((C i).edge j) (hCe i ⟨j,rfl⟩),hEd ((C i).edge k) (hCe i ⟨k,rfl⟩)] at h₁
      exact (C i).edge_injective (congrArg Subtype.val h₁)),
    (fun k => hLiftOld (hCe i ⟨k,rfl⟩) ((C i).incidence k)
      (fun h => Set.disjoint_left.mp (hCv i) ⟨k,rfl⟩ h)
      (fun h => Set.disjoint_left.mp (hCv i) ⟨_,rfl⟩ h))⟩
  let Q' (i) : GraphPath H := ⟨(Q i).length,old ∘ (Q i).vertex,
    (fun k => ed ((Q i).edge k) (hQe i ⟨k,rfl⟩)),old_inj.comp (Q i).vertex_injective,
    (fun k => hLiftOld (hQe i ⟨k,rfl⟩) ((Q i).incidence k)
      (fun h => Set.disjoint_left.mp (hQv i) ⟨k.castSucc,rfl⟩ h)
      (fun h => Set.disjoint_left.mp (hQv i) ⟨k.succ,rfl⟩ h))⟩
  refine ⟨⟨E,hE,attach,side,hRoot,P',C',Q',?_,(fun _ => rfl),?_,?_,?_,?_,?_,hRootV,hIso⟩,fun _ => rfl⟩
  · intro i
    change f i (P i).start = fresh i
    simp [f]
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨k,rfl⟩ ⟨l,he⟩
    change f j ((P j).vertex l) = f i ((P i).vertex k) at he
    by_cases hk : (P i).vertex k = (P i).start <;>
      by_cases hl : (P j).vertex l = (P j).start
    · have hEq : fresh j = fresh i := by simpa [f,hk,hl] using he
      have hi := congrArg Fin.val hEq
      change G.vertexCount + j.val = G.vertexCount + i.val at hi
      exact hij (Fin.ext (by omega))
    · exact hnold _ _ (by simpa [f,hk,hl] using he)
    · exact hnold _ _ (by simpa [f,hk,hl] using he.symm)
    · have hEq : old ((P j).vertex l) = old ((P i).vertex k) := by simpa [f,hk,hl] using he
      exact Set.disjoint_left.mp (hPd i j hij) ⟨⟨k,rfl⟩,hk⟩ ⟨l,old_inj hEq⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨k,rfl⟩ ⟨l,h⟩
    exact Set.disjoint_left.mp (hCd i j hij) ⟨k,rfl⟩ ⟨l,old_inj h⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨k,rfl⟩ ⟨l,h⟩
    exact Set.disjoint_left.mp (hQd i j hij) ⟨k,rfl⟩ ⟨l,old_inj h⟩
  · intro i j
    obtain ⟨x,⟨k,hk⟩,⟨l,hl⟩⟩ := hPC i j
    have hno : x ≠ (P i).start := fun hh =>
      Set.disjoint_left.mp (hCv j) ⟨l,hl⟩ (hh.symm ▸ hRootV i)
    exact ⟨old x,⟨k,by change f i ((P i).vertex k) = _; rw [hk]; simp [f,hno]⟩,
      ⟨l,congrArg old hl⟩⟩
  · intro i j
    obtain ⟨x,⟨k,hk⟩,⟨l,hl⟩⟩ := hQC i j
    exact ⟨old x,⟨k,congrArg old hk⟩,⟨l,congrArg old hl⟩⟩


theorem positiveRiver_build_split_carriers {G : FiniteMultigraph} {r m s : ℕ}
    (P : Fin r → GraphPath G) (C : Fin m → GraphCycle G) (Q : Fin s → GraphPath G)
    (V : Set G.Vertex)
    (hPos : ∀ i, 0 < (P i).length)
    (hPv : ∀ i, (P i).vertexSet ∩ V = {(P i).start})
    (hPd : ∀ i j, i ≠ j → Disjoint ((P i).vertexSet \ {(P i).start}) (P j).vertexSet)
    (hCv : ∀ i, Disjoint (C i).vertexSet V)
    (hQv : ∀ i, Disjoint (Q i).vertexSet V)
    (hCd : ∀ i j, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet)
    (hQd : ∀ i j, i ≠ j → Disjoint (Q i).vertexSet (Q j).vertexSet)
    (hPC : ∀ i j, ((P i).vertexSet ∩ (C j).vertexSet).Nonempty)
    (hQC : ∀ i j, ((Q i).vertexSet ∩ (C j).vertexSet).Nonempty) :
    Nonempty (PositiveRiverSplitCarriers P C Q V) := by
  obtain ⟨F,-⟩ := positiveRiver_build_split_carriers_first P C Q V hPos hPv hPd hCv hQv hCd hQd hPC hQC
  exact ⟨F⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_build_split_carriers

namespace Q23.Repair

/-- The first edge is unchanged by any nonempty first-contact prefix. -/
theorem positiveRiver_firstEdge_of_prefix {G : FiniteMultigraph}
    {P P' : GraphPath G} {j : Fin (P.length+1)}
    (he : P' = positiveRiver_prefix P j) (hp : 0 < P'.length)
    (hr : 0 < P.length) : P'.edge ⟨0,hp⟩ = P.edge ⟨0,hr⟩ := by
  subst P'
  rfl

/-- Exact first-end routing theorem in the real graph. Geometry gives
the original pieces, concrete splitting gives disjoint linkage through
Menger, projection restores the original vertices and edge identities.
The output covers the whole drawn paths, not just their edge endpoints. -/
theorem positiveRiver_outer_routing_first {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (m : ℕ) (hb : 1 < b) (hm : 2 ≤ m)
    (hroom : b+m ≤ a) (hdeep : b+m-1 < a-1-b)
    (hrm : cut.count ≤ m) (hrs : cut.count ≤ s) :
    ∃ (strip : PositiveRiverOuterStrip cut m hroom (by omega))
      (out : Fin cut.count ↪ Fin s) (L : Fin cut.count → GraphPath G),
      (∀ i, (L i).start = (cut.river i).start ∧ (L i).finish = (strip.Q (out i)).finish ∧
        (L i).edgeSet ⊆ positiveRiver_routeEdges strip.P
          (fun j : Fin m => (R.circle ⟨b+j.val,by have := j.isLt; omega⟩).cycle) strip.Q ∧
        Disjoint ((L i).vertexSet \ {(L i).start}) (riverRetainedVertices S cut.river) ∧
        A.drawing.pathImage (L i) ⊆ (R.circle ⟨b+m-1,by omega⟩).disk.openDiskᶜ) ∧
      (∀ i j, i ≠ j → Disjoint ((L i).vertexSet \ {(L i).start}) (L j).vertexSet) ∧
      (∀ i, ∃ (h : 0 < (L i).length) (hr : 0 < (cut.river i).length),
        (L i).edge ⟨0,h⟩ = (cut.river i).edge ⟨0,hr⟩) := by
  obtain ⟨strip⟩ := positiveRiver_outer_strip cut m hb hm hroom hdeep
  let D (j : Fin m) : Fin a := ⟨b+j.val,by have := j.isLt; omega⟩
  let C (j : Fin m) := (R.circle (D j)).cycle
  let V := riverRetainedVertices S cut.river
  have hCd (i j : Fin m) (hne : i ≠ j) : Disjoint (C i).vertexSet (C j).vertexSet :=
    R.circle_vertices_disjoint _ _ (fun h => by
      apply hne
      have he := congrArg Fin.val h
      change b+i.val = b+j.val at he
      exact Fin.ext (by omega))
  have hQd (i j : Fin s) (hne : i ≠ j) :
      Disjoint (strip.Q i).vertexSet (strip.Q j).vertexSet :=
    Disjoint.mono (strip.rail_vertices i) (strip.rail_vertices j) (R.rails_disjoint _ _ hne)
  obtain ⟨F,hAttach⟩ := positiveRiver_build_split_carriers_first strip.P C strip.Q V strip.prefix_positive
    strip.prefix_retained strip.prefixes_meet_only_at_roots strip.circle_retained strip.rail_retained
    hCd hQd strip.prefix_hits strip.rail_hits
  obtain ⟨out,L,hL,hLd,hFirst⟩ := positiveRiver_consume_split_carriers_first F strip.prefix_positive hAttach hrm hrs
  refine ⟨strip,out,L,?_,hLd,?_⟩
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
    refine ⟨h,hr,he.trans ?_⟩
    exact positiveRiver_firstEdge_of_prefix (strip.prefix_support i) hp hr


theorem positiveRiver_outer_routing {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {hfit : 2*b+2 ≤ a} {R : RailedAnnulus A a s} {S : GraphCycle G}
    (cut : AnnularRiverCut R S b hfit) (m : ℕ) (hb : 1 < b) (hm : 2 ≤ m)
    (hroom : b+m ≤ a) (hdeep : b+m-1 < a-1-b)
    (hrm : cut.count ≤ m) (hrs : cut.count ≤ s) :
    ∃ (strip : PositiveRiverOuterStrip cut m hroom (by omega))
      (out : Fin cut.count ↪ Fin s) (L : Fin cut.count → GraphPath G),
      (∀ i, (L i).start = (cut.river i).start ∧ (L i).finish = (strip.Q (out i)).finish ∧
        (L i).edgeSet ⊆ positiveRiver_routeEdges strip.P
          (fun j : Fin m => (R.circle ⟨b+j.val,by have := j.isLt; omega⟩).cycle) strip.Q ∧
        Disjoint ((L i).vertexSet \ {(L i).start}) (riverRetainedVertices S cut.river) ∧
        A.drawing.pathImage (L i) ⊆ (R.circle ⟨b+m-1,by omega⟩).disk.openDiskᶜ) ∧
      (∀ i j, i ≠ j → Disjoint ((L i).vertexSet \ {(L i).start}) (L j).vertexSet) := by
  obtain ⟨strip,out,L,hL,hLd,-⟩ := positiveRiver_outer_routing_first cut m hb hm hroom hdeep hrm hrs
  exact ⟨strip,out,L,hL,hLd⟩

end Q23.Repair

#print axioms Q23.Repair.positiveRiver_outer_routing

#print axioms Q23.Repair.positiveRiver_build_split_carriers_first
#print axioms Q23.Repair.positiveRiver_outer_routing_first

#print axioms Q23.Repair.positiveRiver_firstEdge_of_prefix
