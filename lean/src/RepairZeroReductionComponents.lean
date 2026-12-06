import RepairZeroReductionContacts
import RepairNormalizationData

open Set
namespace Q23.Repair

private theorem distance_value (n : ℕ) (a b : Fin n) :
    cycleForwardDistance n a b =
      if a.val ≤ b.val then b.val-a.val else b.val+n-a.val := by
  unfold cycleForwardDistance
  split_ifs with h
  · have heq : b.val+n-a.val = n+(b.val-a.val) := by omega
    rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  · rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]

private theorem edge_cyclic_partition (n : ℕ) (a b j : Fin n) (hab : a ≠ b) :
    cycleForwardDistance n a j < cycleForwardDistance n a b ∨
    cycleForwardDistance n b j < cycleForwardDistance n b a := by
  have ha := a.isLt
  have hb := b.isLt
  have hj := j.isLt
  have hnab : a.val ≠ b.val := fun h => hab (Fin.ext h)
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  by_cases hab : a.val ≤ b.val <;> by_cases hba : b.val ≤ a.val <;>
    by_cases haj : a.val ≤ j.val <;> by_cases hbj : b.val ≤ j.val <;>
    simp only [distance_value,hab,hba,haj,hbj,if_true,if_false] at h₁ h₂ <;> omega

private theorem vertex_cyclic_overlap (n : ℕ) (a b j : Fin n)
    (hab : a ≠ b)
    (ha : cycleForwardDistance n a j ≤ cycleForwardDistance n a b)
    (hb : cycleForwardDistance n b j ≤ cycleForwardDistance n b a) : j = a ∨ j = b := by
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  suffices j.val = a.val ∨ j.val = b.val from this.imp Fin.ext Fin.ext
  simp only [distance_value] at ha hb
  split_ifs at ha hb <;> omega

private theorem edge_mem_path_endpoints {G : FiniteMultigraph} (P : GraphPath G)
    (e : G.Edge) (he : e ∈ P.edgeSet) (u v : G.Vertex) (huv : G.Incident e u v) :
    u ∈ P.vertexSet ∧ v ∈ P.vertexSet := by
  obtain ⟨k,rfl⟩ := he
  rcases P.incidence k with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rcases huv with ⟨c,d⟩ | ⟨c,d⟩
  · exact ⟨⟨k.castSucc,a.symm.trans c⟩,⟨k.succ,b.symm.trans d⟩⟩
  · exact ⟨⟨k.succ,b.symm.trans d⟩,⟨k.castSucc,a.symm.trans c⟩⟩
  · exact ⟨⟨k.succ,a.symm.trans c⟩,⟨k.castSucc,b.symm.trans d⟩⟩
  · exact ⟨⟨k.castSucc,b.symm.trans d⟩,⟨k.succ,a.symm.trans c⟩⟩

private theorem no_contact_path_between_arcs {G : FiniteMultigraph}
    (P Q L : GraphPath G) (J : GraphCycle G) (x y : G.Vertex)
    (hx : x ∈ P.vertexSet) (hy : y ∈ Q.vertexSet)
    (hstart : L.start = x) (hfinish : L.finish = y)
    (hv : L.vertexSet ⊆ J.vertexSet)
    (he : L.edgeSet ⊆ P.edgeSet ∪ Q.edgeSet)
    (hd : Disjoint (P.vertexSet ∩ J.vertexSet) (Q.vertexSet ∩ J.vertexSet)) : False := by
  have hstay (k : Fin (L.length+1)) : L.vertex k ∈ P.vertexSet := by
    induction k using Fin.induction with
    | zero =>
      change L.start ∈ P.vertexSet
      rwa [hstart]
    | succ k ih =>
      rcases he ⟨k,rfl⟩ with hp | hq
      · exact (edge_mem_path_endpoints P (L.edge k) hp _ _ (L.incidence k)).2
      · have hq' := (edge_mem_path_endpoints Q (L.edge k) hq _ _ (L.incidence k)).1
        have hj := hv ⟨k.castSucc,rfl⟩
        exact (Set.disjoint_left.mp hd ⟨ih,hj⟩ ⟨hq',hj⟩).elim
  have hyP := hstay (Fin.last L.length)
  change L.finish ∈ P.vertexSet at hyP
  have hyJ : y ∈ J.vertexSet := hv ⟨Fin.last L.length,hfinish⟩
  rw [hfinish] at hyP
  exact Set.disjoint_left.mp hd ⟨hyP,hyJ⟩ ⟨hy,hyJ⟩

/-- Every Jordan circle with inside and outside witnesses on S meets two
different components of the contact subgraph. Here separation is stated as
the impossibility of an actual simple path in the common subgraph. -/
theorem circle_contact_components_separated {G : FiniteMultigraph}
    (D : LocalDiskEmbedding G) (J : EmbeddedJordanCycle D.drawing)
    (hsub : J.disk.closedDisk ⊆ D.disk.closedDisk) (S : GraphCycle G)
    (v t : G.Vertex) (hv : v ∈ S.vertexSet) (ht : t ∈ S.vertexSet)
    (hin : D.drawing.vertexPoint v ∈ J.disk.openDisk)
    (hout : D.drawing.vertexPoint t ∉ J.disk.closedDisk) :
    ∃ x ∈ S.vertexSet ∩ J.cycle.vertexSet, ∃ y ∈ S.vertexSet ∩ J.cycle.vertexSet,
      x ≠ y ∧ ∀ L : GraphPath G, L.start = x → L.finish = y →
        L.vertexSet ⊆ J.cycle.vertexSet → L.edgeSet ⊆ S.edgeSet → False := by
  have htno : D.drawing.vertexPoint t ∉ J.disk.openDisk := by
    rintro ⟨w,_,hw⟩
    exact hout ⟨w,hw⟩
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := ht
  have hab : a ≠ b := by
    intro h
    subst b
    exact htno (ha.symm.trans hb ▸ hin)
  obtain ⟨P,_,_,hpv,hpt,hPv,hPe⟩ := graphCycle_forward_arc S a b hab
  obtain ⟨Q,_,_,hqt,hqv,hQv,hQe⟩ := graphCycle_forward_arc S b a hab.symm
  have hP := D.path_meets_circle_of_opposite_sides J hsub P (by
    rw [hpv,hpt,ha,hb]
    intro h
    exact htno (h ▸ hin))
  have hQ := D.path_meets_circle_of_opposite_sides J hsub Q (by
    rw [hqt,hqv,ha,hb]
    intro h
    exact htno (h.symm ▸ hin))
  have hd : Disjoint (P.vertexSet ∩ J.cycle.vertexSet) (Q.vertexSet ∩ J.cycle.vertexSet) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hpx := hx.1
    have hqx := hy.1
    rw [hPv] at hpx
    rw [hQv] at hqx
    obtain ⟨j,rfl,hj⟩ := hpx
    obtain ⟨k,hjk,hk⟩ := hqx
    have heq := S.vertex_injective hjk
    subst k
    have hbdy := (J.mem_boundary_iff_vertex (S.vertex j)).mpr hx.2
    rw [J.disk.boundary_eq_closed_sdiff_open] at hbdy
    rcases vertex_cyclic_overlap S.length a b j hab hj hk with rfl | rfl
    · rw [ha] at hbdy
      exact hbdy.2 hin
    · rw [hb] at hbdy
      exact hout hbdy.1
  obtain ⟨x,hxP,hxJ⟩ := hP
  obtain ⟨y,hyQ,hyJ⟩ := hQ
  refine ⟨x,⟨?_,hxJ⟩,y,⟨?_,hyJ⟩,?_,?_⟩
  · rw [hPv] at hxP
    obtain ⟨i,rfl,_⟩ := hxP
    exact ⟨i,rfl⟩
  · rw [hQv] at hyQ
    obtain ⟨i,rfl,_⟩ := hyQ
    exact ⟨i,rfl⟩
  · intro h
    subst y
    exact Set.disjoint_left.mp hd ⟨hxP,hxJ⟩ ⟨hyQ,hyJ⟩
  · intro L hs hf hLJ hLS
    refine no_contact_path_between_arcs P Q L J.cycle x y hxP hyQ hs hf hLJ ?_ hd
    intro e he
    obtain ⟨j,rfl⟩ := hLS he
    rw [Set.mem_union,hPe,hQe]
    exact (edge_cyclic_partition S.length a b j hab).imp
      (fun h => ⟨j,rfl,h⟩) (fun h => ⟨j,rfl,h⟩)

#print axioms circle_contact_components_separated
/-- The contact lower bound in the original zero-cost reduction assumptions.
A terminal on S supplies a single exterior witness for all nested circles. -/
theorem local_zero_reduction_two_contacts {G : FiniteMultigraph}
    (D : LocalDiskEmbedding G) (T : Set G.Vertex) (r : ℕ)
    (C : NestedJordanCycles D r) (S : GraphCycle G) (v : G.Vertex)
    (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet) :
    ∀ i, ∃ x ∈ S.vertexSet ∩ (C.circle i).cycle.vertexSet,
      ∃ y ∈ S.vertexSet ∩ (C.circle i).cycle.vertexSet,
        x ≠ y ∧ ∀ L : GraphPath G, L.start = x → L.finish = y →
          L.vertexSet ⊆ (C.circle i).cycle.vertexSet → L.edgeSet ⊆ S.edgeSet → False := by
  obtain ⟨t,ht⟩ := hT
  intro i
  apply circle_contact_components_separated D (C.circle i) (C.disks_in_disk i) S
    v t hvS (hS.1 ht) ?_ (fun h => hTout t ht (C.disks_in_disk i h))
  by_cases hi : i.val = 0
  · exact hvinside i hi
  · let z : Fin r := ⟨0,hr⟩
    apply C.nesting z i (by change 0 < i.val; omega)
    obtain ⟨w,_,hw⟩ := hvinside z rfl
    exact ⟨w,hw⟩

#print axioms local_zero_reduction_two_contacts

end Q23.Repair
