import RepairCombingFrameContractSpec

open Set
namespace Q23.Repair.CombingSwitch

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}

theorem path_edge_ends (p : GraphPath G) {e : G.Edge} (he : e ∈ p.edgeSet) :
    G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
  obtain ⟨i, rfl⟩ := he
  rcases p.incidence i with h | h
  · exact ⟨⟨i.castSucc, h.1.symm⟩, ⟨i.succ, h.2.symm⟩⟩
  · exact ⟨⟨i.succ, h.1.symm⟩, ⟨i.castSucc, h.2.symm⟩⟩

private theorem same_owner {ι : Type*} {C : ι → GraphPath G}
    (hd : ∀ i j, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet)
    {i j : ι} {v : G.Vertex} (hi : v ∈ (C i).vertexSet) (hj : v ∈ (C j).vertexSet) :
    i = j := by
  by_contra h
  exact Set.disjoint_left.mp (hd i j h) hi hj

/-- Following edges through vertex-disjoint supports cannot change owners. -/
private theorem path_owner {ι : Type*} {C : ι → GraphPath G}
    (hd : ∀ i j, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet)
    (p : GraphPath G) {i : ι} (hi : p.start ∈ (C i).vertexSet)
    (hc : ∀ e ∈ p.edgeSet, ∃ j, e ∈ (C j).edgeSet) :
    p.vertexSet ⊆ (C i).vertexSet ∧ p.edgeSet ⊆ (C i).edgeSet := by
  have hv (k : Fin (p.length + 1)) : p.vertex k ∈ (C i).vertexSet := by
    induction k using Fin.induction with
    | zero => exact hi
    | succ k ih =>
      obtain ⟨j, hj⟩ := hc (p.edge k) ⟨k, rfl⟩
      obtain ⟨hs, ht⟩ := path_edge_ends (C j) hj
      have hends : p.vertex k.castSucc ∈ (C j).vertexSet ∧
          p.vertex k.succ ∈ (C j).vertexSet := by
        rcases p.incidence k with h | h
        · exact ⟨h.1 ▸ hs, h.2 ▸ ht⟩
        · exact ⟨h.2 ▸ ht, h.1 ▸ hs⟩
      obtain rfl := same_owner hd ih hends.1
      exact hends.2
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hv k
  · intro e he
    obtain ⟨j, hj⟩ := hc e he
    obtain rfl := same_owner hd
      (show G.src e ∈ (C i).vertexSet from
        (show p.vertexSet ⊆ (C i).vertexSet from by rintro _ ⟨k, rfl⟩; exact hv k)
          (path_edge_ends p he).1) (path_edge_ends (C j) hj).1
    exact hj

theorem frame_segment_not_contact (F : Frame R b hroom S selected)
    (seg : Grid43Segment) {e : G.Edge} (he : e ∈ (F.segment seg).edgeSet) :
    e ∉ contactEdges F := by
  intro hp
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
  exact Set.disjoint_left.mp (F.contact_segment_edge_disjoint n seg) hn he

theorem frame_contact_runs (F : Frame R b hroom S selected) :
    Nonempty (FrameContactRuns F) := by
  classical
  let v₀ := Grid43Segment.vertical 0 0
  let v₁ := Grid43Segment.vertical 0 1
  let e₀ := (F.segment v₀).edge ⟨0, F.segment_positive v₀⟩
  let e₁ := (F.segment v₁).edge ⟨0, F.segment_positive v₁⟩
  have hm₀ : e₀ ∈ (F.segment v₀).edgeSet := ⟨_, rfl⟩
  have hm₁ : e₁ ∈ (F.segment v₁).edgeSet := ⟨_, rfl⟩
  have hs₀ : e₀ ∈ S.edgeSet := by
    have h := F.source_segment_edges v₀
    change S.edgeSet ∩ (F.segment v₀).edgeSet = (F.segment v₀).edgeSet at h
    exact (h.symm ▸ hm₀).1
  have hs₁ : e₁ ∈ S.edgeSet := by
    have h := F.source_segment_edges v₁
    change S.edgeSet ∩ (F.segment v₁).edgeSet = (F.segment v₁).edgeSet at h
    exact (h.symm ▸ hm₁).1
  have h₀ := frame_segment_not_contact F v₀ hm₀
  have h₁ := frame_segment_not_contact F v₁ hm₁
  have hne : e₀ ≠ e₁ := by
    intro h
    exact Set.disjoint_left.mp (F.segment_edge_disjoint v₀ v₁ (by decide)) hm₀ (h.symm ▸ hm₁)
  obtain ⟨k, hk⟩ := (show e₀ ∈ S.edgeSet from hs₀)
  obtain ⟨B⟩ := closedEdgeBranchPartition_of_omittedEdge (contactEdges F) S k (hk.symm ▸ h₀)
  obtain ⟨O⟩ := PendantGraphInput.exists_spliceOrder B ⟨e₀, ⟨hs₀, h₀⟩, e₁, ⟨hs₁, h₁⟩, hne⟩
  have into_branch (n : Grid43Node) : ∃ i,
      (F.contact n).vertexSet ⊆ (B.branch i).vertexSet ∧
      (F.contact n).edgeSet ⊆ (B.branch i).edgeSet := by
    obtain ⟨i, hi⟩ := B.cover_vertices _ (F.contact_source_vertices n ⟨0, rfl⟩)
    exact ⟨i, path_owner B.vertex_disjoint _ hi fun e he =>
      B.cover_edges e ⟨F.contact_source_edges n he, Set.mem_iUnion.mpr ⟨n, he⟩⟩⟩
  have into_contact (i : Fin B.count) (hi : 0 < (B.branch i).length) :
      ∃ n, (B.branch i).vertexSet ⊆ (F.contact n).vertexSet ∧
      (B.branch i).edgeSet ⊆ (F.contact n).edgeSet := by
    let k : Fin (B.branch i).length := ⟨0, hi⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (B.edges_on_cycle i ⟨k, rfl⟩).2
    obtain ⟨hs, ht⟩ := path_edge_ends (F.contact n) hn
    have hstart : (B.branch i).start ∈ (F.contact n).vertexSet := by
      change (B.branch i).vertex 0 ∈ (F.contact n).vertexSet
      have hz : k.castSucc = 0 := rfl
      rcases (B.branch i).incidence k with h | h
      · exact (h.1.trans (congrArg (B.branch i).vertex hz)) ▸ hs
      · exact (h.2.trans (congrArg (B.branch i).vertex hz)) ▸ ht
    exact ⟨n, path_owner F.contact_disjoint _ hstart fun e he =>
      Set.mem_iUnion.mp (B.edges_on_cycle i he).2⟩
  have hpos (i : Fin B.count) (hi : 0 < (B.branch i).length) :
      ∃ n, (B.branch i).vertexSet = (F.contact n).vertexSet ∧
        (B.branch i).edgeSet = (F.contact n).edgeSet := by
    obtain ⟨n, hv, he⟩ := into_contact i hi
    obtain ⟨j, hv', he'⟩ := into_branch n
    have hm : (B.branch i).start ∈ (B.branch i).vertexSet := ⟨0,rfl⟩
    obtain rfl := same_owner B.vertex_disjoint hm (hv' (hv hm))
    exact ⟨n, Subset.antisymm hv hv', Subset.antisymm he he'⟩
  refine ⟨⟨B, O, ?_, hpos⟩⟩
  intro n
  obtain ⟨i, hv, he⟩ := into_branch n
  refine ⟨i, ?_⟩
  by_cases hi : 0 < (B.branch i).length
  · obtain ⟨m, hmv, hme⟩ := hpos i hi
    have hn : (F.contact n).start ∈ (F.contact n).vertexSet := ⟨0,rfl⟩
    obtain rfl := same_owner F.contact_disjoint hn (hmv ▸ hv hn)
    exact ⟨hmv, hme⟩
  · obtain ⟨k,hk⟩ := hv (show (F.contact n).start ∈ (F.contact n).vertexSet from ⟨0,rfl⟩)
    constructor
    · refine Subset.antisymm ?_ hv
      rintro _ ⟨j,rfl⟩
      have hh : j = k := Fin.ext (by have := j.isLt; have := k.isLt; omega)
      rw [hh, hk]
      exact ⟨0,rfl⟩
    · refine Subset.antisymm ?_ he
      rintro _ ⟨j, rfl⟩
      exact (hi (Nat.zero_lt_of_lt j.isLt)).elim

end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.frame_contact_runs
