import RepairPositiveRiverAssembly
import RepairCombingCutDecomposition
import RepairGridCutSubcycle
import RepairDrawnCycleJordan

open Set
namespace Q23.Repair

private theorem path_edge_ends {G : FiniteMultigraph} (P : GraphPath G) {e : G.Edge}
    (he : e ∈ P.edgeSet) : G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact ⟨⟨_,hs.symm⟩,⟨_,ht.symm⟩⟩
  · exact ⟨⟨_,hs.symm⟩,⟨_,ht.symm⟩⟩

private theorem pathEdge_touches_strict_vertex {G : FiniteMultigraph} (P : GraphPath G)
    (hP : 2 ≤ P.length) {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet \ {P.start,P.finish} ∨ G.dst e ∈ P.vertexSet \ {P.start,P.finish} := by
  obtain ⟨i,rfl⟩ := he
  have mid (j : Fin (P.length+1)) (h₀ : 0 < j.val) (h₁ : j.val < P.length) :
      P.vertex j ∈ P.vertexSet \ {P.start,P.finish} := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro (hs|hf)
    · have h := congrArg Fin.val (P.vertex_injective (show P.vertex j = P.vertex 0 from hs))
      change j.val = 0 at h
      omega
    · have h := congrArg Fin.val (P.vertex_injective
        (show P.vertex j = P.vertex (Fin.last P.length) from hf))
      simp at h
      omega
  have hMid : P.vertex i.castSucc ∈ P.vertexSet \ {P.start,P.finish} ∨
      P.vertex i.succ ∈ P.vertexSet \ {P.start,P.finish} := by
    by_cases h : i.val = 0
    · right
      apply mid <;> simp [h] <;> omega
    · left
      apply mid
      · simp
        omega
      · exact i.isLt
  rcases P.incidence i with ⟨hs,hf⟩|⟨hs,hf⟩ <;> rcases hMid with h|h
  · exact Or.inl (hs.symm ▸ h)
  · exact Or.inr (hf.symm ▸ h)
  · exact Or.inr (hf.symm ▸ h)
  · exact Or.inl (hs.symm ▸ h)

/-- Crossing two distinct work boundaries with another real cycle in
between takes at least two old graph edges. In particular no one-edge
river can occur twice as a supposed parallel replacement interval. -/
theorem AnnularRiverCut.river_length_ge_two {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {R : RailedAnnulus A a s} {S : GraphCycle G} {hfit : 2*b+2 ≤ a}
    (cut : AnnularRiverCut R S b hfit) (ha : 5 ≤ a) (i : Fin cut.count) :
    2 ≤ (cut.river i).length := by
  let p := cut.river i
  have pos : 0 < p.length := cut.river_nontrivial i
  by_contra! hn
  change p.length < 2 at hn
  have hLen : p.length = 1 := by omega
  let o := R.toWeakRailedAnnulus.trimOuterIndex 1 cut.work_fit
  let k : Fin a := ⟨2,by omega⟩
  let t := R.toWeakRailedAnnulus.trimInnerIndex 1 cut.work_fit
  let J := R.circle k
  have hok : o.val < k.val := by dsimp [o,k,WeakRailedAnnulus.trimOuterIndex]; omega
  have hkt : k.val < t.val := by dsimp [t,k,WeakRailedAnnulus.trimInnerIndex]; omega
  have h₁ := ((R.circle o).mem_boundary_iff_vertex p.start).mpr (cut.river_start_on_outer i)
  have h₂ := ((R.circle t).mem_boundary_iff_vertex p.finish).mpr (cut.river_finish_on_inner i)
  rw [(R.circle o).disk.boundary_eq_closed_sdiff_open] at h₁
  rw [(R.circle t).disk.boundary_eq_closed_sdiff_open] at h₂
  have hout : A.drawing.vertexPoint p.start ∉ J.disk.closedDisk := fun h => h₁.2 (R.nested o k hok h)
  have hin : A.drawing.vertexPoint p.finish ∈ J.disk.openDisk := R.nested k t hkt h₂.1
  let z : Fin p.length := ⟨0,by omega⟩
  let e := p.edge z
  have hLocal : e ∈ A.drawing.localEdges := cut.river_edges_local i ⟨z,rfl⟩
  have heS : z.castSucc = 0 := Fin.ext rfl
  have heF : z.succ = Fin.last p.length := Fin.ext hLen.symm
  have hinc : G.Incident e p.start p.finish := by
    simpa only [heS,heF,GraphPath.start,GraphPath.finish,e] using p.incidence z
  have hFin : G.IncidentAt e p.finish := hinc.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  have hSub := J.edgeImage_subset_closed_of_incident_inside e hLocal hFin hin
  apply hout
  apply hSub
  rcases hinc with h | h
  · exact mem_iUnion.mpr ⟨hLocal,intervalZero,(A.drawing.arc_start e hLocal).trans
      (congrArg A.drawing.vertexPoint h.1)⟩
  · exact mem_iUnion.mpr ⟨hLocal,intervalOne,(A.drawing.arc_end e hLocal).trans
      (congrArg A.drawing.vertexPoint h.2)⟩

theorem AnnularRiverCut.rivers_edge_disjoint {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s b : ℕ} {R : RailedAnnulus A a s} {S : GraphCycle G} {hfit : 2*b+2 ≤ a}
    (cut : AnnularRiverCut R S b hfit) (ha : 5 ≤ a) (i j : Fin cut.count) (hij : i ≠ j) :
    Disjoint (cut.river i).edgeSet (cut.river j).edgeSet := by
  refine disjoint_left.mpr fun e hi hj => ?_
  have hj' := path_edge_ends (cut.river j) hj
  rcases pathEdge_touches_strict_vertex _ (cut.river_length_ge_two ha i) hi with h|h
  · exact disjoint_left.mp (cut.rivers_meet_only_at_ends i j hij) h hj'.1
  · exact disjoint_left.mp (cut.rivers_meet_only_at_ends i j hij) h hj'.2

private theorem cycleDistance_order (n : ℕ) (a b : Fin n) :
    cycleForwardDistance n a b =
      if a.val ≤ b.val then b.val-a.val else b.val+n-a.val := by
  unfold cycleForwardDistance
  split_ifs with h
  · have heq : b.val+n-a.val = n+(b.val-a.val) := by omega
    rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  · rw [Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)]

private theorem cycleDistance_edge_partition (n : ℕ) (a b t : Fin n) (hne : a ≠ b) :
    (cycleForwardDistance n a t < cycleForwardDistance n a b ∨
      cycleForwardDistance n b t < cycleForwardDistance n b a) ∧
      ¬ (cycleForwardDistance n a t < cycleForwardDistance n a b ∧
        cycleForwardDistance n b t < cycleForwardDistance n b a) := by
  have ha := a.isLt
  have hb := b.isLt
  have ht := t.isLt
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  simp only [cycleDistance_order]
  split_ifs <;> omega

private theorem cycleDistance_vertex_partition (n : ℕ) (a b t : Fin n) (hne : a ≠ b) :
    (cycleForwardDistance n a t ≤ cycleForwardDistance n a b ∨
      cycleForwardDistance n b t ≤ cycleForwardDistance n b a) ∧
      ((cycleForwardDistance n a t ≤ cycleForwardDistance n a b ∧
        cycleForwardDistance n b t ≤ cycleForwardDistance n b a) → t = a ∨ t = b) := by
  have ha := a.isLt
  have hb := b.isLt
  have ht := t.isLt
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  suffices (cycleForwardDistance n a t ≤ cycleForwardDistance n a b ∨
      cycleForwardDistance n b t ≤ cycleForwardDistance n b a) ∧
      ((cycleForwardDistance n a t ≤ cycleForwardDistance n a b ∧
        cycleForwardDistance n b t ≤ cycleForwardDistance n b a) →
          t.val = a.val ∨ t.val = b.val) from ⟨this.1,fun h => (this.2 h).imp Fin.ext Fin.ext⟩
  simp only [cycleDistance_order]
  split_ifs <;> omega

/-- Remove exactly one positive physical subpath from its containing cycle,
leaving the complementary positive endpoint arc, in the opposite orientation. -/
theorem graphPath_exists_exact_cycle_complement {G : FiniteMultigraph}
    (S : GraphCycle G) (P : GraphPath G)
    (hpos : 0 < P.length) (hV : P.vertexSet ⊆ S.vertexSet) (hE : P.edgeSet ⊆ S.edgeSet) :
    ∃ Q : GraphPath G, 0 < Q.length ∧ Q.start = P.finish ∧ Q.finish = P.start ∧
      Q.edgeSet = S.edgeSet \ P.edgeSet ∧
      Q.vertexSet = S.vertexSet \ (P.vertexSet \ {P.start,P.finish}) := by
  obtain ⟨a,ha⟩ := hV (show P.start ∈ P.vertexSet from ⟨0,rfl⟩)
  obtain ⟨b,hb⟩ := hV (show P.finish ∈ P.vertexSet from ⟨Fin.last _,rfl⟩)
  have hne : P.start ≠ P.finish := by
    intro h
    have he := congrArg Fin.val (P.vertex_injective h)
    change 0 = P.length at he
    omega
  have hab : a ≠ b := fun h => hne (ha.symm.trans ((congrArg S.vertex h).trans hb))
  have parts (u v : Fin S.length) (huv : u ≠ v)
      (hPV : P.vertexSet = cycleForwardVertices S u v)
      (hPE : P.edgeSet = cycleForwardEdges S u v) :
      ∃ Q : GraphPath G, 0 < Q.length ∧ Q.start = S.vertex v ∧ Q.finish = S.vertex u ∧
        Q.edgeSet = S.edgeSet \ P.edgeSet ∧
        Q.vertexSet = S.vertexSet \ (P.vertexSet \ {S.vertex u,S.vertex v}) := by
    obtain ⟨Q,_,hp,hs,hf,hv,he⟩ := graphCycle_forward_arc S v u huv.symm
    refine ⟨Q,hp,hs,hf,?_,?_⟩
    · rw [he,hPE]
      ext e
      constructor
      · rintro ⟨j,rfl,hj⟩
        refine ⟨⟨j,rfl⟩,?_⟩
        rintro ⟨k,hk,hk'⟩
        obtain rfl := S.edge_injective hk
        exact (cycleDistance_edge_partition _ u v j huv).2 ⟨hk',hj⟩
      · rintro ⟨⟨j,rfl⟩,hn⟩
        refine ⟨j,rfl,?_⟩
        exact (cycleDistance_edge_partition _ u v j huv).1.resolve_left (fun h => hn ⟨j,rfl,h⟩)
    · rw [hv,hPV]
      ext x
      constructor
      · rintro ⟨j,rfl,hj⟩
        refine ⟨⟨j,rfl⟩,?_⟩
        rintro ⟨⟨k,hk,hk'⟩,hn⟩
        obtain rfl := S.vertex_injective hk
        rcases (cycleDistance_vertex_partition _ u v j huv).2 ⟨hk',hj⟩ with rfl|rfl
        · exact hn (Or.inl rfl)
        · exact hn (Or.inr rfl)
      · rintro ⟨⟨j,rfl⟩,hn⟩
        refine ⟨j,rfl,?_⟩
        rcases (cycleDistance_vertex_partition _ u v j huv).1 with h|h
        · skip
          -- A retained vertex lying in the deleted forward interval is one of its endpoints.
          have hEnd : S.vertex j ∈ ({S.vertex u,S.vertex v} : Set G.Vertex) := by
            by_contra hEnd
            exact hn ⟨⟨j,rfl,h⟩,hEnd⟩
          rcases hEnd with h'|h'
          · obtain rfl := S.vertex_injective h'
            exact le_rfl
          · obtain rfl := S.vertex_injective h'
            rw [cycleDistance_order]
            simp
        · exact h
  rcases graphPath_subcycle_is_forward_or_reverse_arc S P a b hab hpos hE ha.symm hb.symm with h|h
  · obtain ⟨Q,hq,hs,hf,he,hv⟩ := parts a b hab h.1 h.2
    exact ⟨Q,hq,hs.trans hb,hf.trans ha,he,by simpa only [ha,hb] using hv⟩
  · obtain ⟨Q,hq,hs,hf,he,hv⟩ := parts b a hab.symm h.1 h.2
    obtain ⟨B,hL,hS,hF,hV,hE⟩ := graphPath_reverse_exists Q
    exact ⟨B,hL.symm ▸ hq,hS.trans (hf.trans hb),hF.trans (hs.trans ha),hE.trans he,
      hV.trans (by simpa only [ha,hb,Set.pair_comm] using hv)⟩

#print axioms AnnularRiverCut.river_length_ge_two
#print axioms AnnularRiverCut.rivers_edge_disjoint
#print axioms graphPath_exists_exact_cycle_complement
end Q23.Repair
