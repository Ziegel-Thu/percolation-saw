import RepairDrawnPathArc
import RepairDrawingIntersection
import RepairCycleCutArc
import Q23SchoenfliesDisk
import Schoenflies.Concatenate

open Set
namespace Q23.Repair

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

/-- Partition the exact physical edges of a cycle into two nontrivial paths.
No minimum length of three is assumed: for two parallel edges the two paths
are distinct single-edge paths. -/
theorem graphCycle_arc_partition {G : FiniteMultigraph} (c : GraphCycle G)
    (a b : Fin c.length) (hne : a ≠ b) :
    ∃ p q : GraphPath G, 0 < p.length ∧ 0 < q.length ∧
      p.start = c.vertex a ∧ p.finish = c.vertex b ∧
      q.start = c.vertex b ∧ q.finish = c.vertex a ∧
      p.edgeSet ∪ q.edgeSet = c.edgeSet ∧ Disjoint p.edgeSet q.edgeSet ∧
      p.vertexSet ∪ q.vertexSet = c.vertexSet ∧
      p.vertexSet ∩ q.vertexSet ⊆ {c.vertex a,c.vertex b} := by
  obtain ⟨p,_,hp,hsP,hfP,hvP,heP⟩ := graphCycle_forward_arc c a b hne
  obtain ⟨q,_,hq,hsQ,hfQ,hvQ,heQ⟩ := graphCycle_forward_arc c b a hne.symm
  refine ⟨p,q,hp,hq,hsP,hfP,hsQ,hfQ,?_,?_,?_,?_⟩
  · rw [heP,heQ]
    ext e
    constructor
    · rintro (⟨j,rfl,_⟩ | ⟨j,rfl,_⟩) <;> exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact (cycleDistance_edge_partition _ a b j hne).1.imp
        (fun h => ⟨j,rfl,h⟩) (fun h => ⟨j,rfl,h⟩)
  · rw [heP,heQ]
    apply Set.disjoint_left.mpr
    rintro e ⟨j,rfl,hj⟩ ⟨k,hjk,hk⟩
    have heq := c.edge_injective hjk
    subst k
    exact (cycleDistance_edge_partition _ a b j hne).2 ⟨hj,hk⟩
  · rw [hvP,hvQ]
    ext x
    constructor
    · rintro (⟨j,rfl,_⟩ | ⟨j,rfl,_⟩) <;> exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact (cycleDistance_vertex_partition _ a b j hne).1.imp
        (fun h => ⟨j,rfl,h⟩) (fun h => ⟨j,rfl,h⟩)
  · rw [hvP,hvQ]
    rintro x ⟨⟨j,rfl,hj⟩,⟨k,hjk,hk⟩⟩
    have heq := c.vertex_injective hjk
    subst k
    rcases (cycleDistance_vertex_partition _ a b j hne).2 ⟨hj,hk⟩ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem drawing_two_paths_inter {G : FiniteMultigraph} (d : LocalDrawing G)
    (p q : GraphPath G) (h : Disjoint p.edgeSet q.edgeSet) :
    d.pathImage p ∩ d.pathImage q = d.vertexPoint '' (p.vertexSet ∩ q.vertexSet) := by
  have ends (p : GraphPath G) (e : G.Edge) (he : e ∈ p.edgeSet) :
      G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
    obtain ⟨i,rfl⟩ := he
    rcases p.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨⟨i.castSucc,h1.symm⟩,⟨i.succ,h2.symm⟩⟩
    · exact ⟨⟨i.succ,h1.symm⟩,⟨i.castSucc,h2.symm⟩⟩
  exact drawing_graphImage_inter_of_edge_disjoint d _ _ _ _ h (ends p) (ends q)

private theorem drawing_two_paths_union {G : FiniteMultigraph} (d : LocalDrawing G)
    (p q : GraphPath G) (c : GraphCycle G)
    (hv : p.vertexSet ∪ q.vertexSet = c.vertexSet) (he : p.edgeSet ∪ q.edgeSet = c.edgeSet) :
    d.pathImage p ∪ d.pathImage q = d.cycleImage c := by
  ext z
  change (z ∈ d.graphImage p.vertexSet p.edgeSet ∨ z ∈ d.graphImage q.vertexSet q.edgeSet) ↔
    z ∈ d.graphImage c.vertexSet c.edgeSet
  rw [← hv,← he]
  simp only [LocalDrawing.graphImage,mem_union,mem_image,mem_iUnion]
  constructor
  · rintro ((⟨v,hv,rfl⟩ | ⟨e,he,hz⟩) | (⟨v,hv,rfl⟩ | ⟨e,he,hz⟩))
    · exact Or.inl ⟨v,Or.inl hv,rfl⟩
    · exact Or.inr ⟨e,⟨Or.inl he,hz⟩⟩
    · exact Or.inl ⟨v,Or.inr hv,rfl⟩
    · exact Or.inr ⟨e,⟨Or.inr he,hz⟩⟩
  · rintro (⟨v,hv | hv,hz⟩ | ⟨e,⟨he | he,hz⟩⟩)
    · exact Or.inl (Or.inl ⟨v,hv,hz⟩)
    · exact Or.inr (Or.inl ⟨v,hv,hz⟩)
    · exact Or.inl (Or.inr ⟨e,⟨he,hz⟩⟩)
    · exact Or.inr (Or.inr ⟨e,⟨he,hz⟩⟩)

theorem LocalDrawing.drawn_path_schoenflies_arc {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) (hp : 0 < p.length) (he : p.edgeSet ⊆ d.localEdges) :
    Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' d.pathImage p)
      (Q23.External.planeHomeomorph.symm (d.vertexPoint p.start))
      (Q23.External.planeHomeomorph.symm (d.vertexPoint p.finish)) := by
  obtain ⟨f,hf,hfr⟩ := d.drawn_path_arc p hp he
  let F := Q23.External.planeHomeomorph
  let proj := Set.projIcc (0 : ℝ) 1 (by norm_num)
  let g := F.symm ∘ f ∘ proj
  refine ⟨g,(F.symm.continuous.comp (f.continuous.comp continuous_projIcc)).continuousOn,
    ?_,?_,?_,?_⟩
  · intro x hx y hy h
    have hh := hf (F.symm.injective h)
    change proj x = proj y at hh
    exact congrArg Subtype.val ((Set.projIcc_of_mem _ hx).symm.trans
      (hh.trans (Set.projIcc_of_mem _ hy)))
  · rw [← hfr]
    ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      change F (F.symm (f (proj t))) ∈ range f
      rw [F.apply_symm_apply]
      exact ⟨proj t,rfl⟩
    · intro hw
      obtain ⟨t,ht⟩ : F w ∈ range f := hw
      refine ⟨t.val,t.property,?_⟩
      change F.symm (f (Set.projIcc _ _ _ t.val)) = w
      rw [Set.projIcc_of_mem _ t.property,ht,F.symm_apply_apply]
  · change F.symm (f (proj 0)) = _
    rw [show proj 0 = 0 from Subtype.ext (by simp [proj]),f.source]
  · change F.symm (f (proj 1)) = _
    rw [show proj 1 = 1 from Subtype.ext (by simp [proj]),f.target]

/-- The genuine point set of any fully drawn multigraph cycle is Jordan. -/
theorem LocalDrawing.drawn_cycle_isJordanCurve {G : FiniteMultigraph} (d : LocalDrawing G)
    (c : GraphCycle G) (hl : c.edgeSet ⊆ d.localEdges) :
    Schoenflies.IsJordanCurve (Q23.External.planeHomeomorph ⁻¹' d.cycleImage c) := by
  have hlen := c.length_ge_two
  let a : Fin c.length := ⟨0,by omega⟩
  let b : Fin c.length := ⟨1,by omega⟩
  have hn : a ≠ b := by
    intro h
    have hh := congrArg Fin.val h
    change (0 : ℕ) = 1 at hh
    omega
  obtain ⟨p,q,hp,hq,hps,hpf,hqs,hqf,he,hed,hv,hvi⟩ := graphCycle_arc_partition c a b hn
  have hpl : p.edgeSet ⊆ d.localEdges := by
    intro e hx
    apply hl
    rw [← he]
    exact Or.inl hx
  have hql : q.edgeSet ⊆ d.localEdges := by
    intro e hx
    apply hl
    rw [← he]
    exact Or.inr hx
  have hp' := d.drawn_path_schoenflies_arc p hp hpl
  have hq' := d.drawn_path_schoenflies_arc q hq hql
  rw [hps,hpf] at hp'
  rw [hqs,hqf] at hq'
  have hu := drawing_two_paths_union d p q c hv he
  rw [← hu,preimage_union]
  refine Schoenflies.IsJordanCurve.of_two_arcs hp' hq' ?_
  intro w hw hw'
  let F := Q23.External.planeHomeomorph
  have hh : F w ∈ d.pathImage p ∩ d.pathImage q := ⟨hw,hw'⟩
  rw [drawing_two_paths_inter d p q hed] at hh
  obtain ⟨v,hv,hvw⟩ := hh
  rcases hvi hv with rfl | rfl
  · exact Or.inl ((F.symm_apply_apply w).symm.trans (congrArg F.symm hvw.symm))
  · exact Or.inr ((F.symm_apply_apply w).symm.trans (congrArg F.symm hvw.symm))

/-- A fully drawn Q23 cycle bounds an actual parameterized Jordan disk,
including when the cycle consists of two distinct parallel edges. -/
theorem LocalDrawing.exists_cycleJordanDisk {G : FiniteMultigraph} (d : LocalDrawing G)
    (c : GraphCycle G) (hl : c.edgeSet ⊆ d.localEdges) :
    ∃ J : JordanDisk, J.boundary = d.cycleImage c :=
  Q23.External.exists_repairJordanDisk (d.drawn_cycle_isJordanCurve c hl)

/-- The same exact physical cycle can be used immediately wherever the repair
code expects its bundled embedded-Jordan-cycle representation. -/
theorem LocalDrawing.exists_embeddedJordanCycle {G : FiniteMultigraph} (d : LocalDrawing G)
    (c : GraphCycle G) (hl : c.edgeSet ⊆ d.localEdges) :
    ∃ J : EmbeddedJordanCycle d, J.cycle = c := by
  obtain ⟨disk,hdisk⟩ := d.exists_cycleJordanDisk c hl
  exact ⟨⟨c,disk,hl,hdisk.symm⟩,rfl⟩

#print axioms graphCycle_arc_partition
#print axioms LocalDrawing.drawn_path_schoenflies_arc
#print axioms LocalDrawing.drawn_cycle_isJordanCurve
#print axioms LocalDrawing.exists_cycleJordanDisk
#print axioms LocalDrawing.exists_embeddedJordanCycle
end Q23.Repair
