import RepairCombingCutAnnularNormalizationRegions
import RepairCombingCutAnnularNormalizationDrawing
import RepairCombingCutAnnularNormalizationLoop

open Set
namespace Q23.Repair
namespace AnnularContactFiber

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

theorem contracted_edge_const (e : G.Edge)
    (he : e ∈ S.edgeSet ∩ annularWorkZeroEdges R) :
    ∃ i, (∀ p ∈ A.drawing.edgeImage e, X.map p = X.point i) ∧
      X.map (A.drawing.vertexPoint (G.src e)) = X.point i ∧
      X.map (A.drawing.vertexPoint (G.dst e)) = X.point i := by
  obtain ⟨i,hi⟩ := B.cover_edges e he
  have hl : e ∈ A.drawing.localEdges := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp he.2
    obtain ⟨_,hj⟩ := mem_iUnion.mp hj
    exact (R.circle j).edges_local hj
  have hh : ∀ p ∈ A.drawing.edgeImage e, X.map p = X.point i := by
    intro p hp
    exact X.image_branch_eq_point i (Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hi,hp⟩⟩))
  exact ⟨i,hh,hh _ (mem_iUnion.mpr ⟨hl,intervalZero,A.drawing.arc_start e hl⟩),
    hh _ (mem_iUnion.mpr ⟨hl,intervalOne,A.drawing.arc_end e hl⟩)⟩

theorem path_vertices_map_const (P : GraphPath G)
    (hP : P.edgeSet ⊆ S.edgeSet ∩ annularWorkZeroEdges R) :
    ∀ v ∈ P.vertexSet, X.map (A.drawing.vertexPoint v) =
      X.map (A.drawing.vertexPoint P.start) := by
  have hj (i : Fin (P.length+1)) : X.map (A.drawing.vertexPoint (P.vertex i)) =
      X.map (A.drawing.vertexPoint P.start) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      obtain ⟨_,_,h₁,h₂⟩ := X.contracted_edge_const _ (hP ⟨i,rfl⟩)
      rcases P.incidence i with ⟨hs,ht⟩|⟨hs,ht⟩
      · rw [hs] at h₁; rw [ht] at h₂
        exact h₂.trans (h₁.symm.trans ih)
      · rw [ht] at h₂; rw [hs] at h₁
        exact h₁.trans (h₂.symm.trans ih)
  rintro _ ⟨i,rfl⟩
  exact hj i

theorem single_row_path (C : GraphCycle G) (e : G.Edge)
    (he : e ∈ C.edgeSet) :
    ∃ P : GraphPath G, P.vertexSet = C.vertexSet ∧ P.edgeSet = C.edgeSet \ {e} := by
  obtain ⟨b,rfl⟩ := he
  let a := cycleNext C.length (by have := C.length_ge_two; omega) b
  have hn := C.length_ge_two
  have ha : a.val = (b.val+1)%C.length := rfl
  have hdist (i : Fin C.length) : cycleForwardDistance C.length a i =
      if i.val < b.val+1 then i.val+C.length-(b.val+1) else i.val-(b.val+1) := by
    unfold cycleForwardDistance
    have hi := i.isLt
    have hb := b.isLt
    by_cases h : b.val+1 < C.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha]
      split_ifs with hi'
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show i.val+C.length-(b.val+1) = C.length + (i.val-(b.val+1)) by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    · have he : b.val+1=C.length := by omega
      rw [he,Nat.mod_self] at ha
      rw [he,ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi,if_pos hi]
      omega
  have hd : cycleForwardDistance C.length a b = C.length-1 := by
    rw [hdist,if_pos (by omega)]
    omega
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    have hb := b.isLt
    by_cases hb' : b.val+1 < C.length
    · rw [Nat.mod_eq_of_lt hb'] at ha
      omega
    · have he : b.val+1=C.length := by omega
      rw [he,Nat.mod_self] at ha
      omega
  obtain ⟨Q,_,_,_,_,hV,hE⟩ := graphCycle_forward_arc C a b hab
  refine ⟨Q,?_,?_⟩
  · rw [hV]
    ext u
    constructor
    · rintro ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨i,rfl,?_⟩
      rw [hd]
      unfold cycleForwardDistance
      have := Nat.mod_lt (i.val+C.length-a.val) (show 0 < C.length by omega)
      omega
  · rw [hE]
    ext e
    constructor
    · rintro ⟨i,rfl,h⟩
      refine ⟨⟨i,rfl⟩,?_⟩
      intro hi
      have he := C.edge_injective (Set.mem_singleton_iff.mp hi)
      subst i
      omega
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,rfl,?_⟩
      have hi' : i.val ≠ b.val := fun he => hi (Set.mem_singleton_iff.mpr (congrArg C.edge (Fin.ext he)))
      have := i.isLt
      rw [hd,hdist]
      split_ifs <;> omega

theorem row_edge_ends (C : GraphCycle G) (e : G.Edge) (he : e ∈ C.edgeSet) :
    G.src e ∈ C.vertexSet ∧ G.dst e ∈ C.vertexSet := by
  obtain ⟨j,rfl⟩ := he
  rcases C.incidence j with h|h <;> exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

/-- A row with precisely one uncontracted edge is realized by that very
drawn self-loop, with its one contact vertex and both geometric sides intact. -/
theorem single_residual_row (hspan : S.vertexSet = univ) (j : Fin a)
    (hj : 0 < j.val ∧ j.val+1 < a) (e : G.Edge)
    (he : (R.circle j).cycle.edgeSet \ S.edgeSet = {e}) :
    (B.annularQuotient hspan).src e = (B.annularQuotient hspan).dst e ∧
      (X.drawing hspan).edgeImage e = X.map '' (R.circle j).disk.boundary ∧
      ∃ J : JordanDisk, J.boundary = (X.drawing hspan).edgeImage e ∧
        J.openDisk = X.map '' (R.circle j).disk.openDisk ∧
        J.closedDisk = X.map '' (R.circle j).disk.closedDisk := by
  let C := R.circle j
  have hem : e ∈ C.cycle.edgeSet \ S.edgeSet := he.symm ▸ mem_singleton e
  obtain ⟨P,hV,hE⟩ := single_row_path C.cycle e hem.1
  have hP : P.edgeSet ⊆ S.edgeSet ∩ annularWorkZeroEdges R := by
    intro f hf
    rw [hE] at hf
    refine ⟨?_,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hf.1⟩⟩⟩
    by_contra hn
    exact hf.2 (he ▸ (show f ∈ C.cycle.edgeSet \ S.edgeSet from ⟨hf.1,hn⟩))
  have hverts (v : G.Vertex) (hv : v ∈ C.cycle.vertexSet) :
      X.map (A.drawing.vertexPoint v) = X.map (A.drawing.vertexPoint (G.src e)) := by
    exact (X.path_vertices_map_const P hP v (hV.symm ▸ hv)).trans
      (X.path_vertices_map_const P hP _ (hV.symm ▸ (row_edge_ends C.cycle e hem.1).1)).symm
  have hlo : e ∈ A.drawing.localEdges := C.edges_local hem.1
  have hact : e ∈ (X.drawing hspan).localEdges := ⟨hlo,fun h => hem.2 h.1⟩
  have hloop : (B.annularQuotient hspan).src e = (B.annularQuotient hspan).dst e :=
    X.point_injective ((X.quotient_point_src hspan e).symm.trans
      ((hverts _ (row_edge_ends C.cycle e hem.1).2).symm.trans (X.quotient_point_dst hspan e)))
  have him : (X.drawing hspan).edgeImage e = X.map '' C.disk.boundary := by
    rw [X.drawing_edgeImage_eq hspan e hact,← C.image_eq_boundary]
    apply subset_antisymm
    · apply image_mono
      intro p hp
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hem.1,hp⟩⟩)
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := hz
      have hstart : A.drawing.vertexPoint (G.src e) ∈ A.drawing.edgeImage e :=
        mem_iUnion.mpr ⟨hlo,intervalZero,A.drawing.arc_start e hlo⟩
      rcases hp with ⟨v,hv,rfl⟩|hp
      · exact ⟨_,hstart,(hverts _ hv).symm⟩
      · obtain ⟨f,hf⟩ := mem_iUnion.mp hp
        obtain ⟨hfc,hfp⟩ := mem_iUnion.mp hf
        by_cases hfe : f = e
        · exact ⟨p,hfe ▸ hfp,rfl⟩
        have hz : f ∈ S.edgeSet ∩ annularWorkZeroEdges R :=
          hP (hE.symm ▸ (show f ∈ C.cycle.edgeSet \ {e} from ⟨hfc,hfe⟩))
        obtain ⟨i,hp,hs,_⟩ := X.contracted_edge_const f hz
        exact ⟨_,hstart,((hverts _ (row_edge_ends C.cycle f hfc).1).symm.trans hs).trans
          (hp _ hfp).symm⟩
  obtain ⟨J,hJ⟩ := (X.drawing hspan).exists_loopJordanDisk e hact hloop
  have hreg := X.row_image_regions j J (hJ.trans him)
  exact ⟨hloop,him,J,hJ,hreg.1.symm,hreg.2.symm⟩

end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.single_residual_row
