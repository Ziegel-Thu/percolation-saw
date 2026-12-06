import RepairCombingCutAnnularNormalizationSection

open Set
namespace Q23.Repair
namespace AnnularSectionBags
variable {G : FiniteMultigraph} {k : ℕ} {N : Type*} [PartialOrder N]

/-- A walk in bags may use equal neighboring vertices instead of an edge. -/
theorem trace_of_cooccurring_seq (D : AnnularSectionBags G k N) (m : ℕ)
    (v : Fin (m+1) → G.Vertex)
    (h : ∀ j : Fin m, ∃ n, v j.castSucc ∈ D.bags n ∧ v j.succ ∈ D.bags n) :
    RootedBagSubtree (D.trace (range v)) := by
  induction m with
  | zero =>
    have he : range v = {v 0} := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact mem_singleton_iff.mpr (congrArg v (Fin.ext (by have := j.isLt; change j.val = 0; omega)))
      · rintro rfl
        exact ⟨0,rfl⟩
    rw [he]
    have hh : D.trace {v 0} = {n | v 0 ∈ D.bags n} := by
      ext n
      constructor
      · rintro ⟨_,rfl,hn⟩
        exact hn
      · exact fun hn => ⟨v 0,rfl,hn⟩
    rw [hh]
    exact D.vertex_support _
  | succ m ih =>
    let v' : Fin (m+1) → G.Vertex := fun i => v i.castSucc
    have h' (j : Fin m) : ∃ n, v' j.castSucc ∈ D.bags n ∧ v' j.succ ∈ D.bags n := by
      have he : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      simpa only [v',he] using h j.castSucc
    have hU := ih v' h'
    let x := v (Fin.last (m+1))
    have hconvert : range v = range v' ∪ {x} := by
      ext y
      constructor
      · rintro ⟨j,rfl⟩
        by_cases he : j.val < m+1
        · exact Or.inl ⟨⟨j.val,he⟩,rfl⟩
        · exact Or.inr (mem_singleton_iff.mpr (congrArg v (Fin.ext (by have := j.isLt; simp; omega))))
      · rintro (⟨j,rfl⟩ | h)
        · exact ⟨j.castSucc,rfl⟩
        · exact ⟨Fin.last (m+1),(mem_singleton_iff.mp h).symm⟩
    rw [hconvert,D.trace_union]
    have hV : D.trace {x} = {n | x ∈ D.bags n} := by
      ext n
      constructor
      · rintro ⟨_,rfl,hn⟩
        exact hn
      · exact fun hn => ⟨x,rfl,hn⟩
    rw [hV]
    apply hU.union_of_inter D.ancestors (D.vertex_support x)
    let j := Fin.last m
    obtain ⟨n,h₁,h₂⟩ := h j
    exact ⟨n,⟨v' j,⟨j,rfl⟩,h₁⟩,h₂⟩

end AnnularSectionBags
end Q23.Repair

namespace Q23.Repair
namespace AnnularContactFiber
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

def oldVertex (hspan : S.vertexSet = univ) (v : G.Vertex) : Fin B.count :=
  B.annularBranchAt v (hspan.symm ▸ mem_univ _)

theorem oldVertex_bag_cooccur (hspan : S.vertexSet = univ)
    {k : ℕ} {N : Type*} [PartialOrder N]
    (D : AnnularSectionBags ((B.annularQuotient hspan).annularSection (X.localRetained hspan)) k N)
    (e : G.Edge) (he : e ∈ S.edgeSet ∪ annularWorkZeroEdges R)
    (hl : e ∈ A.drawing.localEdges) :
    ∃ n, oldVertex (B := B) hspan (G.src e) ∈ D.bags n ∧
      oldVertex (B := B) hspan (G.dst e) ∈ D.bags n := by
  by_cases hz : e ∈ S.edgeSet ∩ annularWorkZeroEdges R
  · obtain ⟨i,_,hs,hd⟩ := X.contracted_edge_const e hz
    have hp : (B.annularQuotient hspan).src e = (B.annularQuotient hspan).dst e :=
      X.point_injective ((X.quotient_point_src hspan e).symm.trans
        (hs.trans (hd.symm.trans (X.quotient_point_dst hspan e))))
    change oldVertex (B := B) hspan (G.src e) = oldVertex (B := B) hspan (G.dst e) at hp
    obtain ⟨n,hn,_,_⟩ := D.vertex_support (oldVertex (B := B) hspan (G.src e))
    exact ⟨n,hn,hp ▸ hn⟩
  · have hret : e ∈ annularNormalizationRetained R S := by
      rcases he with hs|hr
      · exact Or.inl ⟨hs,fun hr => hz ⟨hs,hr⟩⟩
      · exact Or.inr ⟨hr,fun hs => hz ⟨hs,hr⟩⟩
    let F := (B.annularQuotient hspan).annularSectionEdge (X.localRetained hspan)
    let e' := F.symm ⟨e,hret,hl,hz⟩
    have hE : F e' = ⟨e,hret,hl,hz⟩ := F.apply_symm_apply _
    obtain ⟨n,hn,hn'⟩ := D.edge_support e'
    change (B.annularQuotient hspan).src (F e').val ∈ D.bags n at hn
    change (B.annularQuotient hspan).dst (F e').val ∈ D.bags n at hn'
    rw [hE] at hn hn'
    exact ⟨n,hn,hn'⟩

/-- Old local path supports push forward to connected bag traces even when
the projected walk repeats a vertex or includes a collapsed old edge. -/
theorem old_path_bag_trace (hspan : S.vertexSet = univ)
    {k : ℕ} {N : Type*} [PartialOrder N]
    (D : AnnularSectionBags ((B.annularQuotient hspan).annularSection (X.localRetained hspan)) k N)
    (P : GraphPath G) (hP : P.edgeSet ⊆ S.edgeSet ∪ annularWorkZeroEdges R)
    (hl : P.edgeSet ⊆ A.drawing.localEdges) :
    RootedBagSubtree (D.trace (oldVertex (B := B) hspan '' P.vertexSet)) := by
  let w : G.Vertex → ((B.annularQuotient hspan).annularSection (X.localRetained hspan)).Vertex :=
    oldVertex (B := B) hspan
  change RootedBagSubtree (D.trace (w '' P.vertexSet))
  have hh : w '' P.vertexSet = range (fun i => w (P.vertex i)) := by
    ext v; constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩; exact ⟨i,h⟩
    · rintro ⟨i,h⟩; exact ⟨_,⟨i,rfl⟩,h⟩
  rw [hh]
  apply D.trace_of_cooccurring_seq
  intro j
  obtain ⟨n,hn,hn'⟩ := X.oldVertex_bag_cooccur hspan D (P.edge j) (hP ⟨j,rfl⟩) (hl ⟨j,rfl⟩)
  rcases P.incidence j with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact ⟨n,hs ▸ hn,ht ▸ hn'⟩
  · exact ⟨n,ht ▸ hn',hs ▸ hn⟩

/-- In particular the original work rows yield connected supports in the
normalized bags, including the row whose only residual edge is a self-loop. -/
theorem original_work_row_bag_trace (hspan : S.vertexSet = univ)
    {k : ℕ} {N : Type*} [PartialOrder N]
    (D : AnnularSectionBags ((B.annularQuotient hspan).annularSection (X.localRetained hspan)) k N)
    (j : Fin a) (hj : 0 < j.val ∧ j.val+1 < a) :
    RootedBagSubtree (D.trace (oldVertex (B := B) hspan '' (R.circle j).cycle.vertexSet)) := by
  let C := R.circle j
  let i : Fin C.cycle.length := ⟨0,by have := C.cycle.length_ge_two; omega⟩
  obtain ⟨P,hV,hE⟩ := single_row_path C.cycle (C.cycle.edge i) ⟨i,rfl⟩
  rw [← hV]
  have hs : P.edgeSet ⊆ C.cycle.edgeSet := by rw [hE]; exact sdiff_subset
  exact X.old_path_bag_trace hspan D P
    (fun e he => Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hs he⟩⟩))
    (hs.trans C.edges_local)

end
end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.old_path_bag_trace
#print axioms Q23.Repair.AnnularContactFiber.original_work_row_bag_trace
