import RepairCombingCutGlueRootedBags

open Set
namespace Q23.Repair

/-- A genuine partial tree decomposition for one collection of original
edges. A vertex outside this part need not have a bag; every vertex that
does occur has a connected occurrence subtree. -/
structure PlacedBandBags (G : FiniteMultigraph) (E : Set G.Edge) (k : ℕ)
    (J : Type*) [PartialOrder J] where
  root : RootNode J
  offset : ℕ
  depth : J → ℕ
  depth_strict : StrictMono depth
  depth_lt : ∀ j, depth j < offset
  ancestors : AncestorsComparable J
  bag : J → Finset G.Vertex
  size : ∀ j, (bag j).card ≤ k
  trace : ∀ v, {j | v ∈ bag j}.Nonempty → RootedBagSubtree {j | v ∈ bag j}
  edge_support : ∀ e ∈ E, ∃ j, G.src e ∈ bag j ∧ G.dst e ∈ bag j

namespace PlacedBandBags
variable {G : FiniteMultigraph} {E E' : Set G.Edge} {k : ℕ}
    {J K : Type*} [PartialOrder J] [PartialOrder K]

/-- Glue across one real adhesion without any increase of the capacity.
Only vertices genuinely shared by the two parts must occur in both roots. -/
def join (A : PlacedBandBags G E k J) (B : PlacedBandBags G E' k K)
    (hSeam : ∀ v, {j | v ∈ A.bag j}.Nonempty → {j | v ∈ B.bag j}.Nonempty →
      v ∈ A.bag A.root.root ∧ v ∈ B.bag B.root.root) :
    PlacedBandBags G (E ∪ E') k (JoinedBandNode J K A.root) where
  root := ⟨JoinedBandNode.left A.root.root, JoinedBandNode.root_le⟩
  offset := A.offset+B.offset
  depth := JoinedBandNode.depth A.depth B.depth A.offset
  depth_strict := JoinedBandNode.depth_strict _ _ _ A.depth_strict B.depth_strict A.depth_lt
  depth_lt := by
    intro j
    cases j with
    | left i =>
      change A.depth i < A.offset+B.offset
      have := A.depth_lt i
      omega
    | right i =>
      change A.offset+B.depth i < A.offset+B.offset
      have := B.depth_lt i
      omega
  ancestors := JoinedBandNode.ancestors_comparable A.ancestors B.ancestors
  bag := fun j => match j with
    | .left i => A.bag i
    | .right i => B.bag i
  size := by
    intro j
    cases j with
    | left i => exact A.size i
    | right i => exact B.size i
  trace := by
    intro v hv
    let U : Set J := {j | v ∈ A.bag j}
    let V : Set K := {j | v ∈ B.bag j}
    have hTrace : {j : JoinedBandNode J K A.root | v ∈
        (match j with | .left i => A.bag i | .right i => B.bag i)} =
        JoinedBandNode.trace (L := A.root) U V := by
      ext j
      cases j <;> rfl
    rw [hTrace] at hv ⊢
    have hu : U = ∅ ∨ RootedBagSubtree U := by
      by_cases h : U.Nonempty
      · exact Or.inr (A.trace v h)
      · exact Or.inl (not_nonempty_iff_eq_empty.mp h)
    have hw : V = ∅ ∨ RootedBagSubtree V := by
      by_cases h : V.Nonempty
      · exact Or.inr (B.trace v h)
      · exact Or.inl (not_nonempty_iff_eq_empty.mp h)
    obtain ⟨j,hj⟩ := hv
    apply JoinedBandNode.rooted_trace (R := B.root) hu hw (hSeam v)
    cases j with
    | left i => exact Or.inl ⟨i,hj⟩
    | right i => exact Or.inr ⟨i,hj⟩
  edge_support := by
    intro e he
    rcases he with he | he
    · obtain ⟨j,hs,ht⟩ := A.edge_support e he
      exact ⟨JoinedBandNode.left j,hs,ht⟩
    · obtain ⟨j,hs,ht⟩ := B.edge_support e he
      exact ⟨JoinedBandNode.right j,hs,ht⟩

def toAnnular (A : PlacedBandBags G E k J) (hE : E = univ)
    (hV : ∀ v, {j | v ∈ A.bag j}.Nonempty) : AnnularSectionBags G k J :=
  ⟨A.depth,A.depth_strict,A.ancestors,A.bag,A.size,
    fun v => A.trace v (hV v),fun e => A.edge_support e (hE.symm ▸ mem_univ _)⟩

end PlacedBandBags
end Q23.Repair
#print axioms Q23.Repair.PlacedBandBags.join
