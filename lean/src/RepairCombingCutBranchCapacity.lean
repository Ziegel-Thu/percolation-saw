import RepairCombingCutPlanarTwoNests

open Set
namespace Q23.Repair
noncomputable section
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex := Classical.decEq _

/-- Three middle sets of a ternary branch node charge every bag vertex
at least twice. This proof keeps the exact factor 3/2 and integer bounds. -/
theorem ternary_branch_capacity {α : Type*} [DecidableEq α]
    (A B C : Finset α) (hA : A ⊆ B ∪ C) (hB : B ⊆ A ∪ C) (hC : C ⊆ A ∪ B) :
    2*((A ∪ B) ∪ C).card ≤ A.card+B.card+C.card := by
  have hAB : (A ∪ B) ∪ C = A ∪ B := Finset.union_eq_left.mpr hC
  have hcover : C ∪ (A ∩ B) = A ∪ B := by
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hC hx
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hx).1
    · intro x hx
      by_cases hc : x ∈ C
      · exact Finset.mem_union_left _ hc
      · rcases Finset.mem_union.mp hx with ha | hb
        · have hb := (Finset.mem_union.mp (hA ha)).resolve_right hc
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha,hb⟩)
        · have ha := (Finset.mem_union.mp (hB hb)).resolve_right hc
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha,hb⟩)
  have hab := Finset.card_union_add_card_inter A B
  have hc := (Finset.card_union_le C (A ∩ B))
  rw [hAB,hcover] at *
  omega

/-- At a physical branch node each vertex in a middle set occurs in at
least two of the three edge-side incidence sets. The bounded witnesses
explicitly include the source and destination incidence sets. -/
theorem ternary_middle_sets_capacity {α : Type*} [DecidableEq α]
    (U V W : Finset α) (k bound : ℕ) (hk : 3*k ≤ 2*bound)
    (hU : (U ∩ (V ∪ W)).card ≤ k) (hV : (V ∩ (U ∪ W)).card ≤ k)
    (hW : (W ∩ (U ∪ V)).card ≤ k) :
    ((U ∩ (V ∪ W)) ∪ (V ∩ (U ∪ W)) ∪ (W ∩ (U ∪ V))).card ≤ bound := by
  have hU' : U ∩ (V ∪ W) ⊆ (V ∩ (U ∪ W)) ∪ (W ∩ (U ∪ V)) := by
    intro x hx
    have hu := (Finset.mem_inter.mp hx).1
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with hv | hw
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv,Finset.mem_union_left _ hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw,Finset.mem_union_left _ hu⟩)
  have hV' : V ∩ (U ∪ W) ⊆ (U ∩ (V ∪ W)) ∪ (W ∩ (U ∪ V)) := by
    intro x hx
    have hv := (Finset.mem_inter.mp hx).1
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with hu | hw
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu,Finset.mem_union_left _ hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw,Finset.mem_union_right _ hv⟩)
  have hW' : W ∩ (U ∪ V) ⊆ (U ∩ (V ∪ W)) ∪ (V ∩ (U ∪ W)) := by
    intro x hx
    have hw := (Finset.mem_inter.mp hx).1
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with hu | hv
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu,Finset.mem_union_right _ hw⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv,Finset.mem_union_right _ hw⟩)
  have h := ternary_branch_capacity _ _ _ hU' hV' hW'
  omega

/-- The constructive branch-to-tree decomposition data: bag traces and
physical incidence support from a rooted branch tree, with exact three
middle sets at internal nodes. Isolated vertices can use singleton leaf
bags on the same rooted tree. -/
structure RootedBranchBagWitness (G : FiniteMultigraph) (k : ℕ) (J : Type*) [PartialOrder J] where
  depth : J → ℕ
  depth_strict : StrictMono depth
  ancestors : AncestorsComparable J
  bag : J → Finset G.Vertex
  vertex_support : ∀ v, RootedBagSubtree {j | v ∈ bag j}
  edge_support : ∀ e, ∃ j, G.src e ∈ bag j ∧ G.dst e ∈ bag j
  branch_shape : ∀ j, (bag j).card ≤ 2 ∨ ∃ U V W : Finset G.Vertex,
    bag j = ((U ∩ (V ∪ W)) ∪ (V ∩ (U ∪ W)) ∪ (W ∩ (U ∪ V))) ∧
    (U ∩ (V ∪ W)).card ≤ k ∧ (V ∩ (U ∪ W)).card ≤ k ∧ (W ∩ (U ∪ V)).card ≤ k

def RootedBranchBagWitness.toBags {G : FiniteMultigraph} {k bound : ℕ} {J : Type*} [PartialOrder J]
    (B : RootedBranchBagWitness G k J) (hleaf : 2 ≤ bound) (hbound : 3*k ≤ 2*bound) :
    AnnularSectionBags G bound J := by
  classical
  refine ⟨B.depth,B.depth_strict,B.ancestors,B.bag,?_,B.vertex_support,B.edge_support⟩
  intro j
  rcases B.branch_shape j with h|⟨U,V,W,h,hU,hV,hW⟩
  · omega
  · rw [h]
    exact ternary_middle_sets_capacity U V W k bound hbound hU hV hW

/-- Quantitative bridge at exactly Adler's one-mark scale. Gu--Tamaki
gives the branch-width threshold 3 times 4(r+1); a formal branch witness
of that width is enough for the precise bag capacity. -/
theorem marked_planar_extraction_of_branch_or_grid
    (h : ∀ (G : FiniteMultigraph) (d : LocalDrawing G), SimpleFiniteGraph G → d.localEdges = univ →
      ∀ r, 0 < r →
      (∃ (J : Type) (_ : PartialOrder J), Nonempty (RootedBranchBagWitness G (12*(r+1)) J)) ∨
      ∃ F Q : AnnularUnmarkedNestedFamily d r,
        Disjoint (F.circle (Fin.last r)).disk.closedDisk (Q.circle (Fin.last r)).disk.closedDisk) :
    FiniteSimpleMarkedPlanarExtraction := by
  apply finiteSimpleMarkedPlanarExtraction_of_two_nests
  intro G d hd hf r hr
  rcases h G d hd hf r hr with hB|hN
  · obtain ⟨J,hJ,⟨B⟩⟩ := hB
    letI : PartialOrder J := hJ
    exact Or.inl ⟨J,hJ,⟨B.toBags (by omega) (by omega)⟩⟩
  · exact Or.inr hN

end
end Q23.Repair
#print axioms Q23.Repair.ternary_middle_sets_capacity

#print axioms Q23.Repair.marked_planar_extraction_of_branch_or_grid
