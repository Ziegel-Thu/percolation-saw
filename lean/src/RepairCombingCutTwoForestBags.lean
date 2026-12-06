import RepairCombingCutBranchCapacity

open Set
namespace Q23.Repair

noncomputable section
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex := inferInstanceAs (DecidableEq (Fin G.vertexCount))

/-- Conditional data for an annular band cut open by short essential nooses:
a triangular primal face uses three short forest paths; two short fixed
paths repair the dual-cotree deletion; fixed glue vertices are the two
actual adhesions. The hard geometric requirement is the rooted connected
occurrence of every nonfixed primal vertex. -/
structure TwoForestFaceBags (G : FiniteMultigraph) (J : Type*) [PartialOrder J]
    (D L : ℕ) where
  root : J
  root_le : ∀ j, root ≤ j
  depth : J → ℕ
  depth_strict : StrictMono depth
  ancestors : AncestorsComparable J
  face : J → Fin 3 → G.Vertex
  chain : G.Vertex → Finset G.Vertex
  chain_size : ∀ v, (chain v).card ≤ D
  own_chain : ∀ v, v ∈ chain v
  joinLeft : G.Vertex
  joinRight : G.Vertex
  seam : Finset G.Vertex
  seam_size : seam.card ≤ L
  allFaceEdges : ∀ e, ∃ (j : J) (u v : Fin 3), G.src e = face j u ∧ G.dst e = face j v
  nonfixed_trace : ∀ v, v ∉ (chain joinLeft ∪ chain joinRight) ∪ seam →
    RootedBagSubtree {j | ∃ i : Fin 3, v ∈ chain (face j i)}

namespace TwoForestFaceBags
variable {G : FiniteMultigraph} {J : Type*} [PartialOrder J] {D L : ℕ}
variable (F : TwoForestFaceBags G J D L)

def fixed : Finset G.Vertex := (F.chain F.joinLeft ∪ F.chain F.joinRight) ∪ F.seam

def localBag (j : J) : Finset G.Vertex :=
  (F.chain (F.face j 0) ∪ F.chain (F.face j 1)) ∪ F.chain (F.face j 2)

def bag (j : J) : Finset G.Vertex := F.localBag j ∪ F.fixed

theorem fixed_size : F.fixed.card ≤ 2*D+L := by
  unfold fixed
  have a := Finset.card_union_le (F.chain F.joinLeft ∪ F.chain F.joinRight) F.seam
  have b := Finset.card_union_le (F.chain F.joinLeft) (F.chain F.joinRight)
  have c := F.chain_size F.joinLeft
  have e := F.chain_size F.joinRight
  have f := F.seam_size
  omega

theorem local_size (j : J) : (F.localBag j).card ≤ 3*D := by
  unfold localBag
  have a := Finset.card_union_le (F.chain (F.face j 0) ∪ F.chain (F.face j 1)) (F.chain (F.face j 2))
  have b := Finset.card_union_le (F.chain (F.face j 0)) (F.chain (F.face j 1))
  have h0 := F.chain_size (F.face j 0)
  have h1 := F.chain_size (F.face j 1)
  have h2 := F.chain_size (F.face j 2)
  omega

theorem mem_local_iff (v : G.Vertex) (j : J) :
    v ∈ F.localBag j ↔ ∃ i : Fin 3, v ∈ F.chain (F.face j i) := by
  simp only [localBag, Finset.mem_union]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- A genuine rooted bag decomposition with the precise capacity
5D+L. This is the quantitative width bookkeeping; it does not assert
that any particular annular band supplies the inputs. -/
def toBags (k : ℕ) (hk : 5*D+L ≤ k) : AnnularSectionBags G k J where
  depth := F.depth
  depth_strict := F.depth_strict
  ancestors := F.ancestors
  bags := F.bag
  capacity := fun j => by
    unfold bag
    have hc := Finset.card_union_le (F.localBag j) F.fixed
    have hF := F.fixed_size
    have hB := F.local_size j
    omega
  vertex_support := fun v => by
    by_cases h : v ∈ F.fixed
    · have hu : {j | v ∈ F.bag j} = (univ : Set J) := by
        ext j
        constructor
        · intro _; trivial
        · intro _; exact Finset.mem_union_right _ h
      rw [hu]
      exact ⟨F.root,mem_univ _,fun j _ => F.root_le j,fun _ _ _ _ _ => mem_univ _⟩
    · have he : {j | v ∈ F.bag j} = {j | ∃ i : Fin 3, v ∈ F.chain (F.face j i)} := by
        ext j
        simp [bag,h,F.mem_local_iff]
      rw [he]
      exact F.nonfixed_trace v h
  edge_support := fun e => by
    obtain ⟨j,u,v,hu,hv⟩ := F.allFaceEdges e
    refine ⟨j,Finset.mem_union_left _ ((F.mem_local_iff _ j).mpr ⟨u,?_⟩),
      Finset.mem_union_left _ ((F.mem_local_iff _ j).mpr ⟨v,?_⟩)⟩
    · rw [hu]; exact F.own_chain _
    · rw [hv]; exact F.own_chain _

end TwoForestFaceBags
end
end Q23.Repair
#print axioms Q23.Repair.TwoForestFaceBags.toBags
