import RepairCombingCutCotreeOrder
import RepairCombingCutFaceTraceSeparator
import RepairCombingCutTwoForestBags

open Set SimpleGraph
namespace Q23.Repair

local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

/-- Finite face bags on the exact rooted cotree. The low-width branch
reduces to actual primal separators for cuts at cotree edges, not to
an assumed running-intersection condition or assumed bags. -/
theorem finiteCotreeBags_of_primal_separators
    {G : FiniteMultigraph} {F : Type} [Finite F] (D : ParentDepth F)
    (height adhesion cap : ℕ) (hcap : 5*height+adhesion ≤ cap)
    (corners : F → Fin 3 → G.Vertex)
    (chain : G.Vertex → Finset G.Vertex)
    (hchain : ∀ v, (chain v).card ≤ height)
    (own : ∀ v, v ∈ chain v)
    (joinLeft joinRight : G.Vertex) (seam : Finset G.Vertex)
    (hseam : seam.card ≤ adhesion)
    (on_face : ∀ v, ∃ f i, corners f i = v)
    (edge_face : ∀ e, ∃ (f : F) (i j : Fin 3),
       G.src e = corners f i ∧ G.dst e = corners f j) :
    letI := D.orderInf
    (∀ j, j ≠ D.root → FaceTraceSeparator D.p j
      (fun f x => ∃ i, corners f i = x) (fun u v => u ∈ chain v)
      (↑((chain joinLeft ∪ chain joinRight) ∪ seam) : Set G.Vertex)) →
    Nonempty (AnnularSectionBags G cap F) := by
  letI := D.orderInf
  intro sep
  let inputs : TwoForestFaceBags G F height adhesion :=
    { root := D.root
      root_le := D.root_below
      depth := D.d
      depth_strict := D.orderInf_depth
      ancestors := D.orderInf_ancestors
      face := corners
      chain := chain
      chain_size := hchain
      own_chain := own
      joinLeft := joinLeft
      joinRight := joinRight
      seam := seam
      seam_size := hseam
      allFaceEdges := edge_face
      nonfixed_trace := by
        intro v hv
        have hne : ∃ f x, (∃ i, corners f i = x) ∧ v ∈ chain x := by
          obtain ⟨f,i,hfi⟩ := on_face v
          exact ⟨f,v,⟨i,hfi⟩,own _⟩
        have h := face_corner_desc_rooted_of_separators D.d D.orderInf_depth
          D.root D.root_below D.p D.orderInf_parent_lt D.orderInf_le_parent
          (fun f x => ∃ i, corners f i = x) (fun u x => u ∈ chain x)
          (↑((chain joinLeft ∪ chain joinRight) ∪ seam) : Set G.Vertex) sep v hv hne
        have he : {f | ∃ x, (∃ i, corners f i = x) ∧ v ∈ chain x} =
            {f | ∃ i : Fin 3, v ∈ chain (corners f i)} := by
          ext f
          constructor
          · rintro ⟨x,⟨i,rfl⟩,hh⟩
            exact ⟨i,hh⟩
          · rintro ⟨i,hi⟩
            exact ⟨_,⟨i,rfl⟩,hi⟩
        rw [he] at h
        exact h }
  exact ⟨inputs.toBags cap hcap⟩

end Q23.Repair
#print axioms Q23.Repair.finiteCotreeBags_of_primal_separators
