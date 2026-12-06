import RepairCombedDiskRow

open Set
namespace Q23.Repair

private theorem latticePoint_ne_of_adj {u v : Vertex} (h : latticeAdj u v) :
    latticePoint u ≠ latticePoint v := by
  intro hp
  have h1 : (u.1 : ℝ) = (v.1 : ℝ) := congrArg Prod.fst hp
  have h2 : (u.2 : ℝ) = (v.2 : ℝ) := congrArg Prod.snd hp
  have h' : u = v := Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  simp [latticeAdj,h'] at h

theorem combed_midway_not_lattice {u v : Vertex} (h : latticeAdj u v) (w : Vertex) :
    midpoint ℝ (latticePoint u) (latticePoint v) ≠ latticePoint w := by
  intro hw
  have hM := midpoint_mem_openSegment (𝕜 := ℝ) (latticePoint u) (latticePoint v)
  have hS := openSegment_subset_segment ℝ _ _ hM
  have hw' := lattice_vertex_on_segment_endpoint w u v h (show latticePoint w ∈ segment ℝ (latticePoint u) (latticePoint v) from hw ▸ hS)
  rcases hw' with h|h
  · exact latticePoint_ne_of_adj (u := u) (v := v) ‹latticeAdj u v›
      (left_mem_openSegment_iff.mp ((hw.trans (congrArg latticePoint h)) ▸ hM))
  · exact latticePoint_ne_of_adj (u := u) (v := v) ‹latticeAdj u v›
      (right_mem_openSegment_iff.mp ((hw.trans (congrArg latticePoint h)) ▸ hM))

/-- Midpoints of physical unit bonds identify the *bond*, not merely a
common vertex or an undirected arc up to reparametrization. -/
theorem PhysicalBand.rail_midpoint_iff_bond {a q : ℕ} (B : PhysicalBand a q)
    (j : Fin q) (u v : Vertex) (h : latticeAdj u v) :
    midpoint ℝ (latticePoint u) (latticePoint v) ∈ B.annulus.drawing.pathImage (B.railData.rail j) ↔
      ∃ f ∈ (B.railData.rail j).edgeSet, B.edge f = edgeOfAdjacent u v h := by
  let d := B.annulus.drawing
  let P := B.railData.rail j
  let m := midpoint ℝ (latticePoint u) (latticePoint v)
  have hS : m ∈ segment ℝ (latticePoint u) (latticePoint v) :=
    openSegment_subset_segment ℝ _ _ (midpoint_mem_openSegment _ _)
  change m ∈ d.pathImage P ↔ _
  constructor
  · rintro (⟨w, _, hw⟩ | hp)
    · exact (combed_midway_not_lattice h (B.vertex w) (hw.symm.trans (B.vertexPoint_eq w))).elim
    · obtain ⟨f,hf,hm⟩ := mem_iUnion₂.mp hp
      rw [B.edgeImage_eq] at hm
      refine ⟨f,hf,?_⟩
      by_contra hne
      obtain ⟨hs,_⟩ := uniformSupply_lattice_segments_meet_at_ends h (B.adjacent f) (fun he => hne he.symm) hS hm
      rcases hs with hs|hs
      · exact combed_midway_not_lattice h u hs
      · exact combed_midway_not_lattice h v hs
  · rintro ⟨f,hf,he⟩
    apply Or.inr
    refine mem_iUnion₂.mpr ⟨f,hf,?_⟩
    rw [B.edgeImage_eq]
    have he' := congrArg Subtype.val he
    change s(B.vertex (B.graph.src f),B.vertex (B.graph.dst f)) = s(u,v) at he'
    rcases Sym2.eq_iff.mp he' with ⟨hs,ht⟩|⟨hs,ht⟩
    · rwa [hs,ht]
    · rwa [hs,ht,segment_symm]

theorem saw_midpoint_iff_bond {v : Vertex} {n : ℕ} (Q : SAW v n)
    (u w : Vertex) (h : latticeAdj u w) :
    midpoint ℝ (latticePoint u) (latticePoint w) ∈ endpointWalkTrace Q ↔
      ∃ i : Fin n, edgeOfAdjacent (Q.vertices i.castSucc) (Q.vertices i.succ) (Q.adjacent i) =
        edgeOfAdjacent u w h := by
  let m := midpoint ℝ (latticePoint u) (latticePoint w)
  have hS : m ∈ segment ℝ (latticePoint u) (latticePoint w) :=
    openSegment_subset_segment ℝ _ _ (midpoint_mem_openSegment _ _)
  change m ∈ endpointWalkTrace Q ↔ _
  constructor
  · rintro (⟨i,_,_,hi⟩ | ⟨i,_,_,hi⟩)
    · exact (combed_midway_not_lattice h (Q.vertices i) hi).elim
    · refine ⟨i,?_⟩
      by_contra hne
      obtain ⟨hs,_⟩ := uniformSupply_lattice_segments_meet_at_ends h (Q.adjacent i) (fun he => hne he.symm) hS hi
      rcases hs with hs|hs
      · exact combed_midway_not_lattice h u hs
      · exact combed_midway_not_lattice h w hs
  · rintro ⟨i,hi⟩
    apply Or.inr
    refine ⟨i,Nat.zero_le _,i.isLt,?_⟩
    have hi' := congrArg Subtype.val hi
    change s(Q.vertices i.castSucc,Q.vertices i.succ) = s(u,w) at hi'
    rcases Sym2.eq_iff.mp hi' with ⟨hs,ht⟩|⟨hs,ht⟩
    · rw [hs,ht]; exact hS
    · rw [hs,ht,segment_symm]; exact hS

/-- The continuous trace agreement supplied by combing transports exact
nearest-neighbor bonds in either direction at the central row. -/
theorem combed_row_local_bonds {a q : ℕ} {v : Vertex} {m : ℕ}
    (B : PhysicalBand a q) (Q : SAW v m)
    (b : ℕ) (hfit : 2*b+2 ≤ a) (i : Fin a)
    (hi₁ : b+1 < i.val) (hi₂ : i.val+1 < a-1-b)
    (S : Finset (Fin q))
    (htrace : endpointWalkTrace Q ∩ B.railData.toWeakRailedAnnulus.trimOpen b hfit =
      (⋃ j ∈ S, B.annulus.drawing.pathImage (B.railData.rail j)) ∩
        B.railData.toWeakRailedAnnulus.trimOpen b hfit)
    (u w : Vertex) (h : latticeAdj u w)
    (hu : endpointVertexPoint u ∈ (B.endpointCircle i).disk.boundary) :
    (∃ k : Fin m, edgeOfAdjacent (Q.vertices k.castSucc) (Q.vertices k.succ) (Q.adjacent k) =
        edgeOfAdjacent u w h) ↔
    ∃ j ∈ S, ∃ f ∈ (B.railData.rail j).edgeSet, B.edge f = edgeOfAdjacent u w h := by
  let p := midpoint ℝ (latticePoint u) (latticePoint w)
  have hpT := B.row_step_in_trim b hfit i hi₁ hi₂ u w h hu
    (openSegment_subset_segment ℝ _ _ (midpoint_mem_openSegment _ _))
  rw [← saw_midpoint_iff_bond]
  constructor
  · intro hp
    have hh := (Set.ext_iff.mp htrace p).mp ⟨hp,hpT⟩
    obtain ⟨j,hj,hr⟩ := mem_iUnion₂.mp hh.1
    exact ⟨j,hj,(B.rail_midpoint_iff_bond j u w h).mp hr⟩
  · rintro ⟨j,hj,hr⟩
    exact ((Set.ext_iff.mp htrace p).mpr
      ⟨mem_iUnion₂.mpr ⟨j,hj,(B.rail_midpoint_iff_bond j u w h).mpr hr⟩,hpT⟩).1

end Q23.Repair
#print axioms Q23.Repair.combed_row_local_bonds

namespace Q23.Repair

theorem combed_midpoints_injective_on_bonds {u v w z : Vertex}
    (h₁ : latticeAdj u v) (h₂ : latticeAdj w z)
    (hp : midpoint ℝ (latticePoint u) (latticePoint v) =
      midpoint ℝ (latticePoint w) (latticePoint z)) :
    edgeOfAdjacent u v h₁ = edgeOfAdjacent w z h₂ := by
  by_contra h
  have hM₁ := midpoint_mem_openSegment (𝕜 := ℝ) (latticePoint u) (latticePoint v)
  have hM₂ := midpoint_mem_openSegment (𝕜 := ℝ) (latticePoint w) (latticePoint z)
  have hS₁ := openSegment_subset_segment ℝ _ _ hM₁
  have hS₂ := openSegment_subset_segment ℝ _ _ hM₂
  have hS₂' : midpoint ℝ (latticePoint u) (latticePoint v) ∈
      segment ℝ (latticePoint w) (latticePoint z) := hp.symm ▸ hS₂
  obtain ⟨hE,_⟩ := uniformSupply_lattice_segments_meet_at_ends h₁ h₂ h hS₁ hS₂'
  exact hE.elim (combed_midway_not_lattice h₁ u) (combed_midway_not_lattice h₁ v)

end Q23.Repair
#print axioms Q23.Repair.combed_midpoints_injective_on_bonds
