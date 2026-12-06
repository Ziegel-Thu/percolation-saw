import RepairCombedDiskChoice

open Set
namespace Q23.Repair

private theorem separated_coordinate {u v x : ℤ} {r : ℕ}
    (hout : ¬ |(u : ℝ) - x| ≤ (r : ℝ))
    (hstep : |(u : ℝ) - v| ≤ 1) :
    ((x : ℝ) + r ≤ u ∧ (x : ℝ) + r ≤ v) ∨
      ((u : ℝ) ≤ x-r ∧ (v : ℝ) ≤ x-r) := by
  have h : ¬ |u - x| ≤ (r : ℤ) := by
    intro h
    apply hout
    exact_mod_cast h
  have h₂ := abs_le.mp hstep
  push Not at h
  rw [lt_abs] at h
  rcases h with h|h
  · have hi : (r : ℤ) + 1 ≤ u - x := by omega
    have hr : (r : ℝ) + 1 ≤ (u : ℝ) - x := by exact_mod_cast hi
    exact Or.inl ⟨by linarith,by linarith⟩
  · have hi : u - x ≤ -(r : ℤ) - 1 := by omega
    have hr : (u : ℝ) - x ≤ -(r : ℝ) - 1 := by exact_mod_cast hi
    exact Or.inr ⟨by linarith,by linarith⟩

/-- The manuscript's one-grid-unit margin excludes the *whole* straight
outside step from the outer disk's support, not just the lattice endpoint.
Thus protecting a midpoint on each outside step cannot affect the trim. -/
theorem combed_outside_step_avoids_support {x u v : Vertex} {r : ℕ}
    (hstep : latticeAdj u v)
    (hout : u ∉ box x (r : ℝ)) :
    Disjoint (segment ℝ (latticePoint u) (latticePoint v))
      (geometricBox (latticePoint x) ((r : ℝ) - 1)) := by
  have hh := latticeAdj_coordinate_bounds hstep
  change ¬ (|(u.1 : ℝ) - x.1| ≤ (r : ℝ) ∧ |(u.2 : ℝ) - x.2| ≤ (r : ℝ)) at hout
  push Not at hout
  apply disjoint_left.mpr
  intro p hp hb
  change |p.1-(x.1 : ℝ)| ≤ (r : ℝ)-1 ∧ |p.2-(x.2 : ℝ)| ≤ (r : ℝ)-1 at hb
  have h₁ := abs_le.mp hb.1
  have h₂ := abs_le.mp hb.2
  by_cases h : |(u.1 : ℝ) - x.1| ≤ (r : ℝ)
  · rcases separated_coordinate (not_le.mpr (hout h)) hh.2 with h|h
    · have hs : segment ℝ (latticePoint u) (latticePoint v) ⊆ {p : Plane | (x.2 : ℝ)+r ≤ p.2} := by
        exact (((convex_Ici ((x.2 : ℝ)+r)).linear_preimage
          (LinearMap.snd ℝ ℝ ℝ))).segment_subset h.1 h.2
      have hp' : (x.2 : ℝ)+r ≤ p.2 := hs hp
      linarith
    · have hs : segment ℝ (latticePoint u) (latticePoint v) ⊆ {p : Plane | p.2 ≤ (x.2 : ℝ)-r} := by
        exact (((convex_Iic ((x.2 : ℝ)-r)).linear_preimage
          (LinearMap.snd ℝ ℝ ℝ))).segment_subset h.1 h.2
      have hp' : p.2 ≤ (x.2 : ℝ)-r := hs hp
      linarith
  · rcases separated_coordinate h hh.1 with h|h
    · have hs : segment ℝ (latticePoint u) (latticePoint v) ⊆ {p : Plane | (x.1 : ℝ)+r ≤ p.1} := by
        exact (((convex_Ici ((x.1 : ℝ)+r)).linear_preimage
          (LinearMap.fst ℝ ℝ ℝ))).segment_subset h.1 h.2
      have hp' : (x.1 : ℝ)+r ≤ p.1 := hs hp
      linarith
    · have hs : segment ℝ (latticePoint u) (latticePoint v) ⊆ {p : Plane | p.1 ≤ (x.1 : ℝ)-r} := by
        exact (((convex_Iic ((x.1 : ℝ)-r)).linear_preimage
          (LinearMap.fst ℝ ℝ ℝ))).segment_subset h.1 h.2
      have hp' : p.1 ≤ (x.1 : ℝ)-r := hs hp
      linarith

end Q23.Repair
#print axioms Q23.Repair.combed_outside_step_avoids_support

namespace Q23.Repair

theorem combed_band_bond_inside_support {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
    {P : RepairWalk v} {e : Edge} (C : CombedBandChoice ω A n v P e)
    (f : C.B.graph.Edge) :
    C.B.edge f ∈ innerEdges (box (edgeAnchor e) (repairRadius A n : ℝ)) := by
  let B := C.B
  have hf : f ∈ B.annulus.drawing.localEdges := by rw [B.all_edges_drawn]; trivial
  have hs := B.annulus.edges_in_annulus f hf
  have hV (u : Vertex) (hu : latticePoint u ∈ B.annulus.outer.closedDisk) :
      u ∈ box (edgeAnchor e) (repairRadius A n : ℝ) := by
    obtain ⟨h₁,h₂⟩ := C.outerBox hu
    exact ⟨h₁.trans (by linarith),h₂.trans (by linarith)⟩
  intro u hu
  change u ∈ s(B.vertex (B.graph.src f),B.vertex (B.graph.dst f)) at hu
  rcases Sym2.mem_iff.mp hu with rfl|rfl
  · apply hV
    apply (hs ?_).1
    rw [B.edgeImage_eq]
    exact left_mem_segment _ _ _
  · apply hV
    apply (hs ?_).1
    rw [B.edgeImage_eq]
    exact right_mem_segment _ _ _

end Q23.Repair
#print axioms Q23.Repair.combed_band_bond_inside_support
