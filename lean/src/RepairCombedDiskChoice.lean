import RepairCombedDiskSpec
import HardCounting

open Set
namespace Q23.Repair

private theorem anchor_is_endpoint (x y : Vertex) (h : latticeAdj x y) :
    edgeAnchor (edgeOfAdjacent x y h) = x ∨ edgeAnchor (edgeOfAdjacent x y h) = y := by
  change ofLex (min (toLex x) (toLex y)) = x ∨ ofLex (min (toLex x) (toLex y)) = y
  rcases le_total (toLex x) (toLex y) with h | h
  · exact Or.inl (by rw [min_eq_left h]; rfl)
  · exact Or.inr (by rw [min_eq_right h]; rfl)

theorem combed_anchor_mem_edge (e : Edge) : edgeAnchor e ∈ e.val := by
  rcases e with ⟨s, x, y, h, rfl⟩
  rcases anchor_is_endpoint x y h with he | he
  · change edgeAnchor (edgeOfAdjacent x y h) ∈ s(x,y)
    simp [he]
  · change edgeAnchor (edgeOfAdjacent x y h) ∈ s(x,y)
    simp [he]

private theorem box_trans_origin {x v : Vertex} {n : ℕ}
    (hx : x ∈ box v (n : ℝ)) (hv : v ∈ box (0,0) (n : ℝ)) :
    x ∈ box (0,0) (2 * (n : ℝ)) := by
  change |(x.1 : ℝ) - v.1| ≤ n ∧ |(x.2 : ℝ) - v.2| ≤ n at hx
  change |(v.1 : ℝ) - (0 : ℤ)| ≤ n ∧ |(v.2 : ℝ) - (0 : ℤ)| ≤ n at hv
  change |(x.1 : ℝ) - (0 : ℤ)| ≤ 2 * n ∧ |(x.2 : ℝ) - (0 : ℤ)| ≤ 2 * n
  constructor
  · linarith [abs_sub_le (x.1 : ℝ) v.1 (0 : ℤ), hx.1, hv.1]
  · linarith [abs_sub_le (x.2 : ℝ) v.2 (0 : ℤ), hx.2, hv.2]

theorem latticeAdj_coordinate_bounds {x y : Vertex} (h : latticeAdj x y) :
    |(x.1 : ℝ) - y.1| ≤ 1 ∧ |(x.2 : ℝ) - y.2| ≤ 1 := by
  have hx : Int.natAbs (x.1 - y.1) ≤ 1 := by unfold latticeAdj at h; omega
  have hy : Int.natAbs (x.2 - y.2) ≤ 1 := by unfold latticeAdj at h; omega
  constructor
  · have h : (Int.natAbs (x.1 - y.1) : ℤ) ≤ 1 := by exact_mod_cast hx
    rw [Int.natCast_natAbs] at h
    exact_mod_cast h
  · have h : (Int.natAbs (x.2 - y.2) : ℤ) ≤ 1 := by exact_mod_cast hy
    rw [Int.natCast_natAbs] at h
    exact_mod_cast h

theorem combed_convex_geometricBox (x : Plane) (r : ℝ) : Convex ℝ (geometricBox x r) := by
  have h : geometricBox x r = Icc (x.1-r) (x.1+r) ×ˢ Icc (x.2-r) (x.2+r) := by
    ext p
    change (|p.1-x.1| ≤ r ∧ |p.2-x.2| ≤ r) ↔ _
    simp only [abs_le,Set.mem_prod,Set.mem_Icc]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [h]
  exact convex_Icc _ _ |>.prod (convex_Icc _ _)

theorem combed_edge_trace_anchor_box (e : Edge) :
    endpointEdgeTrace e ⊆ geometricBox (latticePoint (edgeAnchor e)) 2 := by
  rintro p ⟨x, y, hxy, hp⟩
  have hadj : latticeAdj x y := by
    obtain ⟨u, v, h, he⟩ := e.property
    have hsym : latticeAdj v u := by
      unfold latticeAdj at h ⊢
      rw [← Int.natAbs_neg (v.1 - u.1), ← Int.natAbs_neg (v.2 - u.2), neg_sub, neg_sub]
      exact h
    rcases Sym2.eq_iff.mp (he.symm.trans hxy) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact hsym
  have e_eq : e = edgeOfAdjacent x y hadj := Subtype.ext hxy
  have he := anchor_is_endpoint x y hadj
  rw [← e_eq] at he
  have hc := latticeAdj_coordinate_bounds hadj
  apply (combed_convex_geometricBox (latticePoint (edgeAnchor e)) 2).segment_subset ?_ ?_ hp
  · rcases he with he | he
    · simp [he, geometricBox, endpointVertexPoint, latticePoint]
    · change |(x.1 : ℝ) - (edgeAnchor e).1| ≤ 2 ∧ |(x.2 : ℝ) - (edgeAnchor e).2| ≤ 2
      rw [he]
      exact ⟨hc.1.trans (by norm_num), hc.2.trans (by norm_num)⟩
  · rcases he with he | he
    · change |(y.1 : ℝ) - (edgeAnchor e).1| ≤ 2 ∧ |(y.2 : ℝ) - (edgeAnchor e).2| ≤ 2
      rw [he, abs_sub_comm (y.1 : ℝ) x.1, abs_sub_comm (y.2 : ℝ) x.2]
      exact ⟨hc.1.trans (by norm_num), hc.2.trans (by norm_num)⟩
    · simp [he, geometricBox, endpointVertexPoint, latticePoint]

private theorem select_endpoint_free_band {D : Fin 3 → Set Plane}
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (s t : Plane) :
    ∃ i, s ∉ D i ∧ t ∉ D i := by
  classical
  by_contra hh
  have h (i : Fin 3) : s ∈ D i ∨ t ∈ D i := by
    by_cases hs : s ∈ D i
    · exact Or.inl hs
    · exact Or.inr (by by_contra ht; exact hh ⟨i, hs, ht⟩)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  rcases h₀ with hs₀ | ht₀ <;> rcases h₁ with hs₁ | ht₁ <;> rcases h₂ with hs₂ | ht₂ <;>
    first
    | exact Set.disjoint_left.mp (hdis (by decide : (0 : Fin 3) ≠ 1)) hs₀ hs₁
    | exact Set.disjoint_left.mp (hdis (by decide : (0 : Fin 3) ≠ 2)) hs₀ hs₂
    | exact Set.disjoint_left.mp (hdis (by decide : (1 : Fin 3) ≠ 2)) hs₁ hs₂
    | exact Set.disjoint_left.mp (hdis (by decide : (0 : Fin 3) ≠ 1)) ht₀ ht₁
    | exact Set.disjoint_left.mp (hdis (by decide : (0 : Fin 3) ≠ 2)) ht₀ ht₂
    | exact Set.disjoint_left.mp (hdis (by decide : (1 : Fin 3) ≠ 2)) ht₁ ht₂

theorem actual_combed_band_choice : CombedChoiceBuilder := by
  intro ω A n hsize hbands v hv γ P hlen hsub e he
  have hdef := hsub he
  have hxbox := saw_edges_subset_box γ (Finset.mem_filter.mp hdef).1
    (edgeAnchor e) (combed_anchor_mem_edge e)
  obtain ⟨B, hB, hdis⟩ := hbands (edgeAnchor e) (box_trans_origin hxbox hv)
  obtain ⟨i, hs, ht⟩ := select_endpoint_free_band hdis
    (latticePoint (P.2.vertices 0)) (latticePoint (P.2.vertices (Fin.last P.1)))
  have hdefc : (defectEdges ω γ).card ≤ n := by
    calc
      _ ≤ (walkEdges γ).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := Q23.walkEdges_card _
  have hP : P.1 ≤ n + n * boxBudgetSize A n :=
    hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hdefc) _)
  have htwice := Nat.mul_le_mul_left 2 hP
  refine ⟨⟨B i, (hB i).1, (combed_edge_trace_anchor_box e).trans (hB i).2.1,
    (hB i).2.2, hs, ht, ?_⟩⟩
  calc
    _ ≤ 2 * (n + n * boxBudgetSize A n) + boxBudgetSize A n + 2 := Nat.add_le_add_right (Nat.add_le_add_right htwice _) _
    _ = 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 := by ring
    _ ≤ _ := hsize.2

end Q23.Repair
#print axioms Q23.Repair.actual_combed_band_choice
