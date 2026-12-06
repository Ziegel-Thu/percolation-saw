import RepairCircleArc

namespace Q23.Repair

open Set

/-- The four lattice neighbors of a vertex.  Adapted from the same
`HardCounting.lean:9–46` argument recorded in the shared lattice module. -/
private theorem endpoint_adj_four (x y : Vertex) (h : latticeAdj x y) :
    y = (x.1 + 1, x.2) ∨ y = (x.1 - 1, x.2) ∨
    y = (x.1, x.2 + 1) ∨ y = (x.1, x.2 - 1) := by
  have h₁n : Int.natAbs (x.1 - y.1) ≤ 1 := by unfold latticeAdj at h; omega
  have h₂n : Int.natAbs (x.2 - y.2) ≤ 1 := by unfold latticeAdj at h; omega
  have h₁ : |x.1 - y.1| ≤ (1 : ℤ) := by
    have hc : (Int.natAbs (x.1 - y.1) : ℤ) ≤ 1 := by exact_mod_cast h₁n
    simpa only [Int.natCast_natAbs] using hc
  have h₂ : |x.2 - y.2| ≤ (1 : ℤ) := by
    have hc : (Int.natAbs (x.2 - y.2) : ℤ) ≤ 1 := by exact_mod_cast h₂n
    simpa only [Int.natCast_natAbs] using hc
  have h₁b := abs_le.mp h₁
  have h₂b := abs_le.mp h₂
  have hz : x.1 = y.1 ∨ x.2 = y.2 := by
    have hz' : Int.natAbs (x.1 - y.1) = 0 ∨ Int.natAbs (x.2 - y.2) = 0 := by
      unfold latticeAdj at h
      omega
    simpa only [Int.natAbs_eq_zero, sub_eq_zero] using hz'
  have hne : x ≠ y := by
    intro he
    subst y
    norm_num [latticeAdj] at h
  have hne' : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra hc
    push_neg at hc
    exact hne (Prod.ext hc.1 hc.2)
  rcases hz with hx | hy
  · by_cases hp : x.2 < y.2
    · right; right; left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
    · right; right; right; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
  · by_cases hp : x.1 < y.1
    · left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
    · right; left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega

/-- Distinct lattice edges with the same endpoint intersect only there. -/
private theorem endpoint_lattice_fan_inter (x y z : Vertex) (p : Plane)
    (hy : latticeAdj x y) (hz : latticeAdj x z) (hyz : y ≠ z)
    (hp : p ∈ segment ℝ (endpointVertexPoint x) (endpointVertexPoint y))
    (hq : p ∈ segment ℝ (endpointVertexPoint x) (endpointVertexPoint z)) :
    p = endpointVertexPoint x := by
  obtain ⟨r, t, hr, ht, hrt, hp⟩ := hp
  obtain ⟨r', t', hr', ht', hrt', hq⟩ := hq
  have hr_eq : r = 1 - t := by linarith
  have hr'_eq : r' = 1 - t' := by linarith
  rw [hr_eq] at hp
  rw [hr'_eq] at hq
  obtain ⟨a, b⟩ := x
  rcases endpoint_adj_four (a, b) y hy with hy | hy | hy | hy <;> subst y <;>
    rcases endpoint_adj_four (a, b) z hz with hz | hz | hz | hz <;> subst z
  all_goals try { exact (hyz rfl).elim }
  all_goals
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    have hq1 := congrArg Prod.fst hq
    have hq2 := congrArg Prod.snd hq
    apply Prod.ext
    all_goals simp only [endpointVertexPoint, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst, Prod.snd,
      Int.cast_add, Int.cast_sub, Int.cast_one] at *
    all_goals nlinarith

/-- A unit lattice edge with exactly one circle endpoint meets the circle only
at that endpoint.  Different grid edges sharing a vertex form a lattice fan. -/
theorem endpoint_lattice_circle_unique (C : EndpointLatticeCircle) (x y : Vertex)
    (hxy : latticeAdj x y) (hx : endpointVertexPoint x ∈ C.disk.boundary)
    (hy : endpointVertexPoint y ∉ C.disk.boundary)
    (p : Plane) (hp : p ∈ segment ℝ (endpointVertexPoint x) (endpointVertexPoint y))
    (hB : p ∈ C.disk.boundary) : p = endpointVertexPoint x := by
  have hsymm : ∀ {x y : Vertex}, latticeAdj x y → latticeAdj y x := by
    intro x y h
    unfold latticeAdj at *
    simpa only [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, Int.natAbs_neg] using h
  rw [← C.trace_eq_boundary] at hB
  obtain ⟨k, hk⟩ := hB
  let l : Fin C.length := cycleNext C.length (by have := C.length_ge_four; omega) k
  have hyl : y ≠ C.vertex l := by
    intro he
    apply hy
    rw [he]
    exact C.vertex_on_boundary l
  have hyk : y ≠ C.vertex k := by
    intro he
    apply hy
    rw [he]
    exact C.vertex_on_boundary k
  have hkadj : latticeAdj (C.vertex k) (C.vertex l) := C.adjacent k
  have hkseg : p ∈ segment ℝ (endpointVertexPoint (C.vertex k))
      (endpointVertexPoint (C.vertex l)) := hk
  rcases lattice_segments_inter_common_endpoint x y (C.vertex k) (C.vertex l)
      p hxy hkadj hp hkseg with (h | h) | (h | h)
  · have hz : latticeAdj x (C.vertex l) := by simpa only [h] using hkadj
    have hq : p ∈ segment ℝ (endpointVertexPoint x) (endpointVertexPoint (C.vertex l)) := by
      simpa only [h] using hkseg
    exact endpoint_lattice_fan_inter x y (C.vertex l) p hxy hz hyl hp hq
  · have hz : latticeAdj x (C.vertex k) := by
      apply hsymm
      simpa only [h] using hkadj
    have hq : p ∈ segment ℝ (endpointVertexPoint x) (endpointVertexPoint (C.vertex k)) := by
      rw [segment_symm]
      simpa only [h] using hkseg
    exact endpoint_lattice_fan_inter x y (C.vertex k) p hxy hz hyk hp hq
  · exact (hyk h).elim
  · exact (hyl h).elim

end Q23.Repair

#print axioms Q23.Repair.endpoint_lattice_circle_unique
