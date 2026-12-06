import RepairNormalizationLiftBuildData

namespace Q23.Repair.Normalization

/-- Restrict the vertex and physical edge sequences to an ordered interval.
The construction includes the degenerate interval, which has zero edges. -/
private theorem graphPath_interval {G : FiniteMultigraph} (p : GraphPath G)
    (i j : Fin (p.length + 1)) (hij : i.val ≤ j.val) :
    ∃ q : GraphPath G, q.length = j.val - i.val ∧
      q.start = p.vertex i ∧ q.finish = p.vertex j ∧
      q.vertexSet ⊆ p.vertexSet ∧ q.edgeSet ⊆ p.edgeSet := by
  let n := j.val - i.val
  let vi : Fin (n + 1) → Fin (p.length + 1) := fun k =>
    ⟨i.val + k.val, by have := k.isLt; have := j.isLt; dsimp [n] at *; omega⟩
  let ei : Fin n → Fin p.length := fun k =>
    ⟨i.val + k.val, by have := k.isLt; have := j.isLt; dsimp [n] at *; omega⟩
  have vinj : Function.Injective vi := by
    intro x y h
    apply Fin.ext
    have hh := congrArg Fin.val h
    dsimp [vi] at hh
    omega
  have vinc (k : Fin n) :
      G.Incident (p.edge (ei k)) (p.vertex (vi k.castSucc))
        (p.vertex (vi k.succ)) := by
    have h0 : vi k.castSucc = (ei k).castSucc := Fin.ext rfl
    have h1 : vi k.succ = (ei k).succ := Fin.ext (by simp [vi, ei]; omega)
    rw [h0, h1]
    exact p.incidence (ei k)
  let q : GraphPath G :=
    ⟨n, fun k => p.vertex (vi k), fun k => p.edge (ei k),
      p.vertex_injective.comp vinj, vinc⟩
  refine ⟨q, rfl, ?_, ?_, ?_, ?_⟩
  · change p.vertex (vi 0) = p.vertex i
    congr 1
  · change p.vertex (vi (Fin.last n)) = p.vertex j
    congr 1
    apply Fin.ext
    simp only [vi, Fin.val_last]
    dsimp [n]
    omega
  · rintro v ⟨k, rfl⟩
    exact ⟨vi k, rfl⟩
  · rintro e ⟨k, rfl⟩
    exact ⟨ei k, rfl⟩

/-- Actual subpath between any two vertices; equal endpoints give length zero.
Only inclusions are required, so reverse order is handled by true path reverse. -/
theorem branch_subpath_exists {G : FiniteMultigraph} (p : GraphPath G)
    (a b : G.Vertex) (ha : a ∈ p.vertexSet) (hb : b ∈ p.vertexSet) :
    ∃ q : GraphPath G, q.start = a ∧ q.finish = b ∧
      q.vertexSet ⊆ p.vertexSet ∧ q.edgeSet ⊆ p.edgeSet := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  by_cases hij : i.val ≤ j.val
  · obtain ⟨q, _, hs, hf, hv, he⟩ := graphPath_interval p i j hij
    exact ⟨q, hs.trans hi, hf.trans hj, hv, he⟩
  · have hji : j.val ≤ i.val := by omega
    obtain ⟨q, _, hs, hf, hv, he⟩ := graphPath_interval p j i hji
    obtain ⟨r, _, hrs, hrf, hrv, hre⟩ := graphPath_reverse_exists q
    refine ⟨r, hrs.trans (hf.trans hi), hrf.trans (hs.trans hj), ?_, ?_⟩
    · rw [hrv]; exact hv
    · rw [hre]; exact he
end Q23.Repair.Normalization
#print axioms Q23.Repair.Normalization.branch_subpath_exists
