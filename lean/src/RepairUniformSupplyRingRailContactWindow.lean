import RepairUniformSupplyRingRailContactOrderedRail

open Set
namespace Q23.Repair

/-- A point of a literal local piece is represented by precisely its
translated rail-clock section, including both endpoints and lattice edges. -/
theorem uniformSupply_trace_of_vertex_window {s t : Vertex} {m n : ℕ}
    (P : SAW s m) (Q : SAW t n) (A : ℕ)
    (hA : A+n ≤ m)
    (hV : ∀ i : Fin (n+1), ∀ hk : A+i.val < m+1,
      P.vertices ⟨A+i.val,hk⟩ = Q.vertices i) :
    endpointWalkSection P A (A+n) = endpointWalkTrace Q := by
  have hc (i : Fin n) :
      let j : Fin m := ⟨A+i.val,by have := i.isLt; omega⟩
      P.vertices j.castSucc = Q.vertices i.castSucc ∧
      P.vertices j.succ = Q.vertices i.succ := by
    intro j
    exact ⟨hV i.castSucc _,by
      have he : j.succ = ⟨A+i.succ.val,by have := i.isLt; simp; omega⟩ :=
        Fin.ext (by simp [j]; omega)
      rw [he,hV]⟩
  ext p
  constructor
  · rintro (⟨i,hi₀,hi₁,hi⟩ | ⟨i,hi₀,hi₁,hi⟩)
    · let j : Fin (n+1) := ⟨i.val-A,by omega⟩
      have he : i = ⟨A+j.val,by have := i.isLt; dsimp [j]; omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [he,hV] at hi
      exact Or.inl ⟨j,Nat.zero_le _,by have := j.isLt; omega,hi⟩
    · let j : Fin n := ⟨i.val-A,by omega⟩
      have he : i = ⟨A+j.val,by have := i.isLt; dsimp [j]; omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have hh := hc j
      rw [he,hh.1,hh.2] at hi
      exact Or.inr ⟨j,Nat.zero_le _,j.isLt,hi⟩
  · rintro (⟨i,_,_,hi⟩ | ⟨i,_,_,hi⟩)
    · let j : Fin (m+1) := ⟨A+i.val,by have := i.isLt; omega⟩
      refine Or.inl ⟨j,by dsimp [j]; omega,by dsimp [j]; have := i.isLt; omega,?_⟩
      exact hi.trans (congrArg endpointVertexPoint (hV _ _).symm)
    · let j : Fin m := ⟨A+i.val,by have := i.isLt; omega⟩
      refine Or.inr ⟨j,by dsimp [j]; omega,by dsimp [j]; have := i.isLt; omega,?_⟩
      have hh := hc i
      change p ∈ segment ℝ (endpointVertexPoint (P.vertices j.castSucc))
        (endpointVertexPoint (P.vertices j.succ))
      rw [hh.1,hh.2]
      exact hi


/-- Trace membership of an actual rail vertex is exactly membership of its
index in the prescribed clock interval. -/
theorem uniformSupply_vertex_mem_section_iff {s : Vertex} {m : ℕ}
    (P : SAW s m) (i : Fin (m+1)) (a b : ℕ) :
    endpointVertexPoint (P.vertices i) ∈ endpointWalkSection P a b ↔
      a ≤ i.val ∧ i.val ≤ b := by
  constructor
  · intro h
    obtain ⟨k,h₁,h₂,h₃,h₄⟩ := uniformSupply_lattice_sections_overlap_index P i.val i.val a b
      ⟨_,Or.inl ⟨i,le_rfl,le_rfl,rfl⟩,h⟩
    exact ⟨by omega,by omega⟩
  · rintro ⟨h₁,h₂⟩
    exact Or.inl ⟨i,h₁,h₂,rfl⟩

/-- A real lattice point on a trace is a walk vertex, including a point
initially supplied via membership of a closed lattice edge. -/
theorem uniformSupply_vertex_exists_on_trace {s v : Vertex} {m : ℕ}
    (P : SAW s m) (h : endpointVertexPoint v ∈ endpointWalkTrace P) :
    ∃ i, P.vertices i = v := by
  rcases h with ⟨i,_,_,hi⟩|⟨i,_,_,hi⟩
  · have h₁ : (v.1:ℝ) = (P.vertices i).1 := congrArg Prod.fst hi
    have h₂ : (v.2:ℝ) = (P.vertices i).2 := congrArg Prod.snd hi
    exact ⟨i,(Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)).symm⟩
  · rcases lattice_vertex_on_segment_endpoint _ _ _ (P.adjacent i) hi with h|h
    · exact ⟨i.castSucc,h.symm⟩
    · exact ⟨i.succ,h.symm⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_trace_of_vertex_window
#print axioms Q23.Repair.uniformSupply_vertex_mem_section_iff
#print axioms Q23.Repair.uniformSupply_vertex_exists_on_trace
