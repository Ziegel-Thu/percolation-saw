import RepairCombingCutDualRotation

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph} {F : Type*}

def radialLayerFrontier (left right : G.Edge → F) (level : F → ℕ) (n : ℕ) : Set G.Edge :=
  {e | (level (left e) < n ∧ n ≤ level (right e)) ∨
    (level (right e) < n ∧ n ≤ level (left e))}

/-- At one original vertex the levels of all incident faces differ by
at most one in the face metric whose steps go through a common primal
vertex. Thus different frontiers are disjoint even in original
vertices, not only in edge labels. No bounded primal degree is assumed. -/
theorem radialLayerFrontier_incidence_disjoint
    (left right : G.Edge → F) (level : F → ℕ)
    (hshort : ∀ v e f, G.IncidentAt e v → G.IncidentAt f v →
      ∀ a ∈ ({left e,right e} : Set F), ∀ b ∈ ({left f,right f} : Set F),
        level a ≤ level b + 1)
    {n m : ℕ} (hne : n ≠ m) {e f : G.Edge}
    (he : e ∈ radialLayerFrontier left right level n)
    (hf : f ∈ radialLayerFrontier left right level m)
    (v : G.Vertex) (hev : G.IncidentAt e v) (hfv : G.IncidentAt f v) : False := by
  change _ ∨ _ at he hf
  obtain ⟨lo,hi,hlo,hhi,hlo',hhi'⟩ :
      ∃ lo hi, lo ∈ ({left e,right e} : Set F) ∧ hi ∈ ({left e,right e} : Set F) ∧
        level lo < n ∧ n ≤ level hi := by
    rcases he with h | h
    · exact ⟨left e,right e,by simp,by simp,h.1,h.2⟩
    · exact ⟨right e,left e,by simp,by simp,h.1,h.2⟩
  obtain ⟨lo₂,hi₂,hlo₂,hhi₂,hlo₂',hhi₂'⟩ :
      ∃ lo hi, lo ∈ ({left f,right f} : Set F) ∧ hi ∈ ({left f,right f} : Set F) ∧
        level lo < m ∧ m ≤ level hi := by
    rcases hf with h | h
    · exact ⟨left f,right f,by simp,by simp,h.1,h.2⟩
    · exact ⟨right f,left f,by simp,by simp,h.1,h.2⟩
  have hh := hshort v e f hev hfv hi hhi lo₂ hlo₂
  have hh₂ := hshort v f e hfv hev hi₂ hhi₂ lo hlo
  exact hne (by omega)

/-- The certified face rotations make every level frontier even before
any choice of a cycle or a parity ray. -/
theorem radialLayerFrontier_even
    (left right : G.Edge → F) (level : F → ℕ) (n : ℕ)
    (rot : ∀ v : G.Vertex, IsEmpty (PrimalIncidentDart G v) ∨
      Nonempty (DualFaceRotation left right v))
    (E : Finset G.Edge)
    (hE : (↑E : Set G.Edge) = radialLayerFrontier left right level n) :
    ∀ v, frontierDegreeParity E v = 0 := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  have eq : E = Finset.univ.filter (fun e => decide (level (left e) < n) ≠ decide (level (right e) < n)) := by
    ext e
    have he : e ∈ E ↔ e ∈ radialLayerFrontier left right level n :=
      Set.ext_iff.mp hE e
    rw [he,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,radialLayerFrontier,mem_setOf_eq]
    by_cases hL : level (left e) < n <;> by_cases hR : level (right e) < n <;>
      simp [hL,hR,not_lt.mp]
  rw [eq]
  exact dual_frontier_even_of_rotation left right rot (fun f => decide (level f < n))

end Q23.Repair
#print axioms Q23.Repair.radialLayerFrontier_incidence_disjoint
#print axioms Q23.Repair.radialLayerFrontier_even
