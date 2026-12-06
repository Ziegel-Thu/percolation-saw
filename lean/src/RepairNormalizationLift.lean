import RepairNormalizationLiftBuildPath
import RepairNormalizationLiftBuildRoutes
import RepairNormalizationLiftBuildFamily

namespace Q23.Repair.Normalization
noncomputable section
open Set

variable {G H : FiniteMultigraph} {r : ℕ} {D : LocalDiskEmbedding G}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

theorem lift_connectors_exists (M : ZeroBranchRouteChecks (H := H) C S)
    (Q : GraphCycle H) (R : LiftRoutes M Q) : Nonempty (LiftConnectors M Q R) := by
  have h : ∀ i, ∃ p : GraphPath G,
      p.start = (R.path i).finish ∧ p.finish = (R.path (liftNext Q i)).start ∧
      p.vertexSet ⊆ (M.branchPath (Q.vertex (liftNext Q i))).vertexSet ∧
      p.edgeSet ⊆ (M.branchPath (Q.vertex (liftNext Q i))).edgeSet := by
    intro i
    exact branch_subpath_exists _ _ _ (R.finish_mem i) (R.start_mem (liftNext Q i))
  choose p hs hf hv he using h
  exact ⟨⟨p, hs, hf, hv, he⟩⟩

theorem lift_pieces_exists (M : ZeroBranchRouteChecks (H := H) C S)
    (Q : GraphCycle H) (R : LiftRoutes M Q) (B : LiftConnectors M Q R) :
    Nonempty (LiftPieces M Q R B) := by
  have hinter (i : Fin Q.length) :
      (R.path i).vertexSet ∩ (B.path i).vertexSet = {(R.path i).finish} := by
    ext v
    constructor
    · rintro ⟨hr, hb⟩
      rcases R.branch_contact i _ v hr (B.vertices i hb) with ⟨hx, _⟩ | ⟨_, hv⟩
      · exact (liftNext_ne Q i (Q.vertex_injective hx)).elim
      · exact hv
    · intro hv
      have heq : v = (R.path i).finish := hv
      subst v
      refine ⟨⟨Fin.last _, rfl⟩, ?_⟩
      exact ⟨0, B.start_eq i⟩
  have h : ∀ i, ∃ p : GraphPath G, p.length = (R.path i).length + (B.path i).length ∧
      p.start = (R.path i).start ∧ p.finish = (B.path i).finish ∧
      p.vertexSet = (R.path i).vertexSet ∪ (B.path i).vertexSet ∧
      p.edgeSet = (R.path i).edgeSet ∪ (B.path i).edgeSet := by
    intro i
    exact graphPath_concat_exists _ _ (B.start_eq i).symm (hinter i)
  choose p hl hs hf hv he using h
  refine ⟨⟨p, ?_, hs, ?_, hv, he⟩⟩
  · intro i
    rw [hl]
    have := R.positive i
    omega
  · intro i
    exact (hf i).trans (B.finish_eq i)

/-- Lift a quotient simple cycle by actual oriented edge-routes and the
unique connectors inside its two selected incidences in each branch path.
This is a purely finite graph construction, not the local contraction/drawing
geometry, and it stores no terminal or numeric-cost conclusion as a premise. -/
theorem simple_cycle_lift {G H : FiniteMultigraph} {r : ℕ}
    {D : LocalDiskEmbedding G} (C : NestedJordanCycles D r) (S : GraphCycle G)
    (M : ZeroBranchRouteChecks (H := H) C S) : SimpleLiftLeaf C S M := by
  intro Q
  obtain ⟨R⟩ := lift_routes_exists M Q
  obtain ⟨B⟩ := lift_connectors_exists M Q R
  obtain ⟨P⟩ := lift_pieces_exists M Q R B
  obtain ⟨F, hFp, _⟩ := lift_pieces_family M Q R B P
  obtain ⟨L, hLv, hLe⟩ := graphCycle_of_path_cycle_family F
  refine ⟨L, ?_, ?_, ?_⟩
  · rintro f ⟨i, rfl⟩ e he
    rw [hLe]
    refine ⟨i, ?_⟩
    rw [hFp, P.edges, R.edges]
    exact Or.inl he
  · intro e he
    rw [hLe] at he
    obtain ⟨i, hi⟩ := he
    rw [hFp, P.edges] at hi
    rcases hi with hr | hb
    · exact Or.inl ⟨Q.edge i, ⟨i, rfl⟩, by rwa [R.edges] at hr⟩
    · exact Or.inr ⟨Q.vertex (liftNext Q i), ⟨_, rfl⟩, B.edges i hb⟩
  · rintro x ⟨i, rfl⟩
    apply Set.Nonempty.ne_empty
    refine ⟨(R.path i).start, R.start_mem i, ?_⟩
    rw [hLv]
    refine ⟨i, ?_⟩
    rw [hFp, P.vertices]
    exact Or.inl ⟨0, rfl⟩

end
end Q23.Repair.Normalization

#print axioms Q23.Repair.Normalization.simple_cycle_lift
