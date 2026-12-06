import RepairNormalizationData
import RepairPathOps

namespace Q23.Repair.Normalization
noncomputable section
open Set

abbrev liftNext {H : FiniteMultigraph} (Q : GraphCycle H) (i : Fin Q.length) :=
  cycleNext Q.length (by have := Q.length_ge_two; omega) i

theorem liftNext_injective {H : FiniteMultigraph} (Q : GraphCycle H) :
    Function.Injective (liftNext Q) := by
  intro i j hij
  have h := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  have hk := Q.length_ge_two
  simp only [liftNext, cycleNext] at h
  by_cases hi' : i.val + 1 < Q.length <;>
    by_cases hj' : j.val + 1 < Q.length
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h
    apply Fin.ext; omega
  · have he : j.val + 1 = Q.length := by omega
    rw [Nat.mod_eq_of_lt hi', he, Nat.mod_self] at h
    omega
  · have he : i.val + 1 = Q.length := by omega
    rw [he, Nat.mod_self, Nat.mod_eq_of_lt hj'] at h
    omega
  · apply Fin.ext; omega

theorem liftNext_ne {H : FiniteMultigraph} (Q : GraphCycle H) (i : Fin Q.length) :
    liftNext Q i ≠ i := by
  intro hi
  have h := congrArg Fin.val hi
  have hk := Q.length_ge_two
  have hil := i.isLt
  simp only [liftNext, cycleNext] at h
  by_cases hh : i.val + 1 < Q.length
  · rw [Nat.mod_eq_of_lt hh] at h; omega
  · have he : i.val + 1 = Q.length := by omega
    rw [he, Nat.mod_self] at h; omega

variable {G H : FiniteMultigraph} {r : ℕ} {D : LocalDiskEmbedding G}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

/-- The actual routes, oriented by the quotient cycle. No assembled G-cycle. -/
structure LiftRoutes (M : ZeroBranchRouteChecks (H := H) C S) (Q : GraphCycle H) where
  path : Fin Q.length → GraphPath G
  positive : ∀ i, 0 < (path i).length
  vertices : ∀ i, (path i).vertexSet = (M.route (Q.edge i)).vertexSet
  edges : ∀ i, (path i).edgeSet = (M.route (Q.edge i)).edgeSet
  start_mem : ∀ i, (path i).start ∈ (M.branchPath (Q.vertex i)).vertexSet
  finish_mem : ∀ i, (path i).finish ∈ (M.branchPath (Q.vertex (liftNext Q i))).vertexSet
  branch_contact : ∀ i x v, v ∈ (path i).vertexSet →
    v ∈ (M.branchPath x).vertexSet →
    (x = Q.vertex i ∧ v = (path i).start) ∨
      (x = Q.vertex (liftNext Q i) ∧ v = (path i).finish)
  route_contact : ∀ i j, i ≠ j → ∀ v,
    v ∈ (path i).vertexSet → v ∈ (path j).vertexSet →
    (v = (path i).start ∨ v = (path i).finish) ∧
      (v = (path j).start ∨ v = (path j).finish)

/-- Connectors may be zero length, but stay in the next branch path. -/
structure LiftConnectors (M : ZeroBranchRouteChecks (H := H) C S)
    (Q : GraphCycle H) (R : LiftRoutes M Q) where
  path : Fin Q.length → GraphPath G
  start_eq : ∀ i, (path i).start = (R.path i).finish
  finish_eq : ∀ i, (path i).finish = (R.path (liftNext Q i)).start
  vertices : ∀ i, (path i).vertexSet ⊆ (M.branchPath (Q.vertex (liftNext Q i))).vertexSet
  edges : ∀ i, (path i).edgeSet ⊆ (M.branchPath (Q.vertex (liftNext Q i))).edgeSet

/-- A route followed by its next-branch connector, with exact physical support. -/
structure LiftPieces (M : ZeroBranchRouteChecks (H := H) C S)
    (Q : GraphCycle H) (R : LiftRoutes M Q) (B : LiftConnectors M Q R) where
  path : Fin Q.length → GraphPath G
  positive : ∀ i, 0 < (path i).length
  start_eq : ∀ i, (path i).start = (R.path i).start
  finish_eq : ∀ i, (path i).finish = (R.path (liftNext Q i)).start
  vertices : ∀ i, (path i).vertexSet = (R.path i).vertexSet ∪ (B.path i).vertexSet
  edges : ∀ i, (path i).edgeSet = (R.path i).edgeSet ∪ (B.path i).edgeSet

end
end Q23.Repair.Normalization
