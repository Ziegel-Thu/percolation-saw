import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset

open Set
namespace Q23.Repair

/-- Choose a maximal disjoint family of eligible full-overlay supports.
The eligibility predicate includes existence of an actual marked short
curvilinear witness; it need not be decidable or algorithmically
enumerated. The maximality is with respect to the full overlay, not just
its original vertices, so meeting an auxiliary face cannot be ignored. -/
theorem exists_maximal_disjoint_noose_supports {V : Type*} [Finite V]
    (eligible : Finset V → Prop) :
    ∃ Q : Finset (Finset V), (∀ s ∈ Q, eligible s) ∧
      ((↑Q : Set (Finset V)).Pairwise Disjoint) ∧
      ∀ s, eligible s → s ∉ Q → ∃ t ∈ Q, ¬ Disjoint s t := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  let A : Set (Finset (Finset V)) := {Q |
     (∀ s ∈ Q, eligible s) ∧ ((↑Q : Set (Finset V)).Pairwise Disjoint)}
  have hA : A.Nonempty := ⟨∅,by simp [A,Set.Pairwise]⟩
  obtain ⟨Q,hQ,hmax⟩ := A.toFinite.exists_maximal hA
  refine ⟨Q,hQ.1,hQ.2,?_⟩
  intro s hs hN
  by_contra! hD
  have hI : insert s Q ∈ A := by
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hs
      · exact hQ.1 _ ht
    · intro i hi j hj hij
      have hi' : i = s ∨ i ∈ Q := Finset.mem_insert.mp (show i ∈ insert s Q from hi)
      have hj' : j = s ∨ j ∈ Q := Finset.mem_insert.mp (show j ∈ insert s Q from hj)
      rcases hi' with hi'|hi' <;> rcases hj' with hj'|hj'
      · exact (hij (hi'.trans hj'.symm)).elim
      · rw [hi']; exact hD j hj'
      · rw [hj']; exact (hD i hi').symm
      · exact hQ.2 hi' hj' hij
  exact hN (hmax hI (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))

end Q23.Repair
#print axioms Q23.Repair.exists_maximal_disjoint_noose_supports
