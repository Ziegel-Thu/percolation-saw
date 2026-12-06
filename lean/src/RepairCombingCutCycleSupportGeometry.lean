import RepairCombingCutAtomicEulerBound
import RepairCombingCutAtomicDarts
import RepairCombingCutIndexedPathExact

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

namespace LabelledAtomicDrawing

variable {G : FiniteMultigraph} {full : List Piece} (A : LabelledAtomicDrawing G full)

/-- A vertex of the actual drawing on the realized separator cannot
hide inside the interior of another named edge. It is necessarily an
original vertex of the cycle itself. -/
theorem cycle_support_geom_vertex
    (clean : CleanAtomicOverlay full) (incident : ∀ v, ∃ e, G.IncidentAt e v)
    (C : GraphCycle G) (v : G.Vertex)
    (hv : A.point v ∈ cover (A.atomicPieces C.edgeFinset)) :
    v ∈ C.vertexSet := by
  obtain ⟨P,hP,hpv⟩ : ∃ P ∈ A.atomicPieces C.edgeFinset, A.point v ∈ P.seg := by
    simpa [cover,Set.mem_iUnion] using hv
  obtain ⟨e,he,heP⟩ := A.mem_atomicPieces.mp hP
  obtain ⟨e₀,hinc⟩ := incident v
  let B : AtomicIncident full (A.point v) := ⟨(A.labels e₀).val,(A.labels e₀).property,by
    rw [A.endpoints]
    exact hinc.elim (fun h => Or.inl (congrArg A.point h)) (fun h => Or.inr (congrArg A.point h))⟩
  have hEnd := (endpoint_or_interior hpv).resolve_right
    (point_not_in_atomic_interior clean B P (A.atomicPieces_subset_full C.edgeFinset hP))
  rw [← heP,A.endpoints] at hEnd
  have ee : G.src e = v ∨ G.dst e = v :=
    hEnd.elim (fun h => Or.inl (A.inj h)) (fun h => Or.inr (A.inj h))
  obtain ⟨i,hie⟩ := C.mem_edgeFinset.mp he
  rw [← hie] at ee
  rcases (C.incidence i) with ⟨h1,h2⟩|⟨h1,h2⟩
  · rcases ee with rfl|rfl
    · exact ⟨i,h1.symm⟩
    · exact ⟨_,h2.symm⟩
  · rcases ee with rfl|rfl
    · exact ⟨_,h1.symm⟩
    · exact ⟨i,h2.symm⟩

include A in
/-- Retain the actual original path when closing a chord through a
connected support; the cycle's vertex set is definitionally the path
support, while edge labels are exactly the old path plus that chord. -/
theorem fundamental_cycle_with_original_path
    (clean : CleanAtomicOverlay full) (T : Set G.Edge)
    (hConn : ∀ u v : (univ : Set G.Vertex), (G.frontierConnectorGraph univ T).Reachable u v)
    (e : G.Edge) (he : e ∉ T) :
    ∃ (P : GraphPath G) (C : GraphCycle G),
      P.start = G.src e ∧ P.finish = G.dst e ∧ P.edgeSet ⊆ T ∧
      C.vertexSet = P.vertexSet ∧ C.edgeSet = insert e P.edgeSet := by
  let u : (univ : Set G.Vertex) := ⟨G.src e,mem_univ _⟩
  let v : (univ : Set G.Vertex) := ⟨G.dst e,mem_univ _⟩
  obtain ⟨P,hs,ht,_,hP⟩ := G.frontierConnector_path univ T u v (hConn u v)
  have hN := A.no_loop clean e
  have hPos : 0 < P.length := by
    by_contra! h
    have e0 : (0 : Fin (P.length+1)) = Fin.last P.length := by apply Fin.ext; simp; omega
    apply hN
    change P.start = G.src e at hs
    change P.finish = G.dst e at ht
    rw [← hs,← ht]
    exact congrArg P.vertex e0
  have hi : G.Incident e P.finish P.start := Or.inr ⟨hs.symm,ht.symm⟩
  obtain ⟨C,hV,hE⟩ := graphCycle_of_path_and_edge P hPos e hi (fun h => he (hP h))
  exact ⟨P,C,hs,ht,hP,hV,hE⟩

end LabelledAtomicDrawing
end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.cycle_support_geom_vertex
#print axioms Q23.Repair.LabelledAtomicDrawing.fundamental_cycle_with_original_path
