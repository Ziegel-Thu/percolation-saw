import RepairCombingCutAtomicRadialWindows

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- Exact original labels of a clean atomic subdivision in the fixed
geometric coordinates. This records segment geometry without treating
a bend of an un-subdivided edge as an original vertex. -/
structure LabelledAtomicDrawing (G : FiniteMultigraph) (full : List Piece) where
  point : G.Vertex → GeoPlane
  inj : Function.Injective point
  labels : G.Edge ≃ {P : Piece // P ∈ full}
  endpoints : ∀ e, (labels e).val = (point (G.src e),point (G.dst e))

namespace LabelledAtomicDrawing

variable {G : FiniteMultigraph} {full : List Piece}
variable (A : LabelledAtomicDrawing G full)

include A in
theorem no_loop (clean : CleanAtomicOverlay full) (e : G.Edge) : G.src e ≠ G.dst e := by
  intro h
  have hnd := clean.nondeg (A.labels e).val (A.labels e).property
  rw [A.endpoints] at hnd
  exact hnd (congrArg A.point h)

private def toIncident {v : G.Vertex} (k : PrimalIncidentDart G v) :
    AtomicIncident full (A.point v) := by
  refine ⟨(A.labels k.val.1).val,(A.labels k.val.1).property,?_⟩
  have h := k.property
  cases he : k.val.2
  · right
    rw [A.endpoints]
    exact congrArg A.point (by simpa [dartEndpoint,he] using h)
  · left
    rw [A.endpoints]
    exact congrArg A.point (by simpa [dartEndpoint,he] using h)

/-- A dart at an original vertex is one actual endpoint incidence of
its named piece, with no repeated representation at opposite ends. -/
noncomputable def dartEquiv (clean : CleanAtomicOverlay full) (v : G.Vertex) :
    PrimalIncidentDart G v ≃ AtomicIncident full (A.point v) := by
  classical
  refine Equiv.ofBijective A.toIncident ⟨?_,?_⟩
  · intro k l heq
    have h := congrArg Subtype.val heq
    have hf : k.val.1 = l.val.1 := A.labels.injective (Subtype.ext h)
    apply Subtype.ext
    refine Prod.ext hf ?_
    have hp (q : PrimalIncidentDart G v) : dartEndpoint G q.val = v := q.property
    cases hK : k.val.2 <;> cases hL : l.val.2 <;> try rfl
    · have hk : G.dst k.val.1 = v := by
        have hh := hp k
        simp only [dartEndpoint,hK,Bool.false_eq_true,if_false,if_true] at hh
        exact hh
      have hl : G.src l.val.1 = v := by
        have hh := hp l
        simp only [dartEndpoint,hL,Bool.false_eq_true,if_false,if_true] at hh
        exact hh
      have hbad : G.src k.val.1 = G.dst k.val.1 := by rw [hf] at hk; rw [hf,hl,hk]
      exact (A.no_loop clean _ hbad).elim
    · have hk : G.src k.val.1 = v := by
        have hh := hp k
        simp only [dartEndpoint,hK,Bool.false_eq_true,if_false,if_true] at hh
        exact hh
      have hl : G.dst l.val.1 = v := by
        have hh := hp l
        simp only [dartEndpoint,hL,Bool.false_eq_true,if_false,if_true] at hh
        exact hh
      have hbad : G.src k.val.1 = G.dst k.val.1 := by rw [hk,hf,hl]
      exact (A.no_loop clean _ hbad).elim
  · intro p
    let e := A.labels.symm ⟨p.val,p.property.1⟩
    have he : (A.labels e).val = p.val := congrArg Subtype.val (A.labels.apply_symm_apply _)
    rcases p.property.2 with h | h
    · have hv : G.src e = v := A.inj (by rw [← he,A.endpoints] at h; exact h)
      exact ⟨⟨(e,true),hv⟩,Subtype.ext he⟩
    · have hv : G.dst e = v := A.inj (by rw [← he,A.endpoints] at h; exact h)
      exact ⟨⟨(e,false),hv⟩,Subtype.ext he⟩

end LabelledAtomicDrawing
end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.dartEquiv
