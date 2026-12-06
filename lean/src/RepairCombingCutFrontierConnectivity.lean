import RepairPlane
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Set
namespace Q23.Repair

namespace FiniteMultigraph
variable (G : FiniteMultigraph)

/-- Relative connectivity using only named old edges and old vertices. -/
def frontierConnectorGraph (V : Set G.Vertex) (E : Set G.Edge) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ E, G.Incident e u.val v.val
  symm := by
    constructor
    intro u v h
    obtain ⟨hd,e,he,h⟩ := h
    exact ⟨hd.symm,e,he,h.elim Or.inr Or.inl⟩
  loopless.irrefl := fun _ h => h.1 rfl

theorem frontierConnector_path (V : Set G.Vertex) (E : Set G.Edge) (u v : V)
    (h : (G.frontierConnectorGraph V E).Reachable u v) :
    ∃ P : GraphPath G, P.start = u.val ∧ P.finish = v.val ∧
      P.vertexSet ⊆ V ∧ P.edgeSet ⊆ E := by
  classical
  obtain ⟨p,hp⟩ := h.exists_isPath
  have he (i : Fin p.length) : ∃ e ∈ E,
      G.Incident e (p.getVert i.val).val (p.getVert (i.val+1)).val :=
    (p.adj_getVert_succ i.isLt).2
  let P : GraphPath G :=
    { length := p.length
      vertex := fun i => (p.getVert i.val).val
      edge := fun i => (he i).choose
      vertex_injective := by
        intro i j h
        apply Fin.ext
        have h' : p.getVert i.val = p.getVert j.val := Subtype.ext h
        rw [p.getVert_eq_support_getElem (by have := i.isLt; omega),
          p.getVert_eq_support_getElem (by have := j.isLt; omega)] at h'
        exact hp.support_nodup.getElem_inj_iff.mp h'
      incidence := fun i => (he i).choose_spec.2 }
  refine ⟨P,?_,?_,?_,?_⟩
  · exact congrArg Subtype.val p.getVert_zero
  · exact congrArg Subtype.val p.getVert_length
  · rintro _ ⟨i,rfl⟩
    exact (p.getVert i.val).property
  · rintro _ ⟨i,rfl⟩
    exact (he i).choose_spec.1
end FiniteMultigraph
end Q23.Repair
