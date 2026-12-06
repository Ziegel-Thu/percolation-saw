import RepairCombingCutEvenFrontierPaths
import RepairNormalizationPathClosure

open Set
namespace Q23.Repair

local instance (G : FiniteMultigraph) : DecidableEq G.Edge :=
  inferInstanceAs (DecidableEq (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

def GraphCycle.edgeFinset {G : FiniteMultigraph} (C : GraphCycle G) : Finset G.Edge :=
  Finset.univ.image C.edge

theorem GraphCycle.mem_edgeFinset {G : FiniteMultigraph} (C : GraphCycle G) {e : G.Edge} :
    e ∈ C.edgeFinset ↔ e ∈ C.edgeSet := by
  simp [GraphCycle.edgeFinset,GraphCycle.edgeSet]

theorem GraphCycle.even_incidence {G : FiniteMultigraph} (C : GraphCycle G) (v : G.Vertex) :
    frontierDegreeParity C.edgeFinset v = 0 := by
  letI : NeZero C.length := ⟨by have := C.length_ge_two; omega⟩
  let b (i : Fin C.length) : ZMod 2 := if C.vertex i = v then 1 else 0
  have term (i : Fin C.length) :
      ((if G.src (C.edge i) = v then 1 else 0) + (if G.dst (C.edge i) = v then 1 else 0) : ZMod 2) =
       b i + b (i+1) := by
    have hn : i+1 = cycleNext C.length (by have := C.length_ge_two; omega) i := by
      apply Fin.ext
      simp [Fin.val_add,cycleNext]
    rw [hn]
    rcases C.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp only [b,h1,h2]; split_ifs <;> simp_all
    · simp only [b,h1,h2]; exact add_comm _ _
  unfold frontierDegreeParity GraphCycle.edgeFinset
  rw [Finset.sum_image (fun _ _ _ _ h => C.edge_injective h)]
  simp only [term,Finset.sum_add_distrib]
  have hsum : (∑ i : Fin C.length, b (i+1)) = ∑ i : Fin C.length, b i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin C.length)) b
  rw [hsum,← two_mul,show (2:ZMod 2) = 0 by decide,zero_mul]

/-- Every actual edge of a loopless even frontier is on a simple cycle
supported entirely by that frontier. -/
theorem evenFrontier_cycle_of_edge {G : FiniteMultigraph} (E : Finset G.Edge)
    (hE : ∀ v, frontierDegreeParity E v = 0) (e : G.Edge) (he : e ∈ E)
    (heNL : G.src e ≠ G.dst e) :
    ∃ C : GraphCycle G, e ∈ C.edgeFinset ∧ C.edgeFinset ⊆ E := by
  obtain ⟨P,hs,ht,hP⟩ := evenFrontier_alternate_path E hE e he
  have hp : 0 < P.length := by
    by_contra! hn
    have heq : (0 : Fin (P.length+1)) = Fin.last P.length := by
      apply Fin.ext; simp; omega
    apply heNL
    rw [← hs,← ht]
    exact congrArg P.vertex heq
  have hi : G.Incident e P.finish P.start := Or.inr ⟨hs.symm,ht.symm⟩
  have hx : e ∉ P.edgeSet := fun h => (hP h).2 rfl
  obtain ⟨C,_,hC⟩ := graphCycle_of_path_and_edge P hp e hi hx
  refine ⟨C,C.mem_edgeFinset.mpr (hC.symm ▸ mem_insert e P.edgeSet),?_⟩
  intro f hf
  have h := C.mem_edgeFinset.mp hf
  rw [hC] at h
  rcases h with rfl | h
  · exact he
  · exact (hP h).1

end Q23.Repair
#print axioms Q23.Repair.GraphCycle.even_incidence
#print axioms Q23.Repair.evenFrontier_cycle_of_edge
