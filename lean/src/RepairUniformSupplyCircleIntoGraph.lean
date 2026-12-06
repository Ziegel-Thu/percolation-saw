import RepairUniformSupplyExactCircle
import RepairUniformSupplyRingRoute

open Set
noncomputable section
namespace Q23.Repair

/-- The finite bond set of an actual physical circle, used to merge it with
all rails in the SAME finite graph. -/
def EndpointLatticeCircle.bondSet (C : EndpointLatticeCircle) : Set Edge :=
  range fun i : Fin C.length =>
    edgeOfAdjacent (C.vertex i) (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) i))
      (C.adjacent i)

theorem UniformSupplyLatticeGraph.embed_latticeCircle (P : UniformSupplyLatticeGraph)
    (C : EndpointLatticeCircle) (hV : range C.vertex ⊆ range P.vertex)
    (hE : C.bondSet ⊆ range P.bond) :
    ∃ S : EmbeddedJordanCycle P.drawing,
      S.disk = C.disk ∧
      P.vertex '' S.cycle.vertexSet = range C.vertex ∧ P.bond '' S.cycle.edgeSet = C.bondSet := by
  classical
  let n := C.length
  have h₃ : 3 ≤ n := by have := C.length_ge_four; omega
  let N := cycleNext n (by omega)
  let e (i : Fin n) := edgeOfAdjacent (C.vertex i) (C.vertex (N i)) (C.adjacent i)
  choose vv hv using fun i => hV (mem_range_self i)
  choose ee he using fun i : Fin n => hE (show e i ∈ C.bondSet from ⟨i,rfl⟩)
  have hi (i : Fin n) : P.graph.Incident (ee i) (vv i) (vv (N i)) := by
    have h : latticeAdj (P.vertex (vv i)) (P.vertex (vv (N i))) := by rw [hv,hv]; exact C.adjacent i
    apply (P.bond_incident h).mp
    apply Subtype.ext
    change (P.bond (ee i)).val = s(P.vertex (vv i),P.vertex (vv (N i)))
    rw [he,hv,hv]
    rfl
  have hVi : Function.Injective vv := fun i j h =>
    C.vertex_injective ((hv i).symm.trans ((congrArg P.vertex h).trans (hv j)))
  have hEi : Function.Injective ee := by
    intro i j h
    have hh : e i = e j := (he i).symm.trans ((congrArg P.bond h).trans (he j))
    have hq : s(C.vertex i,C.vertex (N i)) = s(C.vertex j,C.vertex (N j)) := congrArg Subtype.val hh
    rcases Sym2.eq_iff.mp hq with h₁|h₂
    · exact C.vertex_injective h₁.1
    · have hA : i = N j := C.vertex_injective h₂.1
      have hB : N i = j := C.vertex_injective h₂.2
      exact (uniformSupply_cycle_no_two_step_return n h₃ i ((congrArg N hB).trans hA.symm)).elim
  let Q : GraphCycle P.graph := ⟨n,by omega,vv,ee,hVi,hEi,hi⟩
  have htrace : P.drawing.cycleImage Q = C.disk.boundary := by
    rw [← C.trace_eq_boundary]
    ext z
    constructor
    · intro hz
      change z ∈ (latticePoint ∘ P.vertex) '' range vv ∪
        ⋃ f ∈ range ee, P.drawing.edgeImage f at hz
      rcases hz with ⟨_,⟨i,rfl⟩,rfl⟩|hz
      · refine ⟨i,?_⟩
        change latticePoint (P.vertex (vv i)) ∈ _
        rw [hv]
        exact left_mem_segment _ _ _
      · obtain ⟨f,⟨i,rfl⟩,hf⟩ := mem_iUnion₂.mp hz
        rw [P.bond_trace,he] at hf
        obtain ⟨a,b,hab,hz⟩ := hf
        refine ⟨i,?_⟩
        rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hz
        · rwa [segment_symm]
    · rintro ⟨i,hi⟩
      apply Or.inr
      refine mem_iUnion₂.mpr ⟨ee i,⟨i,rfl⟩,?_⟩
      rw [P.bond_trace,he]
      exact ⟨_,_,rfl,hi⟩
  let S : EmbeddedJordanCycle P.drawing := ⟨Q,C.disk,by intro e _; trivial,htrace⟩
  refine ⟨S,rfl,?_,?_⟩
  · change P.vertex '' range vv = range C.vertex
    rw [← range_comp]
    exact congrArg range (funext hv)
  · change P.bond '' range ee = range e
    rw [← range_comp]
    exact congrArg range (funext he)

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyLatticeGraph.embed_latticeCircle
