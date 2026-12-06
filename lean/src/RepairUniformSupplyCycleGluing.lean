import RepairUniformSupplyPieces

open Set
namespace Q23.Repair

/-- Open SAWs joined cyclically at literal lattice vertices. Geometric
intersections of distinct pieces occur only at shared labelled ends. -/
structure UniformSupplyPhysicalCyclePieces (ω : Environment) (k : ℕ) where
  k_ge_two : 2 ≤ k
  joint : Fin k → Vertex
  joint_injective : Function.Injective joint
  steps : Fin k → ℕ
  piece : ∀ i, SAW (joint i) (steps i)
  positive : ∀ i, 0 < steps i
  finish : ∀ i, (piece i).vertices (Fin.last (steps i)) =
    joint (cycleNext k (by omega) i)
  all_open : ∀ i, isOpenWalk ω (piece i)
  only_joint_intersections : ∀ i j, i ≠ j → ∀ p,
    p ∈ endpointWalkTrace (piece i) → p ∈ endpointWalkTrace (piece j) →
    ∃ t, p = endpointVertexPoint (joint t) ∧
      (t = i ∨ t = cycleNext k (by omega) i) ∧
      (t = j ∨ t = cycleNext k (by omega) j)

private theorem physicalCycle_vertex_mem {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) {v : G.Vertex} (hv : v ∈ p.vertexSet) :
    d.vertexPoint v ∈ d.pathImage p := Or.inl ⟨v,hv,rfl⟩

private theorem physicalCycle_edge_mem {G : FiniteMultigraph} (d : LocalDrawing G)
    (p : GraphPath G) {e : G.Edge} (he : e ∈ p.edgeSet) :
    d.edgeImage e ⊆ d.pathImage p :=
  fun a ha => Or.inr (mem_iUnion₂.mpr ⟨e,he,ha⟩)

/-- Produce the actual physical lattice graph and embedded Jordan cycle
from the open pieces, keeping the exact trace of every piece. -/
theorem UniformSupplyPhysicalCyclePieces.exists_physical_cycle {ω : Environment} {k : ℕ}
    (A : UniformSupplyPhysicalCyclePieces ω k) :
    ∃ P : UniformSupplyLatticeGraph, ∃ S : EmbeddedJordanCycle P.drawing,
      (∀ e, ω (P.bond e) = true) ∧ S.disk.boundary = ⋃ i, endpointWalkTrace (A.piece i) := by
  classical
  obtain ⟨P,F,hopen,hF,cover⟩ := uniformSupply_realize_open_pieces ω A.joint A.steps A.piece A.all_open
  let jnt (i : Fin k) := (F i).start
  have hJ (i : Fin k) : P.vertex (jnt i) = A.joint i := (hF i).1
  have hEnd (i : Fin k) : (F i).finish = jnt (cycleNext k (by have := A.k_ge_two; omega) i) :=
    P.vertex_injective ((hF i).2.1.trans ((A.finish i).trans (hJ _).symm))
  have hJinj : Function.Injective jnt := fun i j h =>
    A.joint_injective ((hJ i).symm.trans ((congrArg P.vertex h).trans (hJ j)))
  have hFtrace (i : Fin k) : P.drawing.pathImage (F i) = endpointWalkTrace (A.piece i) :=
    (hF i).2.2.1
  have hFinj (i : Fin k) : 0 < (F i).length := by
    by_contra h
    have hz : (F i).length = 0 := by omega
    have he : (F i).start = (F i).finish :=
      congrArg (F i).vertex (Fin.ext (by simpa only [Fin.val_zero,Fin.val_last] using hz.symm))
    have hi := hJinj (he.trans (hEnd i))
    have hv := congrArg Fin.val hi
    change i.val = (i.val+1)%k at hv
    have hk := i.isLt
    have h2 := A.k_ge_two
    by_cases hh : i.val+1 < k
    · rw [Nat.mod_eq_of_lt hh] at hv
      omega
    · have hq : i.val+1 = k := by omega
      rw [hq,Nat.mod_self] at hv
      omega
  have hShared (i j : Fin k) (hne : i ≠ j) (a : Plane)
      (hi : a ∈ P.drawing.pathImage (F i)) (hj : a ∈ P.drawing.pathImage (F j)) :
      ∃ t, a = P.drawing.vertexPoint (jnt t) ∧
        (t = i ∨ t = cycleNext k (by have := A.k_ge_two; omega) i) ∧
        (t = j ∨ t = cycleNext k (by have := A.k_ge_two; omega) j) := by
    rw [hFtrace] at hi hj
    obtain ⟨t,ha,h₁,h₂⟩ := A.only_joint_intersections i j hne a hi hj
    refine ⟨t,?_,h₁,h₂⟩
    change a = latticePoint (P.vertex (jnt t))
    rw [hJ t]
    exact ha
  have hSV (i j : Fin k) (hne : i ≠ j) (v : P.graph.Vertex)
      (hi : v ∈ (F i).vertexSet) (hj : v ∈ (F j).vertexSet) :
      ∃ t, v = jnt t ∧
        (t = i ∨ t = cycleNext k (by have := A.k_ge_two; omega) i) ∧
        (t = j ∨ t = cycleNext k (by have := A.k_ge_two; omega) j) := by
    obtain ⟨t,h,h₁,h₂⟩ := hShared i j hne (P.drawing.vertexPoint v)
      (physicalCycle_vertex_mem _ _ hi) (physicalCycle_vertex_mem _ _ hj)
    exact ⟨t,P.drawing.vertex_injective h,h₁,h₂⟩
  let B : GraphPathCycleFamily P.graph k :=
    { k_ge_two := A.k_ge_two
      joint := jnt
      joint_injective := hJinj
      path := F
      path_positive := hFinj
      path_start := fun _ => rfl
      path_finish := hEnd
      only_endpoint_joints := by
        intro i j hj
        by_cases he : i = j
        · exact Or.inl he.symm
        · obtain ⟨t,ht,h₁,_⟩ := hSV i j he (jnt j) hj ⟨0,rfl⟩
          exact hJinj ht ▸ h₁
      path_intersections := hSV
      path_edges_disjoint := by
        intro i j hne
        apply disjoint_left.mpr
        intro e he hf
        let u : UnitInterval := ⟨1/2,by constructor <;> norm_num⟩
        have hu : u ≠ intervalZero := fun h => by
          have hh : (1:ℝ)/2 = 0 := congrArg Subtype.val h; norm_num at hh
        have hv : u ≠ intervalOne := fun h => by
          have hh : (1:ℝ)/2 = 1 := congrArg Subtype.val h; norm_num at hh
        let a := P.drawing.edgeArc e (mem_univ _) u
        have ha : a ∈ P.drawing.edgeImage e := mem_iUnion.mpr ⟨mem_univ _,⟨u,rfl⟩⟩
        obtain ⟨t,ht,_,_⟩ := hShared i j hne a (physicalCycle_edge_mem _ _ he ha)
          (physicalCycle_edge_mem _ _ hf ha)
        exact P.drawing.arc_avoids_vertices e (mem_univ _) u hu hv (jnt t) ht }
  obtain ⟨S,hs,_,_⟩ := P.cycle_of_pieces B
  refine ⟨P,S,hopen,?_⟩
  rw [hs]
  exact congrArg iUnion (funext hFtrace)

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyPhysicalCyclePieces.exists_physical_cycle
