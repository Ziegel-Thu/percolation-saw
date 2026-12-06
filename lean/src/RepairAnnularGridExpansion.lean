import RepairAnnularGridQuotientDrawing
import RepairAnnularBranchPathLift

open Set
namespace Q23.Repair
namespace GridContactCollapse
open CombingSwitch
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} (X : GridContactCollapse R)

theorem projVertex_eq_iff (v w : G.Vertex) :
    X.projVertex v = X.projVertex w ↔ v = w ∨ ∃ x : Fin a × Fin s,
      v ∈ (R.gridContact x).arc.path.vertexSet ∧ w ∈ (R.gridContact x).arc.path.vertexSet := by
  have h : X.projVertex v = X.projVertex w ↔
      X.map (A.drawing.vertexPoint v) = X.map (A.drawing.vertexPoint w) := by
    constructor
    · intro h
      rw [← X.point_proj v,← X.point_proj w,h]
    · intro h
      apply X.vertexEnum.injective
      apply Subtype.ext
      simpa only [point_proj] using h
  rw [h,X.fiber]
  constructor
  · rintro (he | ⟨x,hv,hw⟩)
    · exact Or.inl (A.drawing.vertex_injective he)
    · exact Or.inr ⟨x,(A.drawing.vertex_mem_pathImage_iff _ _).mp hv,
        (A.drawing.vertex_mem_pathImage_iff _ _).mp hw⟩
  · rintro (rfl | ⟨x,hv,hw⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x,Or.inl ⟨_,hv,rfl⟩,Or.inl ⟨_,hw,rfl⟩⟩

theorem projVertex_surj : Function.Surjective X.projVertex := by
  intro v
  obtain ⟨w,hw⟩ := (X.vertexEnum v).property
  refine ⟨w,X.vertexEnum.injective (Subtype.ext ?_)⟩
  rw [X.point_proj]
  exact hw

def representative (v : X.graph.Vertex) : G.Vertex := Classical.choose (X.projVertex_surj v)

theorem proj_representative (v : X.graph.Vertex) : X.projVertex (X.representative v) = v :=
  Classical.choose_spec (X.projVertex_surj v)

private def zeroPath (v : G.Vertex) : GraphPath G :=
  ⟨0,fun _ => v,Fin.elim0,fun i j _ => @Subsingleton.elim (Fin 1) inferInstance i j,fun i => i.elim0⟩

private theorem zeroPath_vertices (v : G.Vertex) :
    (zeroPath v).vertexSet = {v} := by
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    exact mem_singleton _
  · intro hw
    exact ⟨0,(Set.mem_singleton_iff.mp hw).symm⟩

def branch (v : X.graph.Vertex) : GraphPath G := by
  classical
  exact if h : ∃ x : Fin a × Fin s, X.representative v ∈ (R.gridContact x).arc.path.vertexSet
    then (R.gridContact (Classical.choose h)).arc.path else zeroPath (X.representative v)

theorem branch_mem_iff (v : X.graph.Vertex) (w : G.Vertex) :
    w ∈ (X.branch v).vertexSet ↔ X.projVertex w = v := by
  classical
  unfold branch
  split_ifs with h
  · have hr := Classical.choose_spec h
    constructor
    · intro hw
      exact ((X.projVertex_eq_iff _ _).mpr (Or.inr ⟨_,hw,hr⟩)).trans (X.proj_representative v)
    · intro he
      rcases (X.projVertex_eq_iff w (X.representative v)).mp
          (he.trans (X.proj_representative v).symm) with e | ⟨x,hw,hx⟩
      · exact e.symm ▸ hr
      · have hx' : x = Classical.choose h := by
          by_contra hne
          exact Set.disjoint_left.mp (AnnularPhysicalContact.disjoint _
            (R.gridContact x) (R.gridContact (Classical.choose h)) hne) hx hr
        exact hx' ▸ hw
  · rw [zeroPath_vertices,Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact X.proj_representative v
    · intro he
      rcases (X.projVertex_eq_iff w (X.representative v)).mp
          (he.trans (X.proj_representative v).symm) with e | ⟨x,_,hx⟩
      · exact e
      · exact (h ⟨x,hx⟩).elim

theorem branch_edges (v : X.graph.Vertex) :
    (X.branch v).edgeSet ⊆ ⋃ x : Fin a × Fin s, (R.gridContact x).arc.path.edgeSet := by
  classical
  unfold branch
  split_ifs with h
  · exact fun _ he => mem_iUnion.mpr ⟨Classical.choose h,he⟩
  · rintro _ ⟨i,_⟩
    exact Fin.elim0 i

private theorem circle_next_ne (C : GraphCycle G) (i : Fin C.length) :
    cycleNext C.length (by have := C.length_ge_two; omega) i ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  change (i.val+1)%C.length = i.val at hh
  have hi := i.isLt
  have hL := C.length_ge_two
  by_cases hh' : i.val+1 < C.length
  · rw [Nat.mod_eq_of_lt hh'] at hh; omega
  · rw [show i.val+1 = C.length by omega,Nat.mod_self] at hh; omega

theorem origEdge_no_loop (e : X.graph.Edge) : G.src (X.origEdge e) ≠ G.dst (X.origEdge e) := by
  have h := (X.origEdge_kept e).2.2
  rcases h with h | h
  · obtain ⟨r,⟨i,hi⟩⟩ := mem_iUnion.mp h
    rw [← hi]
    intro he
    rcases (R.circle r).cycle.incidence i with h | h
    · exact circle_next_ne _ i ((R.circle r).cycle.vertex_injective (h.1.symm.trans (he.trans h.2))).symm
    · exact circle_next_ne _ i ((R.circle r).cycle.vertex_injective (h.1.symm.trans (he.trans h.2)))
  · obtain ⟨t,⟨i,hi⟩⟩ := mem_iUnion.mp h
    rw [← hi]
    intro he
    rcases (R.rail t).incidence i with h | h
    · have he' := (R.rail t).vertex_injective (h.1.symm.trans (he.trans h.2))
      have := congrArg Fin.val he'; simp at this
    · have he' := (R.rail t).vertex_injective (h.1.symm.trans (he.trans h.2))
      have := congrArg Fin.val he'; simp at this

def route (e : X.graph.Edge) : GraphPath G where
  length := 1
  vertex i := if i.val = 0 then G.src (X.origEdge e) else G.dst (X.origEdge e)
  edge _ := X.origEdge e
  vertex_injective := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    by_cases h₀ : i.val = 0 <;> by_cases h₁ : j.val = 0 <;>
      simp only [h₀,h₁,if_true,if_false] at he
    · apply Fin.ext; omega
    · exact (X.origEdge_no_loop e he).elim
    · exact (X.origEdge_no_loop e he.symm).elim
    · apply Fin.ext; omega
  incidence := by intro i; exact Or.inl ⟨by simp,by simp⟩

/-- Exact physical expansion of the constructed quotient: contact fibers
are branch paths and every strict surviving edge is its original singleton
route. -/
def expansion : PathExpansion G X.graph where
  branchPath := X.branch
  branch_disjoint := by
    intro i j hij
    exact Set.disjoint_left.mpr fun h hi hj =>
      hij (((X.branch_mem_iff i h).mp hi).symm.trans ((X.branch_mem_iff j h).mp hj))
  route := X.route
  route_positive := fun _ => Nat.zero_lt_succ 0
  route_incidence := by
    intro e
    exact Or.inl ⟨(X.branch_mem_iff _ _).mpr (by simp [route,GraphPath.start,graph,origEdge]),
      (X.branch_mem_iff _ _).mpr (by simp [route,GraphPath.finish,graph,origEdge])⟩
  route_inner_avoids_branches := fun e j h1 h2 => by change j.val < 1 at h2; omega
  route_inner_avoids_routes := fun f g _ j h1 h2 => by change j.val < 1 at h2; omega
  route_edge_disjoint := by
    intro f g hfg
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    exact hfg (X.origEdge_injective h.symm)
  branch_route_edge_disjoint := by
    intro v f
    apply Set.disjoint_left.mpr
    rintro _ h ⟨j,rfl⟩
    obtain ⟨x,hx⟩ := mem_iUnion.mp (X.branch_edges v h)
    exact (X.origEdge_kept f).2.1 x hx

#print axioms GridContactCollapse.expansion
end
end GridContactCollapse
end Q23.Repair
