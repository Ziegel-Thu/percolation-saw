import RepairAnnularPairingSeams
import RepairAnnularStrictLinkage

open Set
namespace Q23.Repair.GridContactCollapse
open CombingSwitch
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} (X : GridContactCollapse R)

theorem expansion_vertex_projects (Q : GraphPath X.graph) {w : G.Vertex}
    (h : w ∈ X.expansion.pathVertices Q) : X.projVertex w ∈ Q.vertexSet := by
  rcases h with h | h
  · obtain ⟨v,hv⟩ := mem_iUnion.mp h
    obtain ⟨hQ,hw⟩ := mem_iUnion.mp hv
    exact ((X.branch_mem_iff v w).mp hw).symm ▸ hQ
  · obtain ⟨e,he⟩ := mem_iUnion.mp h
    obtain ⟨hQ,⟨i,hi⟩⟩ := mem_iUnion.mp he
    obtain ⟨j,rfl⟩ := hQ
    have eq (v : X.graph.Vertex) : v = X.graph.src (Q.edge j) ∨ v = X.graph.dst (Q.edge j) →
        v ∈ Q.vertexSet := by
      rintro (rfl | rfl) <;> rcases Q.incidence j with h | h
      · exact ⟨_,h.1.symm⟩
      · exact ⟨_,h.1.symm⟩
      · exact ⟨_,h.2.symm⟩
      · exact ⟨_,h.2.symm⟩
    apply eq
    subst w
    change X.projVertex (if i.val = 0 then G.src (X.origEdge (Q.edge j))
      else G.dst (X.origEdge (Q.edge j))) = X.projVertex (G.src (X.origEdge (Q.edge j))) ∨
      X.projVertex (if i.val = 0 then G.src (X.origEdge (Q.edge j))
        else G.dst (X.origEdge (Q.edge j))) = X.projVertex (G.dst (X.origEdge (Q.edge j)))
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- The collapse is injective on the preimage of either boundary of the
original band (and fixes every such boundary point). -/
theorem proj_boundary_injective {v w : G.Vertex}
    (hv : A.drawing.vertexPoint v ∉ A.openRegion)
    (h : X.projVertex v = X.projVertex w) : v = w := by
  rcases (X.projVertex_eq_iff _ _).mp h with h | ⟨x,hv',hw'⟩
  · exact h
  · have hV : A.drawing.vertexPoint v ∈ R.gridContactImage x := Or.inl ⟨_,hv',rfl⟩
    have hW : A.drawing.vertexPoint w ∈ R.gridContactImage x := Or.inl ⟨_,hw',rfl⟩
    by_cases hs : (R.gridContactImage x).Subsingleton
    · exact A.drawing.vertex_injective (hs hV hW)
    · exact (hv (R.nontrivialGridContact_strict x hs hV)).elim

theorem expansion_vertices_boundary {r : Fin a} (J : X.QuotientRow r)
    (hboundary : ∀ v ∈ (R.circle r).cycle.vertexSet, A.drawing.vertexPoint v ∉ A.openRegion)
    (Q : GraphPath X.graph) {w : G.Vertex}
    (hQ : Q.vertexSet ∩ J.row.cycle.vertexSet ⊆ {X.projVertex w}) :
    X.expansion.pathVertices Q ∩ (R.circle r).cycle.vertexSet ⊆ {w} := by
  rintro v ⟨hv,hv'⟩
  have hz : X.projVertex v ∈ J.row.cycle.vertexSet := J.vertices.symm ▸ ⟨v,hv',rfl⟩
  exact Set.mem_singleton_iff.mpr (X.proj_boundary_injective (hboundary v hv')
    (Set.mem_singleton_iff.mp (hQ ⟨X.expansion_vertex_projects Q hv,hz⟩)))

#print axioms expansion_vertex_projects
#print axioms expansion_vertices_boundary
end Q23.Repair.GridContactCollapse

namespace Q23.Repair
open CombingSwitch AnnularSlit

private theorem outerBoundary_closed (D : JordanDisk) {z : Plane} (h : z ∈ D.boundary) :
    z ∈ D.closedDisk := by rw [D.boundary_eq_closed_sdiff_open] at h; exact h.1

private theorem outerBoundary_not_open (D : JordanDisk) {z : Plane} (h : z ∈ D.boundary) :
    z ∉ D.openDisk := by rw [D.boundary_eq_closed_sdiff_open] at h; exact h.2

private theorem boundary_of_equal_closed {D J : JordanDisk} (h : D.closedDisk = J.closedDisk) :
    D.boundary = J.boundary := by
  rw [D.boundary_eq_frontier,J.boundary_eq_frontier,← D.interior_closedDisk_eq_openDisk,
    ← J.interior_closedDisk_eq_openDisk,h]

private theorem path_disjoint_from_boundary_edges {G : FiniteMultigraph} (P : GraphPath G)
    (C : GraphCycle G) (u : G.Vertex) (h : P.vertexSet ∩ C.vertexSet ⊆ {u}) :
    Disjoint P.edgeSet C.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e he hc
  obtain ⟨i,rfl⟩ := he
  have hend : G.src (P.edge i) ∈ C.vertexSet ∧ G.dst (P.edge i) ∈ C.vertexSet := by
    obtain ⟨j,hj⟩ := hc
    rw [← hj]
    rcases C.incidence j with h | h <;> exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
  have h0 : P.vertex i.castSucc ∈ C.vertexSet := by
    rcases P.incidence i with h | h
    · exact h.1 ▸ hend.1
    · exact h.2 ▸ hend.2
  have h1 : P.vertex i.succ ∈ C.vertexSet := by
    rcases P.incidence i with h | h
    · exact h.2 ▸ hend.2
    · exact h.1 ▸ hend.1
  have h0' := Set.mem_singleton_iff.mp (h ⟨⟨i.castSucc,rfl⟩,h0⟩)
  have h1' := Set.mem_singleton_iff.mp (h ⟨⟨i.succ,rfl⟩,h1⟩)
  have hi := congrArg Fin.val (P.vertex_injective (h0'.trans h1'.symm))
  simp at hi

private theorem path_open_from_boundary_vertices {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    (P : GraphPath G) (C₀ C₁ : EmbeddedJordanCycle A.drawing)
    (h₀ : C₀.disk.boundary = A.outer.boundary)
    (h₁ : C₁.disk.boundary = A.inner.boundary)
    (hV₀ : P.vertexSet ∩ C₀.cycle.vertexSet ⊆ {P.start})
    (hV₁ : P.vertexSet ∩ C₁.cycle.vertexSet ⊆ {P.finish})
    (hP : A.drawing.pathImage P ⊆ A.closedRegion) :
    A.drawing.pathInterior P ⊆ A.openRegion := by
  have bound (C : EmbeddedJordanCycle A.drawing) (u : G.Vertex)
      (h : P.vertexSet ∩ C.cycle.vertexSet ⊆ {u}) :
      A.drawing.pathImage P ∩ C.disk.boundary ⊆ {A.drawing.vertexPoint u} := by
    rw [← C.image_eq_boundary,drawing_path_cycle_inter_of_edge_disjoint _ _ _
      (path_disjoint_from_boundary_edges P C.cycle u h),← Set.image_singleton]
    exact image_mono h
  intro z hz
  have hc := hP hz.1
  constructor
  · by_contra h
    have hb : z ∈ C₀.disk.boundary := by
      rw [h₀,A.outer.boundary_eq_closed_sdiff_open]
      exact ⟨hc.1,h⟩
    exact hz.2 (Or.inl (Set.mem_singleton_iff.mp (bound C₀ _ hV₀ ⟨hz.1,hb⟩)))
  · intro h
    have hb : z ∈ C₁.disk.boundary := by
      rw [h₁,A.inner.boundary_eq_closed_sdiff_open]
      exact ⟨h,hc.2⟩
    exact hz.2 (Or.inr (Set.mem_singleton_iff.mp (bound C₁ _ hV₁ ⟨hz.1,hb⟩)))

noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {m n : ℕ}
variable (R : RailedAnnulus A (2*n+2) (2*n+2))

/-- Contract all intermediate contact paths, choose a strict interior
crop with two spare rows, and lift the paired paths back to the original
drawing with strict interior and literal original endpoints. -/
theorem RailedAnnulus.contracted_strict_prescribed_linkage (hm : m+1 ≤ n) :
    ∃ (X : GridContactCollapse R) (e : Fin (2*n+2) ≃ Fin (2*n+2))
      (C : AnnularPointGrid X.graph n),
      Nonempty (AnnularGridCoordinates C) ∧
      (∀ r, (C.row r).vertexSet = X.projVertex '' (R.circle r).cycle.vertexSet) ∧
      (∀ r t, C.point r t = X.contactVertex r (e t)) ∧
      ∀ (x y : Fin (m+1) ↪ Fin (2*n+2)),
        StrictMono (fun i : Fin m => cycleForwardDistance (2*n+2) (x 0) (x i.succ)) →
        StrictMono (fun i : Fin m => cycleForwardDistance (2*n+2) (y 0) (y i.succ)) →
        ∃ P : Fin (m+1) → GraphPath G,
          (∀ i, (P i).start = (R.rail (e (x i))).start ∧
            (P i).finish = (R.rail (e (y i))).finish ∧
            (P i).edgeSet ⊆ GridContactCollapse.strictOriginalEdges R ∧
            A.drawing.pathInterior (P i) ⊆ A.openRegion) ∧
          (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  obtain ⟨X⟩ := R.gridContactCollapse_exists
  obtain ⟨B,J,P,hJ,hP,hB⟩ := X.exists_quotient_band (by omega)
  have H : AnnularPointContact B := ⟨fun r t => by rw [hB r t]; exact subsingleton_singleton⟩
  obtain ⟨e,C,⟨D⟩,hCV,_,hCR,_,_⟩ := actual_point_contact_coherent_grid H
  have hVertex (r : Fin (2*n+2)) :
      (C.row r).vertexSet = X.projVertex '' (R.circle r).cycle.vertexSet := by
    rw [hCV,hJ,(J r).vertices]
  have hPoint (r t : Fin (2*n+2)) : C.point r t = X.contactVertex r (e t) := by
    have hw : C.point r t ∈ ((B.circle r).cycle).vertexSet ∩ (B.rail (e t)).vertexSet := by
      constructor
      · rw [← hCV]
        exact C.point_row r t
      · rw [← hCR t]
        exact C.point_rail r t
    rw [hJ,hP,X.quotient_contact_graph (J r) (P (e t))] at hw
    exact Set.mem_singleton_iff.mp hw
  refine ⟨X,e,C,⟨D⟩,hVertex,hPoint,?_⟩
  intro x y hx hy
  obtain ⟨Q,hQ,hd⟩ := coherent_grid_strict_prescribed_linkage D hm x y hx hy
  let u := fun i => (R.rail (e (x i))).start
  let v := fun i => (R.rail (e (y i))).finish
  have hu (i : Fin (m+1)) : X.projVertex (u i) = (Q i).start := by
    rw [(hQ i).1,hCR,hP,(P _).starts]
  have hv (i : Fin (m+1)) : X.projVertex (v i) = (Q i).finish := by
    rw [(hQ i).2.1,hCR,hP,(P _).finishes]
  choose L hLs hLt hLe hLv using fun i => X.expansion.simple_path_lift (Q i)
    ((X.branch_mem_iff _ _).mpr (hu i)) ((X.branch_mem_iff _ _).mpr (hv i))
  let last : Fin (2*n+2) := Fin.last (2*n+1)
  have houter := boundary_of_equal_closed (R.outer_boundary 0 rfl)
  have hinner := boundary_of_equal_closed (R.inner_boundary last rfl)
  refine ⟨L,?_,fun i j hn => (X.expansion.pathSupports_disjoint (hd i j hn)).mono (hLv i) (hLv j)⟩
  intro i
  have hEdge : (L i).edgeSet ⊆ GridContactCollapse.strictOriginalEdges R := by
    intro f hf
    rcases hLe i hf with h | h
    · obtain ⟨z,hz⟩ := mem_iUnion.mp h
      obtain ⟨_,hz⟩ := mem_iUnion.mp hz
      obtain ⟨x,hx⟩ := mem_iUnion.mp (X.branch_edges z hz)
      exact Or.inr (mem_iUnion.mpr ⟨x.2,(R.gridContact x).arc.edge_subset hx⟩)
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      obtain ⟨_,i,rfl⟩ := mem_iUnion.mp he
      exact (X.origEdge_kept e).2.2
  have hL0 : (L i).vertexSet ∩ (R.circle 0).cycle.vertexSet ⊆ {(L i).start} := by
    rw [hLs i]
    refine (inter_subset_inter (hLv i) subset_rfl).trans (X.expansion_vertices_boundary (J 0) ?_ (Q i) ?_)
    · intro w hw hb
      have hh := ((R.circle 0).mem_boundary_iff_vertex _).mpr hw
      rw [houter] at hh
      exact outerBoundary_not_open A.outer hh hb.1
    · rw [hu]
      rw [← hJ,← hCV]
      exact (hQ i).2.2.2.1
  have hL1 : (L i).vertexSet ∩ (R.circle last).cycle.vertexSet ⊆ {(L i).finish} := by
    rw [hLt i]
    refine (inter_subset_inter (hLv i) subset_rfl).trans (X.expansion_vertices_boundary (J last) ?_ (Q i) ?_)
    · intro w hw hb
      have hh := ((R.circle last).mem_boundary_iff_vertex _).mpr hw
      rw [hinner] at hh
      exact hb.2 (outerBoundary_closed A.inner hh)
    · rw [hv]
      rw [← hJ,← hCV]
      exact (hQ i).2.2.2.2
  have hpos : 0 < (L i).length := by
    by_contra! h
    have he : (L i).start = (L i).finish := congrArg (L i).vertex
      (Fin.ext (by simpa using (Nat.eq_zero_of_le_zero h).symm))
    have ho := R.start_on_outer (e (x i))
    have hi := R.finish_on_inner (e (y i))
    change A.drawing.vertexPoint (u i) ∈ A.outer.boundary at ho
    change A.drawing.vertexPoint (v i) ∈ A.inner.boundary at hi
    rw [← hLs i,he,hLt i] at ho
    exact outerBoundary_not_open A.outer ho (A.inner_inside (outerBoundary_closed A.inner hi))
  exact ⟨hLs i,hLt i,hEdge,path_open_from_boundary_vertices (L i) _ _ houter hinner hL0 hL1
    (GridContactCollapse.strictOriginal_path_image_subset R (L i) hpos hEdge)⟩

#print axioms RailedAnnulus.contracted_strict_prescribed_linkage
end
end Q23.Repair

