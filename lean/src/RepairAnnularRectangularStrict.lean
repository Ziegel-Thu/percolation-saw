import RepairAnnularRectangularPoint

open Set
namespace Q23.Repair
open CombingSwitch AnnularSlit
noncomputable section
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

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {m n : ℕ}
variable (R : RailedAnnulus A (2*n+4) (2*n+2))

/-- The full rectangular strict pairing theorem uses 2n+4 actual rows and
only 2n+2 actual rails. No dummy rail or boundary contact hypothesis beyond
RailedAnnulus is introduced. -/
theorem RailedAnnulus.contracted_rectangular_strict_linkage (hm : m ≤ n) :
    ∃ e : Fin (2*n+2) ≃ Fin (2*n+2),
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
  have hBp (r : Fin (2*n+4)) (t : Fin (2*n+2)) :
      (X.annulus.drawing.cycleImage (B.circle r).cycle ∩
        X.annulus.drawing.pathImage (B.rail t)).Subsingleton := by
    rw [hB r t]
    exact subsingleton_singleton
  obtain ⟨e,hLink⟩ := rectangular_point_strict_linkage (B.toPointRailed hBp) hm hBp
  refine ⟨e,?_⟩
  intro x y hx hy
  obtain ⟨Q,hQ,hd⟩ := hLink x y hx hy
  let u := fun i => (R.rail (e (x i))).start
  let v := fun i => (R.rail (e (y i))).finish
  have hU (i : Fin (m+1)) : (Q i).start = X.projVertex (u i) := by
    exact (hQ i).1.trans ((congrArg GraphPath.start (hP (e (x i)))).trans (P _).starts)
  have hV (i : Fin (m+1)) : (Q i).finish = X.projVertex (v i) := by
    exact (hQ i).2.1.trans ((congrArg GraphPath.finish (hP (e (y i)))).trans (P _).finishes)
  choose L hLs hLt hLe hLv using fun i => X.expansion.simple_path_lift (Q i)
    ((X.branch_mem_iff _ _).mpr (hU i).symm) ((X.branch_mem_iff _ _).mpr (hV i).symm)
  let last : Fin (2*n+4) := Fin.last (2*n+3)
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
  have outer_bound (w : G.Vertex) (hw : w ∈ (R.circle 0).cycle.vertexSet) :
      A.drawing.vertexPoint w ∈ A.outer.boundary := by
    rw [← houter]
    exact ((R.circle 0).mem_boundary_iff_vertex _).mpr hw
  have inner_bound (w : G.Vertex) (hw : w ∈ (R.circle last).cycle.vertexSet) :
      A.drawing.vertexPoint w ∈ A.inner.boundary := by
    rw [← hinner]
    exact ((R.circle last).mem_boundary_iff_vertex _).mpr hw
  have hL0 : (L i).vertexSet ∩ (R.circle 0).cycle.vertexSet ⊆ {(L i).start} := by
    rintro w ⟨hw,hw'⟩
    have hb := outer_bound w hw'
    have hn : A.drawing.vertexPoint w ∉ A.openRegion := fun h => outerBoundary_not_open _ hb h.1
    have hv' := X.expansion_vertex_projects (Q i) (hLv i hw)
    have hz : X.drawing.vertexPoint (X.projVertex w) ∈ A.outer.boundary := by
      rwa [X.quotient_point,X.fixed _ hn]
    have hne : X.projVertex w = (Q i).start := by
      by_contra hno
      have hno' : X.projVertex w ≠ (Q i).finish := by
        intro h
        have hi := B.finish_on_inner (e (y i))
        rw [hP,(P _).finishes] at hi
        change X.drawing.vertexPoint (X.projVertex (v i)) ∈ A.inner.boundary at hi
        rw [← hV i,← h] at hi
        exact outerBoundary_not_open _ hz (A.inner_inside (outerBoundary_closed _ hi))
      have hin := (hQ i).2.2.2 (show X.drawing.vertexPoint (X.projVertex w) ∈
          X.annulus.drawing.pathInterior (Q i) from ⟨Or.inl ⟨_,hv',rfl⟩,
          fun h => h.elim (fun h => hno (X.drawing.vertex_injective h))
            (fun h => hno' (X.drawing.vertex_injective h))⟩)
      exact outerBoundary_not_open _ hz hin.1
    exact Set.mem_singleton_iff.mpr
      ((X.proj_boundary_injective hn (hne.trans (hU i))).trans (hLs i).symm)
  have hL1 : (L i).vertexSet ∩ (R.circle last).cycle.vertexSet ⊆ {(L i).finish} := by
    rintro w ⟨hw,hw'⟩
    have hb := inner_bound w hw'
    have hn : A.drawing.vertexPoint w ∉ A.openRegion := fun h => h.2 (outerBoundary_closed _ hb)
    have hv' := X.expansion_vertex_projects (Q i) (hLv i hw)
    have hz : X.drawing.vertexPoint (X.projVertex w) ∈ A.inner.boundary := by
      rwa [X.quotient_point,X.fixed _ hn]
    have hne : X.projVertex w = (Q i).finish := by
      by_contra hno
      have hno' : X.projVertex w ≠ (Q i).start := by
        intro h
        have ho := B.start_on_outer (e (x i))
        rw [hP,(P _).starts] at ho
        change X.drawing.vertexPoint (X.projVertex (u i)) ∈ A.outer.boundary at ho
        rw [← hU i,← h] at ho
        exact outerBoundary_not_open _ ho (A.inner_inside (outerBoundary_closed _ hz))
      have hin := (hQ i).2.2.2 (show X.drawing.vertexPoint (X.projVertex w) ∈
          X.annulus.drawing.pathInterior (Q i) from ⟨Or.inl ⟨_,hv',rfl⟩,
          fun h => h.elim (fun h => hno' (X.drawing.vertex_injective h))
            (fun h => hno (X.drawing.vertex_injective h))⟩)
      exact hin.2 (outerBoundary_closed _ hz)
    exact Set.mem_singleton_iff.mpr
      ((X.proj_boundary_injective hn (hne.trans (hV i))).trans (hLt i).symm)
  have hpos : 0 < (L i).length := by
    by_contra! h
    have he : (L i).start = (L i).finish := congrArg (L i).vertex
      (Fin.ext (by simpa using (Nat.eq_zero_of_le_zero h).symm))
    have ho : A.drawing.vertexPoint (u i) ∈ A.outer.boundary := R.start_on_outer (e (x i))
    have hi : A.drawing.vertexPoint (v i) ∈ A.inner.boundary := R.finish_on_inner (e (y i))
    rw [← hLs i,he,hLt i] at ho
    exact outerBoundary_not_open A.outer ho (A.inner_inside (outerBoundary_closed A.inner hi))
  exact ⟨hLs i,hLt i,hEdge,path_open_from_boundary_vertices (L i) _ _ houter hinner hL0 hL1
    (GridContactCollapse.strictOriginal_path_image_subset R (L i) hpos hEdge)⟩

#print axioms RailedAnnulus.contracted_rectangular_strict_linkage
end
end Q23.Repair
