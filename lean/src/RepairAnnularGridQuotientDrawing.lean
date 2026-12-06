import RepairAnnularGridContactCollapse
import RepairDrawingPathInclusion

open Set
namespace Q23.Repair
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s}

/-- Data obtained by actually collapsing the full family of original grid
contacts. -/
structure GridContactCollapse (R : RailedAnnulus A a s) where
  map : Plane → Plane
  continuous : Continuous map
  proper : IsProperMap map
  onto : Function.Surjective map
  fixed : ∀ z ∉ A.openRegion, map z = z
  fiber : ∀ z w, map z = map w ↔ z = w ∨ ∃ x : Fin a × Fin s,
    z ∈ R.gridContactImage x ∧ w ∈ R.gridContactImage x

theorem RailedAnnulus.gridContactCollapse_exists (R : RailedAnnulus A a s) :
    Nonempty (GridContactCollapse R) := by
  obtain ⟨f,hf,hp,hs,hfix,hfib⟩ := R.exists_gridContactCollapse
  exact ⟨⟨f,hf,hp,hs,hfix,hfib⟩⟩

namespace GridContactCollapse
variable (X : GridContactCollapse R)

local instance : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

def vertexSet : Set Plane := range (X.map ∘ A.drawing.vertexPoint)

local instance : Fintype X.vertexSet := (finite_range _).fintype

def vertexEnum : Fin (Fintype.card X.vertexSet) ≃ X.vertexSet :=
  (Fintype.equivFin _).symm

def projVertex (v : G.Vertex) : Fin (Fintype.card X.vertexSet) :=
  X.vertexEnum.symm ⟨X.map (A.drawing.vertexPoint v),⟨v,rfl⟩⟩

def strictOriginalEdges (R : RailedAnnulus A a s) : Set G.Edge :=
  (⋃ r, (R.circle r).cycle.edgeSet) ∪ ⋃ t, (R.rail t).edgeSet

def keptEdge (_X : GridContactCollapse R) (e : G.Edge) : Prop :=
  e ∈ A.drawing.localEdges ∧
    (∀ x, e ∉ (R.gridContact x).arc.path.edgeSet) ∧ e ∈ strictOriginalEdges R

def edgeSet : Set G.Edge := {e | X.keptEdge e}

local instance : Fintype X.edgeSet := (Set.toFinite _).fintype

def edgeEnum : Fin (Fintype.card X.edgeSet) ≃ X.edgeSet :=
  (Fintype.equivFin _).symm

def graph : FiniteMultigraph where
  vertexCount := Fintype.card X.vertexSet
  edgeCount := Fintype.card X.edgeSet
  src := fun e => X.projVertex (G.src (X.edgeEnum e).val)
  dst := fun e => X.projVertex (G.dst (X.edgeEnum e).val)

def origEdge (e : X.graph.Edge) : G.Edge := (X.edgeEnum e).val

theorem origEdge_injective : Function.Injective X.origEdge :=
  fun _ _ h => X.edgeEnum.injective (Subtype.ext h)

theorem origEdge_kept (e : X.graph.Edge) : X.keptEdge (X.origEdge e) :=
  (X.edgeEnum e).property

theorem point_proj (v : G.Vertex) :
    (X.vertexEnum (X.projVertex v)).val = X.map (A.drawing.vertexPoint v) := by
  simp [projVertex]

private theorem edge_branch_endpoint (e : X.graph.Edge) (u : UnitInterval)
    (x : Fin a × Fin s)
    (h : A.drawing.edgeArc (X.origEdge e) (X.origEdge_kept e).1 u ∈ R.gridContactImage x) :
    u = intervalZero ∨ u = intervalOne := by
  change _ ∈ A.drawing.pathImage (R.gridContact x).arc.path at h
  rcases h with ⟨v,_,hv⟩ | hz
  · by_contra! hne
    exact A.drawing.arc_avoids_vertices _ _ _ hne.1 hne.2 v hv.symm
  · obtain ⟨f,hf⟩ := mem_iUnion.mp hz
    obtain ⟨hf,hz⟩ := mem_iUnion.mp hf
    obtain ⟨hl,hz⟩ := mem_iUnion.mp hz
    obtain ⟨v,hv⟩ := hz
    have hne : X.origEdge e ≠ f := fun h => (X.origEdge_kept e).2.1 x (h.symm ▸ hf)
    exact (A.drawing.arcs_intersect_at_ends _ _ _ hl hne u v hv.symm).1

/-- Keep each noncontracted edge as a separate original edge and draw it
by its actual collapsed image. No loops are falsely identified as edges
of a contact. -/
def drawing : LocalDrawing X.graph where
  vertexPoint := fun v => (X.vertexEnum v).val
  vertex_injective := fun _ _ h => X.vertexEnum.injective (Subtype.ext h)
  localEdges := univ
  edgeArc := fun e _ => X.map ∘ A.drawing.edgeArc (X.origEdge e) (X.origEdge_kept e).1
  arc_continuous := fun e _ => X.continuous.comp (A.drawing.arc_continuous _ _)
  arc_start := by
    intro e _
    change X.map (A.drawing.edgeArc _ _ _) = (X.vertexEnum (X.projVertex (G.src (X.origEdge e)))).val
    rw [X.point_proj,A.drawing.arc_start]
  arc_end := by
    intro e _
    change X.map (A.drawing.edgeArc _ _ _) = (X.vertexEnum (X.projVertex (G.dst (X.origEdge e)))).val
    rw [X.point_proj,A.drawing.arc_end]
  arc_simple := by
    intro e _ t u h
    rcases (X.fiber _ _).mp h with he | ⟨x,ht,hu⟩
    · rcases A.drawing.arc_simple _ _ _ _ he with he | ⟨hends,hs⟩
      · exact Or.inl he
      · exact Or.inr ⟨hends,congrArg X.projVertex hs⟩
    · rcases X.edge_branch_endpoint e t x ht with rfl | rfl <;>
        rcases X.edge_branch_endpoint e u x hu with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨Or.inl ⟨rfl,rfl⟩, X.vertexEnum.injective (Subtype.ext ?_)⟩
        change (X.vertexEnum (X.projVertex (G.src (X.origEdge e)))).val =
          (X.vertexEnum (X.projVertex (G.dst (X.origEdge e)))).val
        rw [X.point_proj,X.point_proj]
        exact (congrArg X.map (A.drawing.arc_start _ _).symm).trans
          (h.trans (congrArg X.map (A.drawing.arc_end _ _)))
      · refine Or.inr ⟨Or.inr ⟨rfl,rfl⟩, X.vertexEnum.injective (Subtype.ext ?_)⟩
        change (X.vertexEnum (X.projVertex (G.src (X.origEdge e)))).val =
          (X.vertexEnum (X.projVertex (G.dst (X.origEdge e)))).val
        rw [X.point_proj,X.point_proj]
        exact (congrArg X.map (A.drawing.arc_start _ _).symm).trans
          (h.symm.trans (congrArg X.map (A.drawing.arc_end _ _)))
      · exact Or.inl rfl
  arc_avoids_vertices := by
    intro e _ t h0 h1 v h
    obtain ⟨w,hw⟩ := (X.vertexEnum v).property
    rcases (X.fiber _ _).mp (h.trans hw.symm) with he | ⟨x,ht,_⟩
    · exact A.drawing.arc_avoids_vertices _ _ _ h0 h1 w he
    · exact (X.edge_branch_endpoint e t x ht).elim h0 h1
  arcs_intersect_at_ends := by
    intro e f _ _ hne t u h
    rcases (X.fiber _ _).mp h with he | ⟨x,ht,hu⟩
    · exact A.drawing.arcs_intersect_at_ends _ _ _ _ (X.origEdge_injective.ne hne) _ _ he
    · exact ⟨X.edge_branch_endpoint e t x ht,X.edge_branch_endpoint f u x hu⟩

theorem map_closedRegion {z : Plane} (hz : z ∈ A.closedRegion) :
    X.map z ∈ A.closedRegion := by
  by_contra h
  have hs : X.map z ∉ A.openRegion := by
    intro h'
    have ho : A.outer.openDisk ⊆ A.outer.closedDisk := by
      rw [← A.outer.interior_closedDisk_eq_openDisk]; exact interior_subset
    have hi : A.inner.openDisk ⊆ A.inner.closedDisk := by
      rw [← A.inner.interior_closedDisk_eq_openDisk]; exact interior_subset
    exact h ⟨ho h'.1,fun hm => h'.2 (hi hm)⟩
  rcases (X.fiber z (X.map z)).mp (X.fixed _ hs).symm with he | ⟨x,_,hx⟩
  · exact h (he ▸ hz)
  · rw [R.gridContactImage_exact] at hx
    exact h (R.rail_in_annulus x.2 hx.1)

/-- The actual inherited local annular embedding is unchanged at both
boundary Jordan disks. -/
def annulus : LocalAnnulusEmbedding X.graph where
  outer := A.outer
  inner := A.inner
  inner_inside := A.inner_inside
  drawing := X.drawing
  edges_in_annulus := by
    intro e _ z hz
    obtain ⟨h,u,rfl⟩ := mem_iUnion.mp hz
    exact X.map_closedRegion (A.edges_in_annulus _ (X.origEdge_kept e).1
      (mem_iUnion.mpr ⟨(X.origEdge_kept e).1,⟨u,rfl⟩⟩))
  interior_complete := fun _ _ _ _ => mem_univ _

#print axioms GridContactCollapse.annulus
#print axioms GridContactCollapse.drawing
end GridContactCollapse
end
end Q23.Repair
