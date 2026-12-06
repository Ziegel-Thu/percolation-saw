import RepairAnnularSignedTripleOrder
import RepairAnnularCylinderGlue
import RepairDrawnPathArc
import RepairAnnularContactImage

open Set
namespace Q23.Repair.AnnularSlit

private theorem graphPath_edge_ends {G : FiniteMultigraph} (P : GraphPath G) :
    ∀ e ∈ P.edgeSet, G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  rintro _ ⟨i,rfl⟩
  rcases P.incidence i with h|h <;> exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩

private theorem graphPath_edge_incident_internal {G : FiniteMultigraph} (P : GraphPath G)
    (hP : 2 ≤ P.length) (e : G.Edge) (he : e ∈ P.edgeSet) :
    ∃ v ∈ P.vertexSet \ {P.start,P.finish}, G.IncidentAt e v := by
  obtain ⟨i,rfl⟩ := he
  have hInt : ∃ j : Fin (P.length+1), 0 < j.val ∧ j.val < P.length ∧
      (j = i.castSucc ∨ j = i.succ) := by
    by_cases hi : 0 < i.val
    · exact ⟨i.castSucc,hi,i.isLt,Or.inl rfl⟩
    · exact ⟨i.succ,by change 0 < i.val+1; omega,
        by change i.val+1 < P.length; omega,Or.inr rfl⟩
  obtain ⟨j,hj₁,hj₂,hj⟩ := hInt
  refine ⟨P.vertex j,⟨⟨j,rfl⟩,?_⟩,?_⟩
  · rintro (h|h)
    · have he := congrArg Fin.val (P.vertex_injective h)
      change j.val = 0 at he
      omega
    · have he := congrArg Fin.val (P.vertex_injective h)
      change j.val = P.length at he
      omega
  · rcases hj with rfl|rfl
    · exact (P.incidence i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    · exact (P.incidence i).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

/-- Unordered physical input: paths may share starts or finishes but no
distinct path reaches another's graph interior. -/
structure PhysicalAnnulusFamily {G : FiniteMultigraph} (d : LocalDrawing G)
    (O I : JordanDisk) (ι : Type*) where
  path : ι → GraphPath G
  length_ge : ∀ i, 2 ≤ (path i).length
  edges_local : ∀ i, (path i).edgeSet ⊆ d.localEdges
  image_closed : ∀ i, d.pathImage (path i) ⊆ closedAnnulus O I
  source_boundary : ∀ i, d.vertexPoint (path i).start ∈ O.boundary
  target_boundary : ∀ i, d.vertexPoint (path i).finish ∈ I.boundary
  no_internal_meet : ∀ i j, i ≠ j →
    Disjoint ((path i).vertexSet \ {(path i).start,(path i).finish}) (path j).vertexSet

namespace PhysicalAnnulusFamily
variable {G : FiniteMultigraph} {d : LocalDrawing G} {O I : JordanDisk} {ι : Type*}
variable (V : PhysicalAnnulusFamily d O I ι)

theorem path_edges_disjoint (i j : ι) (hne : i ≠ j) :
    Disjoint (V.path i).edgeSet (V.path j).edgeSet := by
  apply disjoint_left.mpr
  intro e heI heJ
  obtain ⟨x,hx,hix⟩ := graphPath_edge_incident_internal (V.path i) (V.length_ge i) e heI
  have hj := graphPath_edge_ends (V.path j) e heJ
  exact disjoint_left.mp (V.no_internal_meet i j hne) hx
    (hix.elim (fun h => h ▸ hj.1) (fun h => h ▸ hj.2))

theorem path_image_inter_subset_ends (i j : ι) (hne : i ≠ j) :
    d.pathImage (V.path i) ∩ d.pathImage (V.path j) ⊆
      {d.vertexPoint (V.path i).start,d.vertexPoint (V.path i).finish} := by
  unfold LocalDrawing.pathImage
  rw [d.graphImage_inter_exact _ _ _ _ (graphPath_edge_ends _) (graphPath_edge_ends _),
    disjoint_iff_inter_eq_empty.mp (V.path_edges_disjoint i j hne)]
  intro z hz
  rcases hz with ⟨x,⟨hi,hj⟩,h⟩|hz
  · by_contra hn
    apply disjoint_left.mp (V.no_internal_meet i j hne) _ hj
    exact ⟨hi,fun hh => hn (hh.elim (fun hh => Or.inl (h.symm.trans (congrArg d.vertexPoint hh)))
      (fun hh => Or.inr (h.symm.trans (congrArg d.vertexPoint hh))))⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp hz
    obtain ⟨h,_⟩ := mem_iUnion.mp he
    exact h.elim

/-- Physical parametrizations with the same genuinely oriented first/last
edge clocks across all entries, enabling cut-off at separated root points. -/
structure Clock where
  F : ∀ i, Path (d.vertexPoint (V.path i).start) (d.vertexPoint (V.path i).finish)
  range_eq : ∀ i, range (F i) = d.pathImage (V.path i)
  first : ∀ (i : ι) (t : UnitInterval) (ht : (t : ℝ) ≤ 1/2),
    F i t = d.orientedEdgeAt ((V.path i).edge ⟨0,by have := V.length_ge i; omega⟩)
      (V.edges_local i ⟨_,rfl⟩) (V.path i).start (drawnFirstClock t ht)
  last : ∀ (i : ι) (t : UnitInterval) (ht : 3/4 ≤ (t : ℝ)),
    F i t = d.orientedEdgeAt ((V.path i).edge ⟨(V.path i).length-1,by have := V.length_ge i; omega⟩)
      (V.edges_local i ⟨_,rfl⟩) (V.path i).finish (drawnLastClock t ht)
  start_only : ∀ i t, F i t = d.vertexPoint (V.path i).start → t = 0
  finish_only : ∀ i t, F i t = d.vertexPoint (V.path i).finish → t = 1

theorem clock_exists : Nonempty (Clock V) := by
  choose F hRange hFirst hLast hStart hFinish using
    fun i => d.drawn_path_end_clocks_strict (V.path i) (V.length_ge i) (V.edges_local i)
  exact ⟨⟨F,hRange,hFirst,hLast,hStart,hFinish⟩⟩

namespace Clock

variable {V : PhysicalAnnulusFamily d O I ι}

theorem point_inside (X : Clock V) (i : ι) (t : UnitInterval) :
    X.F i t ∈ closedAnnulus O I := by
  apply V.image_closed i
  rw [← X.range_eq i]
  exact mem_range_self t

def cylinders (X : Clock V) (C : SignedAnnulusChart O I) (i : ι) : CylinderPath :=
  C.ofPath (X.F i) (X.point_inside i) (V.source_boundary i) (V.target_boundary i)

theorem interior_separated (X : Clock V) (C : SignedAnnulusChart O I)
    (i j : ι) (hij : i ≠ j) :
    (X.cylinders C i).InteriorSeparated (X.cylinders C j) := by
  intro t u ht htu hu huu hAngle hHeight
  have he : X.F i t = X.F j u :=
    C.inj (X.point_inside i t) (X.point_inside j u) (Prod.ext hAngle hHeight)
  have hm : X.F i t ∈ d.pathImage (V.path i) ∩ d.pathImage (V.path j) := by
    rw [← X.range_eq i,← X.range_eq j]
    exact ⟨mem_range_self t,⟨u,he.symm⟩⟩
  have hv := V.path_image_inter_subset_ends i j hij hm
  exact hv.elim (fun h => (ne_of_gt ht) (X.start_only i t h))
    (fun h => (ne_of_lt htu) (X.finish_only i t h))

end Clock

end PhysicalAnnulusFamily
end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.PhysicalAnnulusFamily.path_image_inter_subset_ends
