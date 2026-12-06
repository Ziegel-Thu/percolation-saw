import RepairCombingCutSimpleSection

open Set
namespace Q23.Repair

/-- A cyclic family of locally drawn physical sides comes with its actual
Jordan contour. The listed graph paths need not have unit length. -/
structure AnnularSectorContour {G : FiniteMultigraph} (d : LocalDrawing G) where
  count : ℕ
  sides : GraphPathCycleFamily G count
  local_edges : ∀ i, (sides.path i).edgeSet ⊆ d.localEdges

namespace AnnularSectorContour

variable {G : FiniteMultigraph} {d : LocalDrawing G}

theorem exists_embedded (S : AnnularSectorContour d) :
    ∃ C : EmbeddedJordanCycle d, C.disk.boundary = ⋃ i, d.pathImage (S.sides.path i) ∧
      C.cycle.vertexSet = ⋃ i, (S.sides.path i).vertexSet ∧
      C.cycle.edgeSet = ⋃ i, (S.sides.path i).edgeSet := by
  obtain ⟨Q,hV,hE⟩ := graphCycle_of_path_cycle_family S.sides
  have hlocal : Q.edgeSet ⊆ d.localEdges := by
    intro e he
    rw [hE] at he
    obtain ⟨i,hi⟩ := he
    exact S.local_edges i hi
  obtain ⟨B,hB⟩ := d.exists_cycleJordanDisk Q hlocal
  let C : EmbeddedJordanCycle d := ⟨Q,B,hlocal,hB.symm⟩
  refine ⟨C,?_,?_,?_⟩
  · change B.boundary = _
    rw [hB]
    ext x
    constructor
    · rintro (⟨v,hv,rfl⟩ | h)
      · rw [hV] at hv
        obtain ⟨i,hv⟩ := hv
        exact mem_iUnion.mpr ⟨i,Or.inl ⟨v,hv,rfl⟩⟩
      · obtain ⟨e,he⟩ := mem_iUnion.mp h
        have he' : ∃ (_ : e ∈ Q.edgeSet), x ∈ d.edgeImage e := mem_iUnion.mp he
        obtain ⟨he,h⟩ := he'
        rw [hE] at he
        obtain ⟨i,hi⟩ := he
        exact mem_iUnion.mpr ⟨i,Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hi,h⟩⟩)⟩
    · intro h
      obtain ⟨i,h⟩ := mem_iUnion.mp h
      rcases h with ⟨v,hv,rfl⟩ | h
      · exact Or.inl ⟨v,hV.symm ▸ ⟨i,hv⟩,rfl⟩
      · obtain ⟨e,he⟩ := mem_iUnion.mp h
        have he' : ∃ (_ : e ∈ (S.sides.path i).edgeSet), x ∈ d.edgeImage e := mem_iUnion.mp he
        obtain ⟨he,h⟩ := he'
        exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hE.symm ▸ ⟨i,he⟩,h⟩⟩)
  · change Q.vertexSet = _
    rw [hV]
    ext v
    exact mem_iUnion.symm
  · change Q.edgeSet = _
    rw [hE]
    ext e
    exact mem_iUnion.symm

end AnnularSectorContour

/-- Strict nesting of actual Jordan disks can be checked using boundaries
only; no circular assumption on all interior points is required. -/
theorem JordanDisk.closedDisk_subset_openDisk_of_boundary_subset_openDisk
    (C B : JordanDisk) (h : C.boundary ⊆ B.openDisk) :
    C.closedDisk ⊆ B.openDisk := by
  have hcl := C.closedDisk_subset_of_boundary_subset B (h.trans (combing_openDisk_subset_closedDisk _))
  have hop := JordanDisk.openDisk_subset_of_closedDisk_subset hcl
  intro x hx
  by_cases ho : x ∈ C.openDisk
  · exact hop ho
  · exact h (C.boundary_eq_closed_sdiff_open.symm ▸ ⟨hx,ho⟩)

/-- The direct wall route only needs actual cyclic graph paths, strict
containment of the smaller contour in the larger disk, and the marker
test. Disjoint vertex support is derived from topology. -/
theorem annular_marked_nested_of_sector_contours
    {G : FiniteMultigraph} {d : LocalDrawing G} {r : ℕ} {u : Plane}
    (S : Fin (r+1) → AnnularSectorContour d)
    (D : Fin (r+1) → JordanDisk)
    (htrace : ∀ i, (D i).boundary = ⋃ j, d.pathImage ((S i).sides.path j))
    (hn : ∀ i j, i.val < j.val → (D i).boundary ⊆ (D j).openDisk)
    (hu : u ∉ (D (Fin.last r)).closedDisk) :
    Nonempty (AnnularMarkedNestedFamily d r u) := by
  classical
  choose C hCs _ _ using (fun i => (S i).exists_embedded)
  let E (i : Fin (r+1)) : EmbeddedJordanCycle d :=
    ⟨(C i).cycle,D i,(C i).edges_local,(C i).image_eq_boundary.trans
      ((hCs i).trans (htrace i).symm)⟩
  refine ⟨⟨E,?_,?_,hu⟩⟩
  · intro i j h
    exact (D i).closedDisk_subset_openDisk_of_boundary_subset_openDisk (D j) (hn i j h)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    have hi' := ((E i).mem_boundary_iff_vertex v).mpr hi
    have hj' := ((E j).mem_boundary_iff_vertex v).mpr hj
    change d.vertexPoint v ∈ (D i).boundary at hi'
    change d.vertexPoint v ∈ (D j).boundary at hj'
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · exact ((D j).boundary_eq_closed_sdiff_open ▸ hj').2 (hn i j h hi')
    · exact ((D i).boundary_eq_closed_sdiff_open ▸ hi').2 (hn j i h hj')

#print axioms AnnularSectorContour.exists_embedded
#print axioms annular_marked_nested_of_sector_contours
end Q23.Repair
