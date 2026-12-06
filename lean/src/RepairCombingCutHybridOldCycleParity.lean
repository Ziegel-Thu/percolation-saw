import RepairCombingCutMarkedHybridExistence
import RepairCombingCutNativeRadialCycles

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {d : LocalDrawing G} {F : Type*}
variable {a : G.Edge → ℝ → E} {z : F → E} {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
variable (R : ActualHybridLabels d S b)

private theorem lifted_old_link (full : d.localEdges = univ) (e : G.Edge) :
    S.augmentedGraph.IsLink (.inl e) (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
  ⟨by rw [full]; exact mem_univ _,Or.inl ⟨rfl,rfl⟩⟩

private theorem open_old_piece_off_aug_vertices (hd : Graph.IsDrawing S.augmentedGraph b)
    (full : d.localEdges = univ) (e : G.Edge) {p : Piece} (hp : p ∈ R.oldPiece e)
    {x : E} (hx : x ∈ openSegment ℝ p.1 p.2) : x ∉ V(S.augmentedGraph) := by
  intro h
  have hm : x ∈ Graph.edgeArc b (.inl e) :=
    R.oldCarrier e ▸ mem_cover hp (openSegment_subset_segment _ _ _ hx)
  have he := hd.vertex_mem_edgeArc (lifted_old_link full e) h hm
  rcases he with he|he
  · exact (R.oldOpen e p hp).1 (he ▸ hx)
  · exact (R.oldOpen e p hp).2 (he ▸ hx)

private theorem distinct_oldAtom_open_disjoint (hd : Graph.IsDrawing S.augmentedGraph b)
    (full : d.localEdges = univ) {e f : G.Edge} (ne : e ≠ f)
    {p q : Piece} (hp : p ∈ R.oldPiece e) (hq : q ∈ R.oldPiece f) :
    Disjoint (openSegment ℝ p.1 p.2) q.seg := by
  apply Set.disjoint_left.mpr
  intro x hx hq'
  have pArc : x ∈ Graph.edgeArc b (.inl e) :=
    R.oldCarrier e ▸ mem_cover hp (openSegment_subset_segment _ _ _ hx)
  have qArc : x ∈ Graph.edgeArc b (.inl f) :=
    R.oldCarrier f ▸ mem_cover hq hq'
  exact R.open_old_piece_off_aug_vertices hd full e hp hx
    (hd.edge_inter (lifted_old_link full e).edge_mem (lifted_old_link full f).edge_mem
      (fun h => ne (Sum.inl.inj h)) pArc qArc).1

noncomputable def oldCyclePieces (C : GraphCycle G) : List Piece :=
  C.edgeFinset.toList.flatMap R.oldPiece

theorem oldCyclePieces_clean (hd : Graph.IsDrawing S.augmentedGraph b)
    (full : d.localEdges = univ) (C : GraphCycle G) :
    CleanAtomicOverlay (R.oldCyclePieces C) := by
  classical
  refine ⟨?_,?_,?_⟩
  · rw [oldCyclePieces,List.nodup_flatMap]
    refine ⟨fun e _ => (R.oldClean e).nodup,?_⟩
    apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
    intro e f _ _ ne
    apply List.disjoint_left.mpr
    intro p hp hq
    have m := midpoint_mem_openSegment (𝕜 := ℝ) p.1 p.2
    exact Set.disjoint_left.mp (R.distinct_oldAtom_open_disjoint hd full ne hp hq)
      m (openSegment_subset_segment _ _ _ m)
  · intro p hp
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp hp
    exact (R.oldClean e).nondeg p h
  · intro p hp q hq ne
    obtain ⟨e,_,h1⟩ := List.mem_flatMap.mp hp
    obtain ⟨f,_,h2⟩ := List.mem_flatMap.mp hq
    by_cases eq : e = f
    · subst f
      exact (R.oldClean e).interiors_avoid p h1 q h2 ne
    · exact R.distinct_oldAtom_open_disjoint hd full eq h1 h2

theorem oldCyclePieces_closed (C : GraphCycle G) : IsClosedChain (R.oldCyclePieces C) :=
  evenFrontier_polygonal_closed C.edgeFinset C.even_incidence d.planeVertex R.oldPiece
    (fun e _ => R.oldChain e)

private theorem mem_cover_atoms {x : E} {L : List Piece} :
    x ∈ cover L ↔ ∃ P ∈ L, x ∈ P.seg := by simp [cover]

theorem oldCyclePieces_exact_cover (C : GraphCycle G) :
    cover (R.oldCyclePieces C) = ⋃ e ∈ C.edgeSet, Graph.edgeArc b (.inl e) := by
  ext x
  rw [mem_cover_atoms,mem_iUnion₂]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hp
    exact ⟨e,C.mem_edgeFinset.mp (Finset.mem_toList.mp he),R.oldCarrier e ▸ mem_cover hm hx⟩
  · rintro ⟨e,he,hx⟩
    obtain ⟨p,hp,hm⟩ := mem_cover_atoms.mp ((R.oldCarrier e).symm ▸ hx)
    exact ⟨p,List.mem_flatMap.mpr ⟨e,Finset.mem_toList.mpr (C.mem_edgeFinset.mpr he),hp⟩,hm⟩

theorem oldCyclePieces_cover_of_labels (C : GraphCycle G) (L : List G.Edge)
    (eq : ∀ q, q ∈ L ↔ q ∈ C.edgeSet) :
    cover (R.oldCyclePieces C) = Graph.edgesCover b (L.map Sum.inl) := by
  rw [R.oldCyclePieces_exact_cover]
  ext x
  rw [mem_iUnion₂,Graph.mem_edgesCover_iff]
  constructor
  · rintro ⟨e,he,hx⟩
    exact ⟨Sum.inl e,List.mem_map.mpr ⟨e,(eq _).mpr he,rfl⟩,hx⟩
  · rintro ⟨_,hx,hp⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact ⟨e,(eq _).mp he,hp⟩

theorem oldCyclePieces_isJordan (hb : Graph.IsDrawing S.augmentedGraph b)
    (simple : SimpleFiniteGraph G) (full : d.localEdges = univ) (C : GraphCycle G) :
    Schoenflies.IsJordanCurve (cover (R.oldCyclePieces C)) := by
  obtain ⟨e,x,y,L,hC,labels,_⟩ := d.graphCycle_asPlaneGraph simple C (full.symm ▸ subset_univ _)
  rw [R.oldCyclePieces_cover_of_labels C (e::L) labels, List.map_cons]
  exact hb.cycle_isJordanCurve (S.old_cycle_lift hC)

end ActualHybridLabels

private theorem jordanDisk_side_of_trace (D : JordanDisk) (L : List Piece)
    (trace : D.boundary = eucl '' cover L) {m : E} :
    m ∈ inside (cover L) ↔ eucl m ∈ D.openDisk := by
  have h := D.schoenflies_inside_eq
  rw [trace,Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective] at h
  rw [h]
  rfl

local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

/-- Native frontiers and the redrawn old part of the genuine hybrid
diagram have the same cycle parity at all protected marks. The two
atomic realizations need not have any atom, cut location, or direction
in common. -/
theorem native_cycle_parity_transfers_to_actual_hybrid
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (hb : Graph.IsDrawing S.augmentedGraph b) (simple : SimpleFiniteGraph G)
    (marks : Set E) (off : Disjoint (Graph.pointSet d.asPlaneGraph a) marks)
    (offNew : ∀ e, Disjoint (cover (R.oldPiece e)) marks)
    (side : ∀ ⦃e u v L⦄, d.asPlaneGraph.IsCycleThrough e u v L → ∀ D : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover a (e::L) →
        ∃ D' : JordanDisk, D'.boundary = eucl '' Graph.edgesCover b ((e::L).map Sum.inl) ∧
          ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ D'.openDisk)
    (C : GraphCycle G) (dir m : E) (hd : Schoenflies.Plane.IsDirection dir)
    (genA : ∀ P ∈ A.routes.full, hgt dir P.1 ≠ hgt dir P.2)
    (genB : ∀ e, ∀ P ∈ R.oldPiece e, hgt dir P.1 ≠ hgt dir P.2)
    (hm : m ∈ marks) :
    parity dir (A.cycleAtoms C) m = parity dir (R.oldCyclePieces C) m := by
  obtain ⟨e,x,y,L,hC,labels,_⟩ := d.graphCycle_asPlaneGraph simple C
    (A.allEdges.symm ▸ subset_univ _)
  have oldCover : cover (A.cycleAtoms C) = Graph.edgesCover a (e::L) := by
    rw [A.cycleAtoms_exact_cover]
    ext p
    rw [mem_iUnion₂,Graph.mem_edgesCover_iff]
    exact ⟨fun ⟨q,h,hp⟩ => ⟨q,(labels _).mpr h,hp⟩,fun ⟨q,h,hp⟩ => ⟨q,(labels _).mp h,hp⟩⟩
  have newCover := R.oldCyclePieces_cover_of_labels C (e::L) labels
  obtain ⟨B,hB⟩ := A.exists_cycleAtoms_disk ha simple C
  obtain ⟨D,hD,preserve⟩ := side hC B (by rwa [oldCover] at hB)
  have newB : D.boundary = eucl '' cover (R.oldCyclePieces C) := by rwa [newCover]
  have clearA : m ∉ cover (A.cycleAtoms C) := by
    intro h
    obtain ⟨q,hq,hm⟩ := Graph.mem_edgesCover_iff.mp (oldCover ▸ h)
    exact Set.disjoint_left.mp off (Graph.edgeArc_subset_pointSet
      (A.edgeLabel q).property hm) ‹m ∈ marks›
  have clearB : m ∉ cover (R.oldCyclePieces C) := by
    intro h
    rw [R.oldCyclePieces_exact_cover] at h
    obtain ⟨q,_,hm'⟩ := mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (offNew q) ((R.oldCarrier q).symm ▸ hm') hm
  have gen (p : Piece) (hp : p ∈ R.oldCyclePieces C) : hgt dir p.1 ≠ hgt dir p.2 := by
    obtain ⟨q,_,ho⟩ := List.mem_flatMap.mp hp
    exact genB q p ho
  exact cleanJordanParity_eq_of_marked_side
    (A.cycleAtoms_clean ha C) (R.oldCyclePieces_clean hb A.allEdges C)
    (A.cycleAtoms_isJordan ha simple C) (R.oldCyclePieces_isJordan hb simple A.allEdges C)
    (A.cycleAtoms_closed C) (R.oldCyclePieces_closed C) hd
    (fun p h => genA p (A.cycleAtoms_subset C h)) gen clearA clearB
    ((jordanDisk_side_of_trace B _ hB).trans ((preserve m hm).trans
      (jordanDisk_side_of_trace D _ newB).symm))

end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.oldCyclePieces_clean
#print axioms Q23.Repair.native_cycle_parity_transfers_to_actual_hybrid
