import RepairZeroReductionStrictInside
import RepairZeroReductionGeometricResidual

open Set
namespace Q23.Repair.Normalization
namespace BranchFiberCollapse

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

def postcompose (F : BranchFiberCollapse P) (e : Plane ≃ₜ Plane) : BranchFiberCollapse P where
  map := e ∘ F.map
  continuous := e.continuous.comp F.continuous
  fiber := by
    intro p q
    change e (F.map p) = e (F.map q) ↔ _
    rw [e.injective.eq_iff,F.fiber]

theorem postcompose_position (F : BranchFiberCollapse P) (e : Plane ≃ₜ Plane)
    (x : P.quotientGraph.Vertex) :
    (F.postcompose e).vertexPosition x = e (F.vertexPosition x) := rfl

private theorem image_map (e : Plane ≃ₜ Plane) (A B : Set Plane)
    (hAB : e '' A = B) (x : Plane) : e x ∈ B ↔ x ∈ A := by
  rw [← hAB]
  exact e.injective.mem_set_image

/-- Transport a computed actual drawing from a valid temporary ambient disk
back to the original disk. Only local-route containment and undrawn endpoint
conditions are involved; backward inclusion into the original strict
interior is neither needed nor typically true. -/
theorem postcompose_placement (F : BranchFiberCollapse P) (J : JordanDisk)
    (e : Plane ≃ₜ Plane)
    (hE : e '' J.closedDisk = D.disk.closedDisk)
    (hO : e '' J.openDisk = D.disk.openDisk)
    (hClosed : MapsTo F.map D.disk.closedDisk J.closedDisk)
    (hUndrawn : ∀ f ∉ collapsedLocalEdges P,
      F.vertexPosition (P.quotientGraph.src f) ∉ J.openDisk ∧
        F.vertexPosition (P.quotientGraph.dst f) ∉ J.openDisk) :
    (F.postcompose e).AmbientPlacement := by
  refine ⟨?_,?_⟩
  · intro f hf z hz
    obtain ⟨p,hp,rfl⟩ := hz
    apply (image_map e J.closedDisk D.disk.closedDisk hE _).mpr
    exact hClosed (drawn_positive_path_in_disk (P.route f) (P.route_nonempty f) hf hp)
  · intro f hf
    simp only [postcompose_position]
    exact ⟨fun h => (hUndrawn f hf).1 ((image_map e J.openDisk D.disk.openDisk hO _).mp h),
      fun h => (hUndrawn f hf).2 ((image_map e J.openDisk D.disk.openDisk hO _).mp h)⟩

noncomputable def nestedImages_of_placement (F : BranchFiberCollapse P) (h : F.AmbientPlacement)
    (hClosed : MapsTo F.map D.disk.closedDisk D.disk.closedDisk)
    (A : SpanningSeams P) (K : ∀ i : Fin r, CircleOrderCertificate P i) (E : Fin r → JordanDisk)
    (hEclosed : ∀ i, (E i).closedDisk = F.map '' (C.circle i).disk.closedDisk)
    (hEopen : ∀ i, (E i).openDisk = F.map '' (C.circle i).disk.openDisk)
    (hEboundary : ∀ i, (E i).boundary = F.map '' (C.circle i).disk.boundary) :
    NestedJordanCycles (F.localDiskEmbedding_of_placement h) r where
  circle i :=
    ⟨(K i).order.toGraphCycle,E i,
      fun f hf e he => (C.circle i).edges_local (((K i).routes_exact f).mp hf he),
      (F.circle_image_eq A K i).trans (hEboundary i).symm⟩
  disks_in_disk := by
    intro i p hp
    change p ∈ (E i).closedDisk at hp
    rw [hEclosed] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact hClosed (C.disks_in_disk i hq)
  nesting := by
    intro i j hij
    change (E i).closedDisk ⊆ (E j).openDisk
    rw [hEclosed,hEopen]
    exact image_mono (C.nesting i j hij)
  vertices_disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have hi := (K i).image_vertices_forward x hxi
    have hj := (K j).image_vertices_forward x hxj
    have hx : (P.branch x).start ∈ (P.branch x).vertexSet := ⟨0,rfl⟩
    exact disjoint_left.mp (C.vertices_disjoint i j hij) (hi hx) (hj hx)

/-- For the original geometry child, exact placement plus fixed protected
positions is enough. Jordan disks and all three actual region images are
constructed using the algebraic circle orders and proper branch collapse. -/
theorem exists_computed_drawing_of_placement (F : BranchFiberCollapse P)
    (hproper : IsProperMap F.map) (hsur : Function.Surjective F.map)
    (hPlace : F.AmbientPlacement)
    (hClosed : MapsTo F.map D.disk.closedDisk D.disk.closedDisk)
    (A : SpanningSeams P) (K : ∀ i : Fin r, CircleOrderCertificate P i)
    (v : G.Vertex) (hvS : v ∈ S.vertexSet)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hfixed : ∀ u ∈ S.vertexSet,
      (u = v ∨ D.drawing.vertexPoint u ∉ D.disk.closedDisk) →
      F.map (D.drawing.vertexPoint u) = D.drawing.vertexPoint u) :
    Nonempty (ComputedQuotientDrawing P A K v hvS) := by
  choose E hEb using F.exists_circle_image_disk A K
  have hE (i : Fin r) :
      F.map '' (C.circle i).disk.openDisk = (E i).openDisk ∧
      F.map '' (C.circle i).disk.closedDisk = (E i).closedDisk :=
    (C.circle i).disk.image_regions_of_saturated_boundary (E i)
      hproper hsur (hEb i).symm (F.circle_regions_saturated i).1 (F.circle_regions_saturated i).2
  refine ⟨{
    disk := F.localDiskEmbedding_of_placement hPlace
    circles := F.nestedImages_of_placement hPlace hClosed A K E
      (fun i => (hE i).2.symm) (fun i => (hE i).1.symm) hEb
    circle_exact := fun _ => rfl
    disk_unchanged := rfl
    singleton_fixed := ?_
    central_inside := ?_
    exterior_iff := ?_ }⟩
  · intro x u hxv hu
    have hx : u ∈ (P.branch x).vertexSet := by rw [hxv]; exact mem_singleton _
    exact (F.vertexPoint_at_branch_vertex x hx).trans (hfixed u (P.branch_in_S x hx) hu)
  · intro i hi
    change F.localDrawing.vertexPoint (P.branchAt v hvS) ∈ (E i).openDisk
    rw [F.vertexPoint_at_branch_vertex _ (P.branchAt_mem v hvS),← (hE i).1]
    exact ⟨_,hvinside i hi,rfl⟩
  · intro f hf
    classical
    change ¬ ((P.route f).edgeSet ⊆ D.drawing.localEdges) ↔ _
    simp only [Set.subset_def,not_forall,exists_prop]

#print axioms postcompose_placement
#print axioms nestedImages_of_placement
#print axioms exists_computed_drawing_of_placement
end BranchFiberCollapse
end Q23.Repair.Normalization
