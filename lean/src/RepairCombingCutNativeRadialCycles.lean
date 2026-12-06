import RepairCombingCutNativeFrontierAccess
import RepairCombingCutNativeMarkedRedraw
import RepairCombingCutCleanJordanParity
import RepairCombingCutRadialCycles

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

variable (B : NativeAtomicFaces d a)
local notation "F" => OverlayFace B.routes.full
local notation "H" => faceContactGraph (nativeFaceIncidence d a B.z)

theorem cutEdges_radial_exact (root : F) (k : ℕ) :
    (↑(B.cutEdges (fun f => decide ((H).dist root f < k))) : Set G.Edge) =
      radialLayerFrontier B.left B.right ((H).dist root) k := by
  ext e
  rw [Finset.mem_coe,B.mem_cutEdges]
  change _ ↔ (_ ∨ _)
  by_cases h₁ : (H).dist root (B.left e) < k <;>
    by_cases h₂ : (H).dist root (B.right e) < k <;>
    simp [h₁,h₂,not_lt.mp]

/-- Each positive layer up to the actual face-contact distance to the
exterior contains an original simple cycle with odd center/exterior
parity. The rotation, atomic access and closed chain are already proved. -/
theorem radial_layer_has_odd_original_cycle
    (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (ray : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ p ∈ B.routes.full, hgt ray p.1 ≠ hgt ray p.2)
    (root exterior : F) (k : ℕ) (pos : 0 < k) (far : k ≤ (H).dist root exterior) :
    ∃ C : GraphCycle G,
      C.edgeSet ⊆ radialLayerFrontier B.left B.right ((H).dist root) k ∧
      (∑ e ∈ C.edgeFinset, (parity ray (B.oldPieces e) (B.z root) +
          parity ray (B.oldPieces e) (B.z exterior))) ≠ 0 := by
  classical
  let below (f : F) : Bool := decide ((H).dist root f < k)
  let S := B.cutEdges below
  have sum1 : (∑ e ∈ S, (parity ray (B.oldPieces e) (B.z root) +
      parity ray (B.oldPieces e) (B.z exterior))) = 1 := by
    rw [Finset.sum_add_distrib,← frontier_parity_flatMap,← frontier_parity_flatMap]
    have hp := B.cutPieces_parity_of_actual_faces drawn ray hRay gen below root exterior
    simpa [cutPieces,S,below,pos,not_lt.mpr far] using hp
  have even : ∀ v, frontierDegreeParity S v = 0 :=
    radialLayerFrontier_even B.left B.right ((H).dist root) k
      B.rotation S (B.cutEdges_radial_exact root k)
  have loop (e : G.Edge) : G.src e ≠ G.dst e := by
    intro h
    have hl : d.asPlaneGraph.IsLink e (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
      ⟨(B.edgeLabel e).property,Or.inl ⟨rfl,rfl⟩⟩
    exact drawn.ne_of_isLink hl (congrArg d.planeVertex h)
  obtain ⟨C,hC,hP⟩ := evenFrontier_odd_cycle S even (fun e _ => loop e)
    (fun e => parity ray (B.oldPieces e) (B.z root) + parity ray (B.oldPieces e) (B.z exterior))
    (sum1 ▸ one_ne_zero)
  refine ⟨C,?_,hP⟩
  intro e he
  rw [← B.cutEdges_radial_exact root k]
  exact hC (C.mem_edgeFinset.mpr he)

theorem radial_layers_have_disjoint_odd_original_cycles
    (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (ray : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ p ∈ B.routes.full, hgt ray p.1 ≠ hgt ray p.2)
    (root exterior : F) (K : ℕ) (far : K ≤ (H).dist root exterior) :
    ∃ C : Fin K → GraphCycle G,
      (∀ i, (C i).edgeSet ⊆ radialLayerFrontier B.left B.right ((H).dist root) (i.val+1)) ∧
      (∀ i, (∑ e ∈ (C i).edgeFinset, (parity ray (B.oldPieces e) (B.z root) +
        parity ray (B.oldPieces e) (B.z exterior))) ≠ 0) ∧
      Pairwise (fun i j => Disjoint (C i).vertexSet (C j).vertexSet) := by
  classical
  have select (i : Fin K) := B.radial_layer_has_odd_original_cycle drawn ray hRay gen root exterior
    (i.val+1) (Nat.succ_pos _) ((Nat.succ_le_of_lt i.isLt).trans far)
  choose C edges odd using select
  refine ⟨C,edges,odd,?_⟩
  intro i j hn
  exact radial_layer_cycles_vertex_disjoint B.left B.right (nativeFaceIncidence d a B.z)
    root B.incident (fun h => hn (Fin.ext (Nat.add_right_cancel h))) (edges i) (edges j)

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.radial_layer_has_odd_original_cycle
#print axioms Q23.Repair.NativeAtomicFaces.radial_layers_have_disjoint_odd_original_cycles

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
variable (B : NativeAtomicFaces d a)

noncomputable def cycleAtoms (C : GraphCycle G) : List Piece :=
  C.edgeFinset.toList.flatMap B.oldPieces

theorem cycleAtoms_closed (C : GraphCycle G) : IsClosedChain (B.cycleAtoms C) :=
  evenFrontier_polygonal_closed C.edgeFinset C.even_incidence d.planeVertex B.oldPieces
    (fun e _ => B.chain_of_oldPieces e)

theorem cycleAtoms_subset (C : GraphCycle G) : B.cycleAtoms C ⊆ B.routes.full := by
  intro p h
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp h
  exact (B.routes.mem_full p).mpr ⟨B.edgeLabel e,hm⟩

theorem cycleAtoms_nodup (drawn : Graph.IsDrawing d.asPlaneGraph a) (C : GraphCycle G) :
    (B.cycleAtoms C).Nodup := by
  rw [cycleAtoms,List.nodup_flatMap]
  refine ⟨fun e _ => (B.routes.route (B.edgeLabel e)).clean.nodup,?_⟩
  apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
  intro e f _ _ ne
  apply List.disjoint_left.mpr
  intro p hp hq
  exact ne (congrArg Subtype.val (B.routes.piece_unique_owner drawn hp hq))

private theorem mem_cover_atom_list {x : E} {L : List Piece} :
    x ∈ cover L ↔ ∃ P ∈ L, x ∈ P.seg := by simp [cover]

theorem cycleAtoms_exact_cover (C : GraphCycle G) :
    cover (B.cycleAtoms C) = ⋃ e ∈ C.edgeSet, Graph.edgeArc a e := by
  ext x
  rw [mem_cover_atom_list,mem_iUnion₂]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hp
    exact ⟨e,C.mem_edgeFinset.mp (Finset.mem_toList.mp he),
      (B.routes.route (B.edgeLabel e)).piece_in_arc hm hx⟩
  · rintro ⟨e,he,hx⟩
    have hTrace := (B.routes.route (B.edgeLabel e)).trace
    obtain ⟨p,hp,hm⟩ := mem_cover_atom_list.mp (hTrace.symm ▸ hx)
    exact ⟨p,List.mem_flatMap.mpr ⟨e,Finset.mem_toList.mpr (C.mem_edgeFinset.mpr he),hp⟩,hm⟩

theorem cycleAtoms_isJordan (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G) (C : GraphCycle G) :
    Schoenflies.IsJordanCurve (cover (B.cycleAtoms C)) := by
  obtain ⟨e,x,y,W,hc,labels,_⟩ := d.graphCycle_asPlaneGraph simple C
    (B.allEdges.symm ▸ subset_univ C.edgeSet)
  have h := drawn.cycle_isJordanCurve hc
  have tr : Graph.edgesCover a (e::W) = cover (B.cycleAtoms C) := by
    rw [B.cycleAtoms_exact_cover C]
    ext q
    rw [Graph.mem_edgesCover_iff,mem_iUnion₂]
    exact ⟨fun ⟨k,hk,hm⟩ => ⟨k,(labels k).mp hk,hm⟩,
      fun ⟨k,hk,hm⟩ => ⟨k,(labels k).mpr hk,hm⟩⟩
  exact tr ▸ h

/-- Native odd frontier cycles really are Jordan curves with the exact
selected original edge labels, not just formal zero-boundary chains. -/
theorem exists_cycleAtoms_disk (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G) (C : GraphCycle G) :
    ∃ D : JordanDisk, D.boundary = eucl '' cover (B.cycleAtoms C) := by
  have h := B.cycleAtoms_isJordan drawn simple C
  have pre : eucl ⁻¹' (eucl '' cover (B.cycleAtoms C)) = cover (B.cycleAtoms C) :=
    Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective
  exact Q23.External.exists_repairJordanDisk (C := eucl '' cover (B.cycleAtoms C)) (pre.symm ▸ h)

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.cycleAtoms_exact_cover
#print axioms Q23.Repair.NativeAtomicFaces.exists_cycleAtoms_disk

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a b : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

theorem cycleAtoms_clean (B : NativeAtomicFaces d a) (hd : Graph.IsDrawing d.asPlaneGraph a)
    (C : GraphCycle G) : CleanAtomicOverlay (B.cycleAtoms C) := by
  have clean := B.routes.full_clean hd
  exact ⟨B.cycleAtoms_nodup hd C,fun p hp => clean.nondeg p (B.cycleAtoms_subset C hp),
    fun p hp q hq ne => clean.interiors_avoid p (B.cycleAtoms_subset C hp)
      q (B.cycleAtoms_subset C hq) ne⟩

/-- Transport the actual old-cycle ray tag across a faithfully marked
redraw without identifying the two subdivisions or their atom orders. -/
theorem cycleAtoms_redraw_preserves_parity (A : NativeAtomicFaces d a)
    (B : NativeAtomicFaces d b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (hb : Graph.IsDrawing d.asPlaneGraph b) (simple : SimpleFiniteGraph G)
    (C : GraphCycle G) (ray z : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (genA : ∀ P ∈ A.routes.full, hgt ray P.1 ≠ hgt ray P.2)
    (genB : ∀ P ∈ B.routes.full, hgt ray P.1 ≠ hgt ray P.2)
    (za : z ∉ cover (A.cycleAtoms C)) (zb : z ∉ cover (B.cycleAtoms C))
    (preserved : z ∈ inside (cover (A.cycleAtoms C)) ↔ z ∈ inside (cover (B.cycleAtoms C))) :
    parity ray (A.cycleAtoms C) z = parity ray (B.cycleAtoms C) z :=
  cleanJordanParity_eq_of_marked_side (A.cycleAtoms_clean ha C) (B.cycleAtoms_clean hb C)
    (A.cycleAtoms_isJordan ha simple C) (B.cycleAtoms_isJordan hb simple C)
    (A.cycleAtoms_closed C) (B.cycleAtoms_closed C) hRay
    (fun p h => genA p (A.cycleAtoms_subset C h)) (fun p h => genB p (B.cycleAtoms_subset C h))
    za zb preserved

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.cycleAtoms_redraw_preserves_parity
