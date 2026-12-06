import RepairCombingCutHybridOldCycleParity
import RepairCombingCutConsecutiveGapPacking
import Mathlib.Data.Fintype.Prod

open Set Schoenflies SimpleGraph Metric Bornology
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

private theorem linear_fwd (u : E) : IsLinearMap ℝ (fwd u) where
  map_add x y := by simp only [fwd_eq,Plane.add_apply]; ring
  map_smul c x := by simp only [fwd_eq,Plane.smul_apply,smul_eq_mul]; ring

private theorem fwd_unit_scale {u : E} (hu : Schoenflies.Plane.IsDirection u) (t : ℝ) :
    fwd u (t • u) = t := by
  have h : fwd u (t • u) = t * fwd u u := by simp only [fwd_eq,Plane.smul_apply]; ring
  rw [h,fwd_self hu,mul_one]

/-- A single actual reference point works as exterior for every Jordan
curve supported in a fixed bounded graph drawing. The unbounded
half-plane provides the geometric proof, not an orientation assumption. -/
theorem exists_exterior_outside_every_supported_disk {K : Set E} (hK : IsBounded K)
    {u : E} (hu : Schoenflies.Plane.IsDirection u) :
    ∃ o ∉ K, ∀ (D : JordanDisk) (T : Set E),
      T ⊆ K → D.boundary = eucl '' T → eucl o ∉ D.closedDisk := by
  obtain ⟨N,hN⟩ := hK.subset_closedBall (0 : E)
  let far : Set E := {x | N < fwd u x}
  have convex : Convex ℝ far := convex_halfSpace_gt (linear_fwd u) N
  have disj : far ⊆ Kᶜ := by
    intro x hx h
    have oo := abs_fwd_le_norm hu x
    have hbound := mem_closedBall_zero_iff.mp (hN h)
    have hh := (le_abs_self _).trans (oo.trans hbound)
    exact (not_le_of_gt hx) hh
  have unbounded : ¬ IsBounded far := by
    intro h
    obtain ⟨N',hN'⟩ := h.subset_closedBall (0 : E)
    let s := max (max N N') 0 + 1
    have h0 : 0 < s := by
      have := le_max_right (max N N') (0 : ℝ)
      dsimp [s]; linarith
    have hn : N < s := by
      have := (le_max_left N N').trans (le_max_left (max N N') (0 : ℝ))
      dsimp [s]; linarith
    have hn' : N' < s := by
      have := (le_max_right N N').trans (le_max_left (max N N') (0 : ℝ))
      dsimp [s]; linarith
    have hit : s • u ∈ far := by
      change N < fwd u (s • u)
      rwa [fwd_unit_scale hu]
    have con := mem_closedBall_zero_iff.mp (hN' hit)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h0,hu,mul_one] at con
    exact hn'.not_ge con
  let o := (N+1) • u
  have ho : o ∈ far := by
    change N < fwd u ((N+1) • u)
    rw [fwd_unit_scale hu]
    linarith
  refine ⟨o,disj ho,?_⟩
  intro D T sub trace
  have hf : far ⊆ Tᶜ := fun p hp ht => disj hp (sub ht)
  have hout : o ∈ outside T := by
    refine ⟨hf ho,fun hc => unbounded (hc.subset ?_)⟩
    exact convex.isPreconnected.subset_connectedComponentIn ho hf
  have outside := D.schoenflies_outside_eq
  rw [trace,Set.preimage_image_eq _ Q23.External.planeHomeomorph.injective] at outside
  rw [outside] at hout
  exact hout

namespace PlanePolylineLabelling
variable {V : Type*} {H : SimpleGraph V}
variable (P : PlanePolylineLabelling H)

noncomputable def edgePieces [Finite V] : List Piece := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  exact ((Finset.univ : Finset (V × V)).filter (fun q => H.Adj q.1 q.2)).toList.flatMap
    fun q => P.pieces q.1 q.2

theorem mem_edgePieces_of_adj [Finite V] {u v : V} (e : H.Adj u v)
    {p : Piece} (hp : p ∈ P.pieces u v) : p ∈ P.edgePieces := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  exact List.mem_flatMap.mpr ⟨(u,v),Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩),hp⟩

theorem edgePieces_nondeg [Finite V]
    (nd : ∀ ⦃u v : V⦄, H.Adj u v → ∀ p ∈ P.pieces u v, p.Nondeg) :
    ∀ p ∈ P.edgePieces, p.Nondeg := by
  classical
  intro p hp
  obtain ⟨q,hq,hp'⟩ := List.mem_flatMap.mp hp
  exact nd (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2 p hp'

theorem induced_walkCover_subset_edgePieces [Finite V] {U : Set V} {a b : U}
    (w : (H.induce U).Walk a b) : cover ((P.inducedLabel U).walkPieces w) ⊆ cover P.edgePieces := by
  intro x hx
  have m : ∃ p ∈ (P.inducedLabel U).walkPieces w, x ∈ p.seg := by
    simpa [cover] using hx
  obtain ⟨p,hp,hx'⟩ := m
  obtain ⟨u,v,e,hm⟩ := (P.inducedLabel U).walkPieces_mem_edge w hp
  exact mem_cover (P.mem_edgePieces_of_adj (show H.Adj u.val v.val from e) hm) hx'

theorem exists_uniform_exterior_for_induced_cycles [Finite V] {u : E}
    (hu : Schoenflies.Plane.IsDirection u) :
    ∃ o ∉ cover P.edgePieces,
      ∀ (U : Set V) {x : U} (w : (H.induce U).Walk x x) (D : JordanDisk),
        D.boundary = eucl '' cover ((P.inducedLabel U).walkPieces w) →
        eucl o ∉ D.closedDisk := by
  obtain ⟨o,ho,h⟩ := exists_exterior_outside_every_supported_disk
    (isCompact_cover P.edgePieces).isBounded hu
  exact ⟨o,ho,fun U _ w D hD => h D _ (P.induced_walkCover_subset_edgePieces w) hD⟩

end PlanePolylineLabelling
end Q23.Repair
#print axioms Q23.Repair.exists_exterior_outside_every_supported_disk
#print axioms Q23.Repair.PlanePolylineLabelling.exists_uniform_exterior_for_induced_cycles

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {d : LocalDrawing G} {F : Type*} [Finite F]
variable {a : G.Edge → ℝ → E} {z : F → E} {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
variable (R : ActualHybridLabels d S b)
local notation "I" => nativeFaceIncidence d a z
local notation "H" => hybridRadialGraph I
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

theorem mem_edgePieces_of_oldPiece (e : G.Edge) {p : Piece} (hp : p ∈ R.oldPiece e) :
    p ∈ R.label.edgePieces := by
  rw [← R.oldConcat] at hp
  rcases List.mem_append.mp hp with hl|hr
  · exact R.label.mem_edgePieces_of_adj
      (show (H).Adj (Sum.inr (G.src e)) (Sum.inl (.inr e)) from Or.inl rfl) hl
  · exact R.label.mem_edgePieces_of_adj
      (show (H).Adj (Sum.inl (.inr e)) (Sum.inr (G.dst e)) from Or.inr rfl) hr

theorem oldCycleCover_subset_edgePieces (C : GraphCycle G) :
    cover (R.oldCyclePieces C) ⊆ cover R.label.edgePieces := by
  intro x hx
  have hh : ∃ p ∈ R.oldCyclePieces C, x ∈ p.seg := by simpa [cover] using hx
  obtain ⟨p,hp,hx'⟩ := hh
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hp
  exact mem_cover (R.mem_edgePieces_of_oldPiece e he) hx'

/-- The hole face is outside the tested ball whenever the two bounding
seams are avoided, regardless of how the exterior-face representative
interacts with the auxiliary spokes. -/
theorem hole_face_dist_gt_of_avoiding_band
    (emb : PolylineEmbedded R.label) {charge : ((F ⊕ G.Edge) ⊕ G.Vertex) → Bool}
    {n K : ℕ} {m o : Q23.Repair.Plane} {s t : Finset ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (p : ActualShortSeam R.label charge n m o s) (q : ActualShortSeam R.label charge n m o t)
    (root hole : F) (holePoint : m = eucl (z hole))
    (reachable : (faceContactGraph I).Reachable root hole)
    (lo : Disjoint (frontierBall H (Sum.inl (.inl root)) (2*K)) (↑s : Set _))
    (hi : Disjoint (frontierBall H (Sum.inl (.inl root)) (2*K)) (↑t : Set _))
    (start : eucl (z root) ∈ openAnnulus q.disk p.disk) :
    K < (faceContactGraph I).dist root hole := by
  have band := emb.frontierBall_points_in_gap (2*K) p.walk q.walk p.disk q.disk
    p.boundary_eq q.boundary_eq
    (Set.disjoint_left.mpr fun x hx hw => Set.disjoint_left.mp lo hx ((p.support_eq x).2 hw))
    (Set.disjoint_left.mpr fun x hx hw => Set.disjoint_left.mp hi hx ((q.support_eq x).2 hw))
    (by simpa only [R.facePoint] using start)
  by_contra! near
  obtain ⟨P,hP⟩ := reachable.exists_walk_length_eq_dist
  obtain ⟨w,hw⟩ := contact_face_path_hybrid I P
  have hh : Sum.inl (.inl hole) ∈ frontierBall H (Sum.inl (.inl root)) (2*K) :=
    ⟨w,by rw [hw,hP]; exact Nat.mul_le_mul_left _ near⟩
  have outside := (band _ hh).2
  rw [R.facePoint,← holePoint,← p.disk.closure_openDisk] at outside
  exact outside (subset_closure p.inside)

end ActualHybridLabels
end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.hole_face_dist_gt_of_avoiding_band
