import RepairCombingCutActualSeamPacking

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph

variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}

theorem PolylineEmbedded.point_in_walk_carrier_of_support (R : PolylineEmbedded P)
    {x y v : V} (w : H.Walk x y) (len : 0 < w.length) (hv : v ∈ w.support) :
    P.point v ∈ cover (P.walkPieces w) := by
  induction w with
  | nil => simp at len
  | @cons a b c e W ih =>
    rw [PlanePolylineLabelling.walkPieces, cover_append]
    rw [Walk.support_cons] at hv
    rcases List.mem_cons.mp hv with h|h
    · exact Or.inl (h.symm ▸ (R.arc e).left_mem)
    · cases W with
      | nil =>
        have e' : v = b := by simpa using h
        exact Or.inl (e'.symm ▸ (R.arc e).right_mem)
      | cons ee WW => exact Or.inr (ih (Nat.succ_pos _) h)

/-- In a genuinely consecutive band, avoiding its two bounding supports
suffices to avoid every support in the maximal packing. This uses the
actual Jordan boundary placement even for remote seams. -/
theorem PolylineEmbedded.frontierBall_avoids_packing_between_consecutive
    (R : PolylineEmbedded P) {charge : V → Bool} {budget : ℕ}
    {m o : Q23.Repair.Plane} (Q : Finset (Finset V))
    (W : (s : Q) → ActualShortSeam P charge budget m o s.val)
    (i j : Q) (root : V) (n : ℕ)
    (consec : ∀ k : Q, (W k).disk.closedDisk ⊆ (W i).disk.closedDisk ∨
                    (W j).disk.closedDisk ⊆ (W k).disk.closedDisk)
    (lo : Disjoint (frontierBall H root n) (↑i.val : Set V))
    (hi : Disjoint (frontierBall H root n) (↑j.val : Set V))
    (start : eucl (P.point root) ∈ openAnnulus (W j).disk (W i).disk) :
    ∀ t ∈ Q, Disjoint (frontierBall H root n) (↑t : Set V) := by
  have inBand := R.frontierBall_points_in_gap n (W i).walk (W j).walk
    (W i).disk (W j).disk (W i).boundary_eq (W j).boundary_eq
    (Set.disjoint_left.mpr fun x hx hw => Set.disjoint_left.mp lo hx (((W i).support_eq x).2 hw))
    (Set.disjoint_left.mpr fun x hx hw => Set.disjoint_left.mp hi hx (((W j).support_eq x).2 hw))
    start
  intro t ht
  let k : Q := ⟨t,ht⟩
  apply Set.disjoint_left.mpr
  intro v hv hvt
  have hvW := ((W k).support_eq v).1 hvt
  have onBoundary : eucl (P.point v) ∈ (W k).disk.boundary := by
    rw [(W k).boundary_eq]
    exact ⟨_,R.point_in_walk_carrier_of_support (W k).walk
      (Walk.not_nil_iff_lt_length.mp (W k).cycle.not_nil) hvW,rfl⟩
  rw [(W k).disk.boundary_eq_closed_sdiff_open] at onBoundary
  rcases inBand v hv with ⟨outer,inner⟩
  rcases consec k with inside|outside
  · exact inner (inside onBoundary.1)
  · exact onBoundary.2 (JordanDisk.openDisk_subset_of_closedDisk_subset outside outer)

end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.frontierBall_avoids_packing_between_consecutive

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

theorem frontierBall_mono_radius {V : Type*} {H : SimpleGraph V} {root : V}
    {a b : ℕ} (h : a ≤ b) : frontierBall H root a ⊆ frontierBall H root b :=
  fun _ ⟨w,hw⟩ => ⟨w,hw.trans h⟩

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {d : LocalDrawing G} {F : Type*}
variable {a : G.Edge → ℝ → E} {z : F → E}
variable {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
local notation "I" => nativeFaceIncidence d a z
local notation "H" => hybridRadialGraph I
local notation "HV" => ((F ⊕ G.Edge) ⊕ G.Vertex)

/-- If both bounding seams are far from the face root, every original
frontier through the tested radius has even hole–exterior parity. This
specializes the maximal packing argument without requiring a separate
avoidance premise for every smaller ball or every other seam. -/
theorem all_frontiers_even_in_far_consecutive_gap (R : ActualHybridLabels d S b)
    (hd : Graph.IsDrawing S.augmentedGraph b) (full : d.localEdges = univ)
    (left right : G.Edge → F) (root : F) (K : ℕ)
    (reach : ∀ f, (faceContactGraph I).Reachable root f)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ I (left e) ∧ v ∈ I (right e))
    (ray o : E) (hole : HV) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ ⦃u v : HV⦄, (H).Adj u v → ∀ p ∈ R.label.pieces u v, hgt ray p.1 ≠ hgt ray p.2)
    (Q : Finset (Finset HV))
    (W : (s : Q) → ActualShortSeam R.label (hybridOriginalColor I) (2*K)
       (eucl (R.label.point hole)) (eucl o) s.val)
    (hit : ∀ s : Finset HV, ActualShortSeam R.label (hybridOriginalColor I) (2*K)
       (eucl (R.label.point hole)) (eucl o) s → ∃ t ∈ Q, ¬ Disjoint s t)
    (i j : Q)
    (consec : ∀ l : Q, (W l).disk.closedDisk ⊆ (W i).disk.closedDisk ∨
                    (W j).disk.closedDisk ⊆ (W l).disk.closedDisk)
    (start : eucl (R.label.point (Sum.inl (Sum.inl root))) ∈
      openAnnulus (W j).disk (W i).disk)
    (lo : Disjoint (frontierBall H (Sum.inl (Sum.inl root)) (2*K)) (↑i.val : Set HV))
    (hi : Disjoint (frontierBall H (Sum.inl (Sum.inl root)) (2*K)) (↑j.val : Set HV))
    (ext : ∀ k ≤ K, let U := frontierBall H (Sum.inl (Sum.inl root)) (2*k)
           ∀ {x : U} (w : ((H).induce U).Walk x x) (D : JordanDisk),
             D.boundary = eucl '' cover ((R.label.inducedLabel U).walkPieces w) →
             eucl o ∉ D.closedDisk) :
    ∀ (k : ℕ), k ≤ K → ∀ C : GraphCycle G,
      C.edgeSet ⊆ radialLayerFrontier left right ((faceContactGraph I).dist root) k →
      (∑ e ∈ C.edgeFinset, (parity ray (R.oldPiece e) (R.label.point hole) +
        parity ray (R.oldPiece e) o)) = 0 := by
  have emb := R.polylineEmbedded hd full
  have avoid := emb.frontierBall_avoids_packing_between_consecutive Q W i j
    (Sum.inl (Sum.inl root)) (2*K) consec lo hi start
  have band := emb.frontierBall_points_in_gap (2*K) (W i).walk (W j).walk
    (W i).disk (W j).disk (W i).boundary_eq (W j).boundary_eq
    (Set.disjoint_left.mpr fun x hx hw => Set.disjoint_left.mp lo hx (((W i).support_eq x).2 hw))
    (Set.disjoint_left.mpr fun x hx hw => Set.disjoint_left.mp hi hx (((W j).support_eq x).2 hw))
    start
  have outsideHole : hole ∉ frontierBall H (Sum.inl (Sum.inl root)) (2*K) := by
    intro h
    apply (band hole h).2
    rw [← (W i).disk.closure_openDisk]
    exact subset_closure (W i).inside
  intro k hk C front
  have h2 : 2*k ≤ 2*K := Nat.mul_le_mul_left _ hk
  have sub := @frontierBall_mono_radius HV (H) (Sum.inl (Sum.inl root)) _ _ h2
  exact R.no_essential_frontier_in_avoiding_ball hd full left right root k (2*K) C
    reach incident front ray o hole hRay gen Q hit h2
    (fun hx => outsideHole (sub hx))
    (fun t ht => Set.disjoint_left.mpr fun x hx hx' => Set.disjoint_left.mp (avoid t ht) (sub hx) hx')
    (ext k hk)

end ActualHybridLabels
end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.all_frontiers_even_in_far_consecutive_gap
