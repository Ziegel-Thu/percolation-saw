import RepairCombingCutActualBandCaps

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph

private theorem support_sub_ball {V : Type*} {H : SimpleGraph V} {root x : V}
    (w : H.Walk root x) {n : ℕ} (hl : w.length ≤ n) {y : V} (h : y ∈ w.support) :
    y ∈ frontierBall H root n := by
  classical
  refine ⟨w.takeUntil y h,?_⟩
  have len := congrArg Walk.length (w.take_spec h)
  rw [Walk.length_append] at len
  omega

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable (R : PolylineEmbedded P)
include R

/-- The entire short ball stays on its root's geometric side of a single
seam. This is used for either terminal band, where there is no second
actual bounding seam to assume. -/
theorem frontierBall_stays_on_side {r u : V}
    (n : ℕ) (p : H.Walk u u) (D : JordanDisk)
    (bd : D.boundary = eucl '' cover (P.walkPieces p))
    (avoid : Disjoint (frontierBall H r n) {v | v ∈ p.support}) :
    ∀ x ∈ frontierBall H r n,
      (eucl (P.point r) ∈ D.openDisk → eucl (P.point x) ∈ D.openDisk) ∧
      (eucl (P.point r) ∉ D.closedDisk → eucl (P.point x) ∉ D.closedDisk) := by
  intro x hx
  by_cases hEq : x = r
  · subst x
    exact ⟨id,id⟩
  obtain ⟨w,hw⟩ := hx
  have hlen : 0 < w.length :=
    Walk.not_nil_iff_lt_length.mp (fun h => hEq (Walk.Nil.eq h).symm)
  let T := eucl '' cover (P.walkPieces w)
  have pre : IsPreconnected T := (R.isPreconnected_walk_carrier w).image _
    Q23.External.planeHomeomorph.continuous.continuousOn
  have hr : eucl (P.point r) ∈ T := ⟨_,R.start_mem_nonempty_carrier w hlen,rfl⟩
  have hx' : eucl (P.point x) ∈ T := ⟨_,R.end_mem_nonempty_carrier w hlen,rfl⟩
  have dis : Disjoint T D.boundary := by
    rw [bd]
    apply Disjoint.image _ Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
    apply R.disjoint_walk_carriers w p
    exact Set.disjoint_left.mpr fun v hv hv' => Set.disjoint_left.mp avoid (support_sub_ball w hw hv) hv'
  exact ⟨fun inside => by
    rw [← D.connectedComponentIn_boundary_compl_of_openDisk inside]
    exact pre.subset_connectedComponentIn hr (Set.disjoint_left.mp dis) hx',
    fun outside => D.connected_avoids_boundary_outside T pre dis ⟨_,hr,outside⟩ hx'⟩

/-- Off the innermost seam on its inside, or off the outermost seam
on its outside, the short ball misses every seam of the packing. -/
theorem frontierBall_avoids_terminal_packing
    {charge : V → Bool} {budget : ℕ} {mark outside : Q23.Repair.Plane}
    (Q : Finset (Finset V)) (W : (s : Q) → ActualShortSeam P charge budget mark outside s.val)
    (i : Q) (root : V) (n : ℕ)
    (lo : Disjoint (frontierBall H root n) (↑i.val : Set V))
    (terminal :
      ((eucl (P.point root) ∈ (W i).disk.openDisk) ∧
        ∀ j : Q, (W i).disk.closedDisk ⊆ (W j).disk.closedDisk) ∨
      ((eucl (P.point root) ∉ (W i).disk.closedDisk) ∧
        ∀ j : Q, (W j).disk.closedDisk ⊆ (W i).disk.closedDisk)) :
    ∀ t ∈ Q, Disjoint (frontierBall H root n) (↑t : Set V) := by
  have sides := R.frontierBall_stays_on_side n (W i).walk (W i).disk (W i).boundary_eq
    (Set.disjoint_left.mpr fun x hx hw => Set.disjoint_left.mp lo hx (((W i).support_eq x).2 hw))
  intro t ht
  let j : Q := ⟨t,ht⟩
  apply Set.disjoint_left.mpr
  intro x hx hm
  have on : eucl (P.point x) ∈ (W j).disk.boundary := by
    rw [(W j).boundary_eq]
    exact ⟨_,R.point_in_walk_carrier_of_support (W j).walk
      (Walk.not_nil_iff_lt_length.mp (W j).cycle.not_nil) (((W j).support_eq x).mp hm),rfl⟩
  rw [(W j).disk.boundary_eq_closed_sdiff_open] at on
  rcases terminal with h|h
  · exact on.2 (JordanDisk.openDisk_subset_of_closedDisk_subset (h.2 j) ((sides x hx).1 h.1))
  · exact (sides x hx).2 h.1 (h.2 j on.1)

end PolylineEmbedded

/-- Adding subdivision midpoints cannot shorten the original
face-contact metric: a midpoint excursion is replaced by its incident
native face, without changing the projected walk length. -/
noncomputable def hybridToNativeRadial {G : FiniteMultigraph} {F : Type*}
    (inc : F → Set G.Vertex) (left : G.Edge → F)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ inc (left e)) :
    hybridRadialGraph inc →g originalRadialGraph inc where
  toFun
    | .inl (.inl f) => .inl f
    | .inl (.inr e) => .inl (left e)
    | .inr v => .inr v
  map_rel' := by
    rintro ((f|e)|v) ((g|j)|w) h
    · exact h.elim
    · exact h.elim
    · exact h
    · exact h.elim
    · exact h.elim
    · exact incident e w h
    · exact h
    · exact incident j v h
    · exact h.elim

theorem face_mem_hybrid_ball_iff_dist {G : FiniteMultigraph} {F : Type*}
    (inc : F → Set G.Vertex) (left : G.Edge → F)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ inc (left e))
    (root hole : F) (reach : (faceContactGraph inc).Reachable root hole) (K : ℕ) :
    Sum.inl (.inl hole) ∈ frontierBall (hybridRadialGraph inc) (Sum.inl (.inl root)) (2*K) ↔
      (faceContactGraph inc).dist root hole ≤ K := by
  constructor
  · rintro ⟨w,len⟩
    let w' := w.map (hybridToNativeRadial inc left incident)
    obtain ⟨P,hP⟩ := (radial_walk_projects_face inc w').1 root hole rfl rfl
    have h := Walk.length_map (hybridToNativeRadial inc left incident) w
    have h0 := (faceContactGraph inc).dist_le P
    change 2*P.length ≤ w'.length at hP
    change w'.length = w.length at h
    omega
  · intro near
    obtain ⟨P,hP⟩ := reach.exists_walk_length_eq_dist
    obtain ⟨w,hw⟩ := contact_face_path_hybrid inc P
    exact ⟨w,by rw [hw,hP]; exact Nat.mul_le_mul_left _ near⟩

end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.frontierBall_avoids_terminal_packing
#print axioms Q23.Repair.face_mem_hybrid_ball_iff_dist

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- Global radius alternative before clipping. In particular when the
packing is empty, either a real marked nonessential nest exists or
every native face is within radius r+1 of the hole in the contact
metric. This statement does not assume that there are two seams. -/
theorem global_packed_ambient_radius_or_native_nest
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) [Finite (OverlayFace A.routes.full)]
    {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (hb : Graph.IsDrawing S.augmentedGraph b) (simple : SimpleFiniteGraph G)
    (marks : Set E) (off : Disjoint (Graph.pointSet d.asPlaneGraph a) marks)
    (offNew : ∀ e, Disjoint (cover (R.oldPiece e)) marks)
    (side : ∀ ⦃e u v L⦄, d.asPlaneGraph.IsCycleThrough e u v L → ∀ D : JordanDisk,
        D.boundary = eucl '' Graph.edgesCover a (e::L) →
        ∃ D' : JordanDisk, D'.boundary = eucl '' Graph.edgesCover b ((e::L).map Sum.inl) ∧
          ∀ m ∈ marks, eucl m ∈ D.openDisk ↔ eucl m ∈ D'.openDisk)
    (ray o : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (genA : ∀ p ∈ A.routes.full, hgt ray p.1 ≠ hgt ray p.2)
    (genB : ∀ p ∈ R.label.edgePieces, hgt ray p.1 ≠ hgt ray p.2)
    (extGuard : ∀ (D : JordanDisk) (T : Set E), T ⊆ cover R.label.edgePieces →
      D.boundary = eucl '' T → eucl o ∉ D.closedDisk)
    (root hole : OverlayFace A.routes.full) (r : ℕ)
    (rootMark : A.z root ∈ marks) (holeMark : A.z hole ∈ marks)
    (Q : Finset (Finset ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)))
    (hit : ∀ s, ActualShortSeam R.label (hybridOriginalColor (nativeFaceIncidence d a A.z))
        (2*(r+1)) (eucl (R.label.point (Sum.inl (.inl hole)))) (eucl o) s →
      ∃ t ∈ Q, ¬ Disjoint s t)
    (reflect : NativeNestReflection A (eucl (A.z hole)) r) :
    (∃ s ∈ Q, ∃ x ∈ s,
      x ∈ frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z)) (Sum.inl (.inl root)) (2*(r+1))) ∨
    (faceContactGraph (nativeFaceIncidence d a A.z)).dist root hole ≤ r+1 ∨
    Nonempty (AnnularMarkedNestedFamily d r (eucl (A.z hole))) := by
  classical
  by_cases near : ∃ s ∈ Q, ∃ x ∈ s,
      x ∈ frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z)) (Sum.inl (.inl root)) (2*(r+1))
  · exact Or.inl near
  by_cases holeNear : (faceContactGraph (nativeFaceIncidence d a A.z)).dist root hole ≤ r+1
  · exact Or.inr (Or.inl holeNear)
  have hHole := fun h => holeNear ((face_mem_hybrid_ball_iff_dist
    (nativeFaceIncidence d a A.z) A.left (fun e v hv => (A.incident e v hv).1)
    root hole (A.reachable root hole) (r+1)).mp h)
  have avoid (t : Finset ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)) (ht : t ∈ Q) :
      Disjoint (frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z))
        (Sum.inl (.inl root)) (2*(r+1))) (↑t : Set _) :=
    Set.disjoint_left.mpr fun x hx hxt => near ⟨t,ht,x,hxt,hx⟩
  obtain ⟨C,D,tr,dis⟩ := native_nonessential_cycles_of_avoiding_hybrid_ball A R ha hb simple
    marks off offNew side ray o hRay genA genB extGuard root hole (r+1) rootMark holeMark Q hit
    (Nat.le_of_lt (Nat.lt_of_not_ge holeNear)) hHole avoid
  exact Or.inr (Or.inr (reflect C D (fun i => (tr i).1) ⟨_,fun i => (tr i).2.1⟩
    (fun i => (tr i).2.2) dis))

end Q23.Repair
#print axioms Q23.Repair.global_packed_ambient_radius_or_native_nest
