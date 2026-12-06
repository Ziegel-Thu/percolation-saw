import RepairCombingCutFullPackedRadiusSpec

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- Construct one actual maximal short-seam family: its hit property
supplies the whole-section radius and the previously verified interior
clipping argument on the very same physical seams. -/
theorem exists_packed_hybrid_with_ambient_radius_of_reflection
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a)
    (ha : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected)
    (hole : OverlayFace A.routes.full) (r : ℕ)
    (reflect : NativeNestReflection A (eucl (A.z hole)) r) :
    NativePackedWithAmbientRadius A hole r := by
  classical
  let F := OverlayFace A.routes.full
  let V := ((F ⊕ G.Edge) ⊕ G.Vertex)
  let I := nativeFaceIncidence d a A.z
  let H := hybridRadialGraph I
  let K := r+1
  letI : Finite F := A.finiteFaces
  letI : Finite V := inferInstance
  let marks : Set E := Set.range A.z
  have hF : Function.Injective (fun f => Graph.face d.asPlaneGraph a (A.z f)) := by
    intro f g he
    exact Subtype.ext ((A.actual f).2.trans (he.trans (A.actual g).2.symm))
  have off : Disjoint (Graph.pointSet d.asPlaneGraph a) marks := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨f,rfl⟩
    exact (A.actual f).1 hx
  obtain ⟨S,b,R,hb,emb,offNew,side⟩ := exists_actual_marked_hybrid_model d simple A.allEdges
    a ha poly two A.z (fun f => (A.actual f).1) hF marks (finite_range _) off
  let all := A.routes.full ++ R.label.edgePieces
  have nd : ∀ p ∈ all, p.Nondeg := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact (A.routes.full_clean ha).nondeg p h
    · exact R.label.edgePieces_nondeg R.pieces_nondeg p h
  obtain ⟨ray,hRay,g⟩ := exists_direction_hgt_ne all nd
  have genA (p : Piece) (hp : p ∈ A.routes.full) : hgt ray p.1 ≠ hgt ray p.2 :=
    g p (List.mem_append_left _ hp)
  have genB (p : Piece) (hp : p ∈ R.label.edgePieces) : hgt ray p.1 ≠ hgt ray p.2 :=
    g p (List.mem_append_right _ hp)
  obtain ⟨o,_,ext⟩ := exists_exterior_outside_every_supported_disk
    (isCompact_cover R.label.edgePieces).isBounded hRay
  let m := eucl (R.label.point (Sum.inl (.inl hole)))
  obtain ⟨Q,W,_,dis,hit⟩ := emb.exists_maximal_actual_short_seams
    (hybridOriginalColor I) (2*K) m (eucl o)
  refine ⟨S,b,R,o,Q,W,hb,emb,dis,?_,?_⟩
  · intro i j nest consec f start
    let U := frontierBall H (Sum.inl (.inl f)) (2*K)
    have clip {y : V} (hy : y ∈ U) (hp : y ∈ i.val ∨ y ∈ j.val) :
        ∃ x, (x ∈ i.val ∨ x ∈ j.val) ∧
          ∃ p : (R.label.closedBandGraph (W j).disk (W i).disk).Walk (Sum.inl (.inl f)) x,
            p.length ≤ 2*K := by
      obtain ⟨w,hw⟩ := hy
      have last := hp.imp (fun h => ((W i).support_eq _).mp h) (fun h => ((W j).support_eq _).mp h)
      obtain ⟨x,hx,p,hp'⟩ := emb.exists_short_first_hit_walk_in_closedBand w (W i).walk (W j).walk
        (W i).cycle (W j).cycle (W i).disk (W j).disk (W i).boundary_eq (W j).boundary_eq nest
        (by simpa only [R.facePoint] using start) last
      refine ⟨x,hx.imp (fun h => ((W i).support_eq _).mpr h)
        (fun h => ((W j).support_eq _).mpr h),p,hp'.trans hw⟩
    by_cases near : ∃ x ∈ U, x ∈ i.val ∨ x ∈ j.val
    · obtain ⟨x,hx,hm⟩ := near
      exact Or.inr (clip hx hm)
    have lo : Disjoint U (↑i.val : Set V) :=
      Set.disjoint_left.mpr fun x hx hy => near ⟨x,hx,Or.inl hy⟩
    have hi : Disjoint U (↑j.val : Set V) :=
      Set.disjoint_left.mpr fun x hx hy => near ⟨x,hx,Or.inr hy⟩
    obtain ⟨C,D,hd,vertexDis⟩ := native_nonessential_cycles_of_far_consecutive_hybrid_gap
      A R ha hb simple marks off offNew side ray o hRay genA genB ext f hole K
      (mem_range_self _) (mem_range_self _) Q W hit i j consec start lo hi
    exact Or.inl (reflect C D (fun i => (hd i).1) ⟨eucl (A.z f),fun i => (hd i).2.1⟩
      (fun i => (hd i).2.2) vertexDis)
  · intro f
    have ambient := global_packed_ambient_radius_or_native_nest A R ha hb simple
      marks off offNew side ray o hRay genA genB ext f hole r
      (mem_range_self _) (mem_range_self _) Q hit reflect
    rcases ambient with ⟨s,hs,x,hxs,hball⟩ | near | nested
    · exact Or.inl ⟨⟨s,hs⟩,x,hball,hxs⟩
    · exact Or.inr (Or.inl ((face_mem_hybrid_ball_iff_dist I A.left
        (fun e v hv => (A.incident e v hv).1) f hole (A.reachable f hole) K).mpr near))
    · exact Or.inr (Or.inr nested)

theorem actual_shared_native_packing_radius : SharedNativePackingRadiusProof :=
  exists_packed_hybrid_with_ambient_radius_of_reflection

theorem exists_original_section_packed_ambient_radius {G : FiniteMultigraph}
    (d : LocalDrawing G) (simple : SimpleFiniteGraph G) (full : d.localEdges = univ)
    (two : d.asPlaneGraph.IsTwoConnected) (u : Q23.Repair.Plane)
    (off : u ∉ d.graphImage univ d.localEdges) (r : ℕ) :
    ∃ (a : G.Edge → ℝ → E) (B : NativeAtomicFaces d a) (hole : OverlayFace B.routes.full),
      eucl (B.z hole) = u ∧ NativePackedWithAmbientRadius B hole r :=
  original_section_shared_radius_from_producer actual_shared_native_packing_radius d simple full two u off r

end Q23.Repair
#print axioms Q23.Repair.actual_shared_native_packing_radius
#print axioms Q23.Repair.exists_original_section_packed_ambient_radius
