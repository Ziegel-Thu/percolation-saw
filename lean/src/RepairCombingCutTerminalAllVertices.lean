import RepairCombingCutActualTerminalRoutes

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H} (R : PolylineEmbedded P)

include R in
theorem boundary_point_in_seam_support {u : V} (p : H.Walk u u) (D : JordanDisk)
    (bd : D.boundary = eucl '' cover (P.walkPieces p))
    {v : V} (h : eucl (P.point v) ∈ D.boundary) : v ∈ p.support := by
  rw [bd] at h
  obtain ⟨w,hw,e⟩ := h
  have eq := Q23.External.planeHomeomorph.injective e
  rw [eq] at hw
  obtain ⟨a,b,adj,ha,hb,hm⟩ := PolylineEmbedded.walk_carrier_mem_support_edge p hw
  exact (R.vertexOnly adj hm).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)

include R in
/-- One step from a point in the open terminal side stays in the
actual closed side. At a seam vertex the route can stop immediately. -/
theorem terminal_radius_extend_one {u x y : V} (p : H.Walk u u) (pc : p.IsCycle)
    (D : JordanDisk) (side : Bool)
    (bd : D.boundary = eucl '' cover (P.walkPieces p)) (adj : H.Adj x y)
    (start : eucl (P.point x) ∈ D.strictSide side)
    (sink : Set V) (allSeam : {z | z ∈ p.support} ⊆ sink) (n : ℕ)
    (remaining : eucl (P.point y) ∈ D.strictSide side →
      ∃ z ∈ sink, ∃ w : (P.closedSideGraph D side).Walk y z, w.length ≤ n) :
    ∃ z ∈ sink, ∃ w : (P.closedSideGraph D side).Walk x z, w.length ≤ n+1 := by
  let edge : (P.closedSideGraph D side).Adj x y :=
    ⟨adj,R.edge_closed_single_side p pc D side bd adj start⟩
  have hclosed : eucl (P.point y) ∈ D.closedSide side :=
    edge.2 ⟨_,(R.arc adj).right_mem,rfl⟩
  by_cases h : eucl (P.point y) ∈ D.boundary
  · exact ⟨y,allSeam (R.boundary_point_in_seam_support p D bd h),edge.toWalk,by simp⟩
  · obtain ⟨z,hz,w,hw⟩ := remaining (D.strict_of_closed_off_boundary side hclosed h)
    exact ⟨z,hz,w.cons edge,by simpa using hw⟩

end PolylineEmbedded

/-- The verified face radius in a terminal side extends to the actual
original vertices and subdivision midpoints, with only two extra graph
steps. No cap is yet introduced and the real hole is the only nonseam sink. -/
theorem all_hybrid_vertices_terminal_radius
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (emb : PolylineEmbedded R.label)
    {u : ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Walk u u)
    (pc : p.IsCycle) (D : JordanDisk) (side : Bool)
    (bd : D.boundary = eucl '' cover (R.label.walkPieces p))
    (hole : OverlayFace A.routes.full) (n : ℕ)
    (rad : ∀ g, eucl (A.z g) ∈ D.strictSide side →
      ∃ y, (y ∈ p.support ∨ (side = true ∧ y = .inl (.inl hole))) ∧
        ∃ W : (R.label.closedSideGraph D side).Walk (.inl (.inl g)) y, W.length ≤ n)
    (v : ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex))
    (hv : eucl (R.label.point v) ∈ D.closedSide side) :
    ∃ y, (y ∈ p.support ∨ (side = true ∧ y = .inl (.inl hole))) ∧
      ∃ W : (R.label.closedSideGraph D side).Walk v y, W.length ≤ n+2 := by
  let V := ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)
  let sink : Set V := {y | y ∈ p.support ∨ (side = true ∧ y = .inl (.inl hole))}
  have allSeam : {z | z ∈ p.support} ⊆ sink := fun _ h => Or.inl h
  by_cases h : eucl (R.label.point v) ∈ D.boundary
  · exact ⟨v,Or.inl (emb.boundary_point_in_seam_support p D bd h),Walk.nil,by simp⟩
  have start := D.strict_of_closed_off_boundary side hv h
  have old (u : G.Vertex) (st : eucl (R.label.point (.inr u)) ∈ D.strictSide side) :
      ∃ y ∈ sink, ∃ W : (R.label.closedSideGraph D side).Walk (.inr u) y, W.length ≤ n+1 := by
    obtain ⟨g,hg⟩ := A.exists_incident_native_face ha u
    have ad : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Adj (.inr u) (.inl (.inl g)) := hg
    exact emb.terminal_radius_extend_one p pc D side bd ad st sink allSeam n
      (by
        intro hx
        obtain ⟨y,hy,w,hw⟩ := rad g (by simpa only [R.facePoint] using hx)
        exact ⟨y,hy,w,hw⟩)
  rcases v with (f|e)|u
  · obtain ⟨y,hy,w,hw⟩ := rad f (by simpa only [R.facePoint] using start)
    exact ⟨y,hy,w,by omega⟩
  · have ad : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Adj (.inl (.inr e)) (.inr (G.src e)) :=
      Or.inl rfl
    exact emb.terminal_radius_extend_one p pc D side bd ad start sink allSeam (n+1) (old (G.src e))
  · obtain ⟨y,hy,w,hw⟩ := old u start
    exact ⟨y,hy,w,by omega⟩

/-- Empty packing: the whole actual hybrid graph has one radius center,
the true hole face, and no artificial additional graph vertex is used. -/
theorem all_hybrid_vertices_empty_radius
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (hole : OverlayFace A.routes.full) (n : ℕ)
    (rad : ∀ g, Sum.inl (.inl hole) ∈
      frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z)) (.inl (.inl g)) n)
    (v : ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)) :
    Sum.inl (.inl hole) ∈ frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z)) v (n+2) := by
  let H := hybridRadialGraph (nativeFaceIncidence d a A.z)
  have old (u : G.Vertex) : Sum.inl (.inl hole) ∈ frontierBall H (.inr u) (n+1) := by
    obtain ⟨g,hg⟩ := A.exists_incident_native_face ha u
    obtain ⟨w,hw⟩ := rad g
    have adj : H.Adj (.inr u) (.inl (.inl g)) := hg
    exact ⟨w.cons adj,by simpa using hw⟩
  rcases v with (f|e)|u
  · obtain ⟨w,hw⟩ := rad f
    exact ⟨w,by omega⟩
  · have ad : H.Adj (.inl (.inr e)) (.inr (G.src e)) := Or.inl rfl
    obtain ⟨w,hw⟩ := old (G.src e)
    exact ⟨w.cons ad,by simpa using hw⟩
  · obtain ⟨w,hw⟩ := old u
    exact ⟨w,by omega⟩

end Q23.Repair
#print axioms Q23.Repair.all_hybrid_vertices_terminal_radius
#print axioms Q23.Repair.all_hybrid_vertices_empty_radius
