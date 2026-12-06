import RepairCombingCutFiniteCappedBand

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

/-- Extend the actual clipped face radius both to original vertices
and to retained edge midpoints. The latter may cost one additional
step, so counting only the original colored seam vertices matters. -/
theorem all_hybrid_vertices_twoCap_radius
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (emb : PolylineEmbedded R.label)
    {s t : ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Walk s s)
    (q : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Walk t t)
    (pc : p.IsCycle) (qc : q.IsCycle) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (R.label.walkPieces p))
    (hB : B.boundary = eucl '' cover (R.label.walkPieces q))
    (nest : D.closedDisk ⊆ B.openDisk) (r : ℕ)
    (rad : ∀ f, eucl (A.z f) ∈ openAnnulus B D →
      ∃ x, (x ∈ p.support ∨ x ∈ q.support) ∧
        ∃ w : (R.label.closedBandGraph B D).Walk (Sum.inl (.inl f)) x, w.length ≤ 2*(r+1))
    (v : ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex))
    (inBand : eucl (R.label.point v) ∈ closedAnnulus B D) :
    ∃ c : Bool, ∃ w : (R.label.cappedBandGraph B D {x | x ∈ p.support} {x | x ∈ q.support}).Walk
      (.inl v) (.inr c), w.length ≤ 2*r+5 := by
  classical
  let V := ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)
  let U := R.label.cappedBandGraph B D {x | x ∈ p.support} {x | x ∈ q.support}
  let f : R.label.closedBandGraph B D →g U :=
    R.label.closedBandIntoCaps B D {x | x ∈ p.support} {x | x ∈ q.support}
  have attach {y : V} (w : (R.label.closedBandGraph B D).Walk v y)
      (hy : y ∈ p.support ∨ y ∈ q.support) (hw : w.length ≤ 2*(r+1)+2) :
      ∃ c : Bool, ∃ w : U.Walk (.inl v) (.inr c), w.length ≤ 2*r+5 := by
    have bb : (w.map f).length + 1 ≤ 2*r+5 := by rw [Walk.length_map]; omega
    rcases hy with h|h
    · have e : U.Adj (f y) (.inr false) := h
      exact ⟨false,(w.map f).concat e,(Walk.length_concat (w.map f) e).le.trans bb⟩
    · have e : U.Adj (f y) (.inr true) := h
      exact ⟨true,(w.map f).concat e,(Walk.length_concat (w.map f) e).le.trans bb⟩
  by_cases inside : eucl (R.label.point v) ∈ openAnnulus B D
  · have old (u : G.Vertex) (hi : eucl (R.label.point (.inr u)) ∈ openAnnulus B D) :
        ∃ y, (y ∈ p.support ∨ y ∈ q.support) ∧
          ∃ w : (R.label.closedBandGraph B D).Walk (.inr u) y, w.length ≤ 2*(r+1)+1 := by
      obtain ⟨g,hg⟩ := A.exists_incident_native_face ha u
      have near : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Adj
          (.inr u) (.inl (.inl g)) := hg
      exact emb.closedBand_radius_extend_one near p q pc qc D B hD hB nest hi
        (2*(r+1)) (by simpa only [R.facePoint] using rad g)
    rcases v with (g|e)|u
    · obtain ⟨y,hy,w,hw⟩ := rad g (by simpa only [R.facePoint] using inside)
      exact attach w hy (by omega)
    · have near : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Adj
          (.inl (.inr e)) (.inr (G.src e)) := Or.inl rfl
      obtain ⟨y,hy,w,hw⟩ := emb.closedBand_radius_extend_one near p q pc qc D B hD hB nest inside
        (2*(r+1)+1) (old (G.src e))
      exact attach w hy (by omega)
    · obtain ⟨y,hy,w,hw⟩ := old u inside
      exact attach w hy (by omega)
  · exact attach Walk.nil (emb.on_bounding_support_of_closed_not_open p q B D hD hB inBand inside) (by simp)

end Q23.Repair
#print axioms Q23.Repair.all_hybrid_vertices_twoCap_radius
