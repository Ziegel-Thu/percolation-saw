import RepairCombingCutTerminalHalfProjection
import RepairCombingCutTerminalAllVertices
import RepairCombingCutDisconnectedCaps
import RepairCombingCutTerminalChainAssembly

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- Each terminal side has the same certified capacity as the interior
bands. The two-root solver also covers a disconnected inner-side hole
component; the exterior has only the one cap as an actual sink. -/
theorem actual_terminal_placed_chain
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (emb : PolylineEmbedded R.label)
    {u : ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph (nativeFaceIncidence d a A.z)).Walk u u)
    (pc : p.IsCycle) (D : JordanDisk) (side : Bool)
    (bd : D.boundary = eucl '' cover (R.label.walkPieces p))
    (hole : OverlayFace A.routes.full) (r : ℕ) (hr : 4 ≤ r)
    (len : p.darts.countP (fun e => hybridOriginalColor (nativeFaceIncidence d a A.z) e.fst) ≤ 2*(r+1))
    (rad : ∀ g, eucl (A.z g) ∈ D.strictSide side →
      ∃ y, (y ∈ p.support ∨ (side = true ∧ y = .inl (.inl hole))) ∧
        ∃ W : (R.label.closedSideGraph D side).Walk (.inl (.inl g)) y, W.length ≤ 2*(r+1)) :
    ∃ C : PlacedBandChain G (18*(r+1)+1),
      C.scope = (fun v => eucl (d.planeVertex v)) ⁻¹' D.closedSide side ∧
      C.E = (fun e => eucl (R.label.point (.inl (.inr e)))) ⁻¹' D.closedSide side ∧
      C.entry = (fun v => eucl (d.planeVertex v)) ⁻¹' D.boundary ∧
      C.exit = (fun v => eucl (d.planeVertex v)) ⁻¹' D.boundary := by
  classical
  letI := A.finiteFaces
  obtain ⟨fan⟩ := emb.exists_drawnTerminalCapFan p pc D bd side
  let M := fan.finiteModel emb
  let V := ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)
  let C0 := fan.capVertex emb
  let C1 := fan.lift emb (.inl (.inl hole))
  have near (x : M.G.Vertex) :
      (∃ w : (LocalDrawing.support M.G).Walk x C0, w.length ≤ 2*r+5) ∨
      (∃ w : (LocalDrawing.support M.G).Walk x C1, w.length ≤ 2*r+5) := by
    rw [← M.adjacency_eq_support]
    cases hx : M.vertexLabel x with
    | inr cap =>
      have eq : x = C0 := M.vertexLabel.injective (hx.trans (by
        cases cap
        exact (M.vertexLabel.apply_symm_apply _).symm))
      subst x
      exact Or.inl ⟨.nil,by simp⟩
    | inl v =>
      have eq : x = fan.oldVertex emb v := M.vertexLabel.injective
        (hx.trans (M.vertexLabel.apply_symm_apply _).symm)
      subst x
      obtain ⟨y,hy,w,hw⟩ := all_hybrid_vertices_terminal_radius A R ha emb p pc D side bd
        hole (2*(r+1)) rad v.val v.property
      let w' := w.map (fan.sideToModel emb)
      have eq₀ : (fan.sideToModel emb) v.val = fan.oldVertex emb v := fan.lift_old emb v
      have len' : w'.length ≤ 2*(r+1)+2 := (Walk.length_map _ _).le.trans hw
      rcases hy with hs | ⟨_,rfl⟩
      · let y' := fan.tipInSide ⟨y,hs⟩
        have eq₁ : (fan.sideToModel emb) y = fan.oldVertex emb y' := fan.lift_old emb y'
        let z : M.adjacency.Walk (fan.oldVertex emb v) (fan.oldVertex emb y') :=
          w'.copy eq₀ eq₁
        let w'' := z.concat (fan.cap_adj emb y' hs)
        have h' : w''.length = w'.length + 1 := by simp [w'',z]
        exact Or.inl ⟨w'',by omega⟩
      · exact Or.inr ⟨w'.copy eq₀ rfl,by
          simpa using (show w'.length ≤ 2*r+5 by omega)⟩
  let P := fan.terminalPhysicalHalfModel emb
  let K := P.model
  let seam := K.physicalSeam p p
  have count : seam.card ≤ 4*(r+1) := (K.physicalSeam_capacity_charged p p pc pc).trans (by omega)
  obtain ⟨J,ord,X,hS,hV,_⟩ := M.localDraw.projected_band_bags_of_two_cap_walks
    (fan.finiteModel_simple emb) M.full C0 C1 C0 (2*r+5) (4*(r+1)) (18*(r+1)+1)
      (by omega) near P.projection seam count
  letI := ord
  let W := K.liftBags X
  let band : Set G.Vertex := (fun v => eucl (d.planeVertex v)) ⁻¹' D.closedSide side
  let boundary : Set G.Vertex := (fun v => eucl (d.planeVertex v)) ⁻¹' D.boundary
  have hs (j : J) (v : G.Vertex) (h : v ∈ boundary) : v ∈ W.bag j := by
    have bdv : eucl (R.label.point (.inr v)) ∈ D.boundary := R.oldVertex v ▸ h
    have he : v ∈ R.label.terminalVertices D side := D.boundary_subset_closedSide side bdv
    apply K.liftBags_has_vertex X j he
    apply hS j
    apply (K.physicalSeam_mem p p _).mpr
    exact Or.inl (by
      rw [show (K.vl (K.vl.symm ⟨v,he⟩)).val = v from congrArg Subtype.val (K.vl.apply_symm_apply _)]
      exact (emb.vertex_on_seam_iff p pc D bd).mpr bdv)
  let chain : PlacedBandChain G (18*(r+1)+1) :=
    ⟨R.label.terminalEdges D side,band,boundary,boundary,J,ord,W,W.root.root,?_,?_,
      fun v h => hs _ v h,fun v h => hs _ v h⟩
  · refine ⟨chain,rfl,?_,rfl,rfl⟩
    ext e
    exact R.terminal_edge_iff_midpoint emb p pc D bd side e
  · intro j v hv
    have h : v ∈ R.label.terminalVertices D side := K.liftBags_vertices X j hv
    change eucl (d.planeVertex v) ∈ D.closedSide side
    simpa only [PlanePolylineLabelling.terminalVertices,mem_setOf_eq,R.oldVertex] using h
  · intro v hv
    change eucl (d.planeVertex v) ∈ D.closedSide side at hv
    have h : v ∈ R.label.terminalVertices D side := by
      simpa only [PlanePolylineLabelling.terminalVertices,mem_setOf_eq,R.oldVertex] using hv
    obtain ⟨j,hj⟩ := hV (K.vl.symm ⟨v,h⟩)
    exact ⟨j,K.liftBags_has_vertex X j h hj⟩

end Q23.Repair
#print axioms Q23.Repair.actual_terminal_placed_chain
