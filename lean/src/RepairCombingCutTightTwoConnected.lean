import RepairCombingCutBlockReductionSpec

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

theorem actual_interior_capped_band_with_components_tight
    {G K : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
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
    (nest : D.closedDisk ⊆ B.openDisk) (r : ℕ) (hr : 4 ≤ r)
    (rad : ∀ f, eucl (A.z f) ∈ openAnnulus B D →
      ∃ x, (x ∈ p.support ∨ x ∈ q.support) ∧
        ∃ w : (R.label.closedBandGraph B D).Walk (Sum.inl (.inl f)) x, w.length ≤ 2*(r+1))
    [Finite (OverlayFace A.routes.full)]
    (fans : DrawnBandCapFans R.label p q D B)
    (P : StarBagProjection K (fans.finiteCappedBand emb nest).G)
    (seam : Finset K.Vertex) (hs : seam.card ≤ 4*(r+1))
    (anchor : (fans.finiteCappedBand emb nest).G.Vertex) :
    ∃ (J : Type) (order : PartialOrder J)
      (X : @PlacedBandBags K univ (18*(r+1)) J order),
      (∀ j, seam ⊆ X.bag j) ∧ (∀ v, {j | v ∈ X.bag j}.Nonempty) ∧
      ∀ o, P.owner anchor = some o → o ∈ X.bag X.root.root := by
  classical
  let M := fans.finiteCappedBand emb nest
  let ca := M.vertexLabel.symm (.inr false)
  let cb := M.vertexLabel.symm (.inr true)
  have near (v : M.G.Vertex) : (∃ p : (LocalDrawing.support M.G).Walk v ca, p.length ≤ 2*r+5) ∨
      (∃ p : (LocalDrawing.support M.G).Walk v cb, p.length ≤ 2*r+5) := by
    rw [← M.adjacency_eq_support]
    cases eq : M.vertexLabel v with
    | inr c =>
      have ev : v = M.vertexLabel.symm (.inr c) :=
        M.vertexLabel.injective (eq.trans (M.vertexLabel.apply_symm_apply _).symm)
      cases c
      · apply Or.inl
        change v = ca at ev
        subst v
        exact ⟨.nil,Nat.zero_le _⟩
      · apply Or.inr
        change v = cb at ev
        subst v
        exact ⟨.nil,Nat.zero_le _⟩
    | inl x =>
      have ev : v = M.vertexLabel.symm (.inl x) :=
        M.vertexLabel.injective (eq.trans (M.vertexLabel.apply_symm_apply _).symm)
      obtain ⟨c,w,hw⟩ := all_hybrid_vertices_twoCap_radius A R ha emb p q pc qc D B hD hB nest r rad x.val x.property
      obtain ⟨W,len⟩ := fans.finiteCappedWalk_lengths emb nest w
      have reach : ∃ w' : M.adjacency.Walk v (M.vertexLabel.symm (.inr c)), w'.length ≤ 2*r+5 := by
        have h : ∃ w' : M.adjacency.Walk
            (M.vertexLabel.symm (DrawnBandCapFans.liftVertex (.inl x.val)))
            (M.vertexLabel.symm (.inr c)), w'.length ≤ 2*r+5 := ⟨W,len.le.trans hw⟩
        rw [DrawnBandCapFans.liftVertex_left,← ev] at h
        exact h
      cases c
      · exact Or.inl reach
      · exact Or.inr reach
  exact M.localDraw.projected_band_bags_of_two_cap_walks
    (fans.finiteCappedBand_simple emb nest) M.full ca cb anchor (2*r+5) (4*(r+1))
    (18*(r+1)) (by omega) near P seam hs

theorem actual_placed_interior_band_bags_tight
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
    (nest : D.closedDisk ⊆ B.openDisk) (r : ℕ) (hr : 4 ≤ r)
    (lenp : p.darts.countP (fun e => hybridOriginalColor (nativeFaceIncidence d a A.z) e.fst) ≤ 2*(r+1))
    (lenq : q.darts.countP (fun e => hybridOriginalColor (nativeFaceIncidence d a A.z) e.fst) ≤ 2*(r+1))
    (rad : ∀ f, eucl (A.z f) ∈ openAnnulus B D →
      ∃ x, (x ∈ p.support ∨ x ∈ q.support) ∧
        ∃ w : (R.label.closedBandGraph B D).Walk (Sum.inl (.inl f)) x, w.length ≤ 2*(r+1))
    [Finite (OverlayFace A.routes.full)]
    (fans : DrawnBandCapFans R.label p q D B) :
    ∃ (J : Type) (order : PartialOrder J)
      (X : @PlacedBandBags G (R.label.physicalBandEdges B D) (18*(r+1)) J order),
      (∀ j v, v ∈ X.bag j → eucl (d.planeVertex v) ∈ closedAnnulus B D) ∧
      (∀ j v, eucl (d.planeVertex v) ∈ D.boundary ∪ B.boundary → v ∈ X.bag j) ∧
      (∀ v, eucl (d.planeVertex v) ∈ closedAnnulus B D → {j | v ∈ X.bag j}.Nonempty) := by
  classical
  let P := fans.physicalHalfModel emb nest
  let K := P.model
  let seam := K.physicalSeam p q
  have hseam : seam.card ≤ 4*(r+1) := (K.physicalSeam_capacity_charged p q pc qc).trans (by omega)
  let root := (fans.finiteCappedBand emb nest).vertexLabel.symm (.inr false)
  obtain ⟨J,ord,X,hS,hV,_⟩ := actual_interior_capped_band_with_components_tight
    A R ha emb p q pc qc D B hD hB nest r hr rad fans P.projection seam hseam root
  letI := ord
  refine ⟨J,ord,K.liftBags X,?_,?_,?_⟩
  · intro j v h
    have e : v ∈ R.label.physicalBandVertices B D := K.liftBags_vertices X j h
    simpa only [PlanePolylineLabelling.physicalBandVertices,mem_setOf_eq,R.oldVertex] using e
  · intro j v h
    have e : v ∈ R.label.physicalBandVertices B D := by
      simpa only [PlanePolylineLabelling.physicalBandVertices,mem_setOf_eq,R.oldVertex] using
        JordanDisk.boundary_mem_closedAnnulus nest h
    apply K.liftBags_has_vertex X j e
    apply hS j
    apply (K.physicalSeam_mem p q _).mpr
    have hv : (K.vl (K.vl.symm ⟨v,e⟩)).val = v :=
      congrArg Subtype.val (K.vl.apply_symm_apply ⟨v,e⟩)
    rw [hv]
    rcases h with h|h
    · exact Or.inl ((emb.vertex_on_seam_iff p pc D hD).mpr (R.oldVertex v ▸ h))
    · exact Or.inr ((emb.vertex_on_seam_iff q qc B hB).mpr (R.oldVertex v ▸ h))
  · intro v h
    have e : v ∈ R.label.physicalBandVertices B D := by
      simpa only [PlanePolylineLabelling.physicalBandVertices,mem_setOf_eq,R.oldVertex] using h
    obtain ⟨j,hj⟩ := hV (K.vl.symm ⟨v,e⟩)
    exact ⟨j,K.liftBags_has_vertex X j e hj⟩

theorem actual_ordered_interior_segment_tight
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
    (nest : D.closedDisk ⊆ B.openDisk) (r : ℕ) (hr : 4 ≤ r)
    (lenp : p.darts.countP (fun e => hybridOriginalColor (nativeFaceIncidence d a A.z) e.fst) ≤ 2*(r+1))
    (lenq : q.darts.countP (fun e => hybridOriginalColor (nativeFaceIncidence d a A.z) e.fst) ≤ 2*(r+1))
    (rad : ∀ f, eucl (A.z f) ∈ openAnnulus B D →
      ∃ x, (x ∈ p.support ∨ x ∈ q.support) ∧
        ∃ w : (R.label.closedBandGraph B D).Walk (Sum.inl (.inl f)) x, w.length ≤ 2*(r+1))
    :
    ∃ C : PlacedBandChain G (18*(r+1)),
      C.scope = (fun v => eucl (d.planeVertex v)) ⁻¹' closedAnnulus B D ∧
      C.E = (fun e => eucl (R.label.point (.inl (.inr e)))) ⁻¹' closedAnnulus B D ∧
      C.entry = (fun v => eucl (d.planeVertex v)) ⁻¹' D.boundary ∧
      C.exit = (fun v => eucl (d.planeVertex v)) ⁻¹' B.boundary := by
  classical
  letI := A.finiteFaces
  obtain ⟨fans⟩ := emb.exists_drawnBandCapFans p q pc qc D B nest hD hB
  obtain ⟨J,ord,X,hX,hS,hC⟩ := actual_placed_interior_band_bags_tight A R ha emb p q pc qc D B hD hB
    nest r hr lenp lenq rad fans
  let scope : Set G.Vertex := (fun v => eucl (d.planeVertex v)) ⁻¹' closedAnnulus B D
  let en : Set G.Vertex := (fun v => eucl (d.planeVertex v)) ⁻¹' D.boundary
  let ex : Set G.Vertex := (fun v => eucl (d.planeVertex v)) ⁻¹' B.boundary
  let C : PlacedBandChain G (18*(r+1)) :=
    ⟨R.label.physicalBandEdges B D,scope,en,ex,J,ord,X,X.root.root,hX,hC,
      (fun v h => hS _ v (Or.inl h)),(fun v h => hS _ v (Or.inr h))⟩
  refine ⟨C,rfl,?_,rfl,rfl⟩
  ext e
  exact R.physical_band_edge_midpoint_iff emb p q pc qc D B hD hB nest e

theorem actual_packed_segments_and_terminal_face_routes_tight
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    (hole : OverlayFace A.routes.full) (r : ℕ) (hr : 4 ≤ r)
    (h : NativePackedWithAmbientRadius A hole r) :
    Nonempty (AnnularMarkedNestedFamily d r (eucl (A.z hole))) ∨
    ∃ (S : ActualFaceStarSystem d.asPlaneGraph a A.z)
      (b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E)
      (R : ActualHybridLabels d S b) (o : E)
      (Q : Finset (Finset ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)))
      (W : (s : Q) → ActualShortSeam R.label
        (hybridOriginalColor (nativeFaceIncidence d a A.z)) (2*(r+1))
        (eucl (R.label.point (.inl (.inl hole)))) (eucl o) s.val),
      Graph.IsDrawing S.augmentedGraph b ∧ PolylineEmbedded R.label ∧
      Pairwise (fun i j => Disjoint (W i).disk.boundary (W j).disk.boundary) ∧
      (∀ i j : Q, (W i).disk.closedDisk ⊆ (W j).disk.openDisk →
        (∀ l : Q, (W l).disk.closedDisk ⊆ (W i).disk.closedDisk ∨
          (W j).disk.closedDisk ⊆ (W l).disk.closedDisk) →
        ∃ C : PlacedBandChain G (18*(r+1)),
          C.scope = (fun v => eucl (d.planeVertex v)) ⁻¹' closedAnnulus (W j).disk (W i).disk ∧
          C.E = (fun e => eucl (R.label.point (.inl (.inr e)))) ⁻¹' closedAnnulus (W j).disk (W i).disk ∧
          C.entry = (fun v => eucl (d.planeVertex v)) ⁻¹' (W i).disk.boundary ∧
          C.exit = (fun v => eucl (d.planeVertex v)) ⁻¹' (W j).disk.boundary) ∧
      (∀ (i : Q) (side : Bool),
        (if side then ∀ j : Q, (W i).disk.closedDisk ⊆ (W j).disk.closedDisk
         else ∀ j : Q, (W j).disk.closedDisk ⊆ (W i).disk.closedDisk) →
        ∀ f : OverlayFace A.routes.full, eucl (A.z f) ∈ (W i).disk.strictSide side →
          ∃ y, (y ∈ (W i).walk.support ∨ (side = true ∧ y = .inl (.inl hole))) ∧
            ∃ p : (R.label.closedSideGraph (W i).disk side).Walk (.inl (.inl f)) y,
              p.length ≤ 2*(r+1)) ∧
      (Q = ∅ → ∀ f : OverlayFace A.routes.full,
        Sum.inl (.inl hole) ∈ frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z))
          (.inl (.inl f)) (2*(r+1))) := by
  classical
  by_cases nh : Nonempty (AnnularMarkedNestedFamily d r (eucl (A.z hole)))
  · exact Or.inl nh
  obtain ⟨S,b,R,o,Q,W,hd,emb,dis,rad,ambient⟩ := h
  refine Or.inr ⟨S,b,R,o,Q,W,hd,emb,dis,?_,?_,?_⟩
  · intro i j nest consecutive
    apply actual_ordered_interior_segment_tight A R ha emb (W i).walk (W j).walk
      (W i).cycle (W j).cycle (W i).disk (W j).disk
      (W i).boundary_eq (W j).boundary_eq nest r hr (W i).charged (W j).charged
    intro f hf
    obtain ⟨x,hx,w,hw⟩ := (rad i j nest consecutive f hf).resolve_left nh
    exact ⟨x,hx.imp ((W i).support_eq x).mp ((W j).support_eq x).mp,w,hw⟩
  · intro i side extreme f hf
    have before : eucl (R.label.point (.inl (.inl f))) ∈ (W i).disk.strictSide side := by
      simpa only [R.facePoint] using hf
    have mark := (W i).inside
    exact (emb.terminal_side_route_or_other (.inl (.inl hole)) (.inl (.inl f))
      Q W i (2*(r+1)) side (Nonempty (AnnularMarkedNestedFamily d r (eucl (A.z hole))))
      before extreme mark (ambient f)).resolve_right nh
  · intro hQ f
    obtain ⟨j,v,_,_⟩ | hhole := ambient f
    · exact (Finset.notMem_empty j.val (by simpa only [hQ] using j.property)).elim
    · exact hhole.resolve_right nh

theorem actual_terminal_placed_chain_tight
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
    ∃ C : PlacedBandChain G (18*(r+1)),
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
    (fan.finiteModel_simple emb) M.full C0 C1 C0 (2*r+5) (4*(r+1)) (18*(r+1))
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
  let chain : PlacedBandChain G (18*(r+1)) :=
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

theorem actual_empty_packing_bags_tight
    {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (A : NativeAtomicFaces d a) (ha : Graph.IsDrawing d.asPlaneGraph a)
    {S : ActualFaceStarSystem d.asPlaneGraph a A.z}
    {b : ActualFaceStarSystem.Edge d.asPlaneGraph a A.z → ℝ → E}
    (R : ActualHybridLabels d S b) (emb : PolylineEmbedded R.label)
    (hole : OverlayFace A.routes.full) (r : ℕ) (hr : 4 ≤ r)
    (rad : ∀ g, Sum.inl (.inl hole) ∈
      frontierBall (hybridRadialGraph (nativeFaceIncidence d a A.z)) (.inl (.inl g)) (2*(r+1))) :
    ∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags G (18*(r+1)) J) := by
  classical
  letI := A.finiteFaces
  let V := ((OverlayFace A.routes.full ⊕ G.Edge) ⊕ G.Vertex)
  let H := hybridRadialGraph (nativeFaceIncidence d a A.z)
  let ends {x y : V} (_ : H.Adj x y) : x ∈ (univ : Set V) ∧ y ∈ (univ : Set V) :=
    ⟨mem_univ _,mem_univ _⟩
  let M := emb.restrictedFiniteModel (H' := H) le_rfl univ (fun {_ _} h => ends h)
  let pos (x : V) := M.vertexLabel.symm ⟨x,mem_univ _⟩
  have pval (x : V) : (M.vertexLabel (pos x)).val = x :=
    congrArg Subtype.val (M.vertexLabel.apply_symm_apply ⟨x,mem_univ _⟩)
  have adj (x y : V) : M.adjacency.Adj (pos x) (pos y) ↔ H.Adj x y := by
    have h := emb.restrictedFiniteModel_adj (H' := H) le_rfl univ
      (fun {_ _} e => ends e) (pos x) (pos y)
    change M.adjacency.Adj (pos x) (pos y) ↔ H.Adj (M.vertexLabel (pos x)).val
      (M.vertexLabel (pos y)).val at h
    rwa [pval,pval] at h
  let hom : H →g M.adjacency := ⟨pos, fun {x y} h => (adj x y).mpr h⟩
  have surj : Function.Surjective pos := by
    intro x
    refine ⟨(M.vertexLabel x).val,?_⟩
    change M.vertexLabel.symm ⟨(M.vertexLabel x).val,_⟩ = x
    exact M.vertexLabel.symm_apply_apply x
  have hAdj (x y : V) (h : H.Adj x y) : ∃ f : M.G.Edge, M.G.Incident f (pos x) (pos y) :=
    ((adj x y).mpr h).2
  let owner (x : M.G.Vertex) : Option G.Vertex :=
    match (M.vertexLabel x).val with
    | .inl (.inl _) => none
    | .inl (.inr e) => some (G.src e)
    | .inr v => some v
  have ownOld (v : G.Vertex) : owner (pos (.inr v)) = some v := by simp [owner,pval]
  have ownMid (e : G.Edge) : owner (pos (.inl (.inr e))) = some (G.src e) := by simp [owner,pval] <;> rfl
  let projection : StarBagProjection G M.G := by
    refine ⟨owner,fun v => pos (.inr v),ownOld,?_,?_⟩
    · intro v x h
      obtain ⟨y,rfl⟩ := surj x
      rcases y with (g|e)|u
      · simp [owner,pval] at h
      · have hv := Option.some.inj ((ownMid e).symm.trans h)
        subst v
        exact Or.inr (hAdj (.inr (G.src e)) (.inl (.inr e)) (Or.inl rfl))
      · have hv := Option.some.inj ((ownOld u).symm.trans h)
        subst v
        exact Or.inl rfl
    · intro e
      obtain ⟨f,hh⟩ := hAdj (.inl (.inr e)) (.inr (G.dst e)) (Or.inr rfl)
      refine ⟨f,?_⟩
      rcases hh with hh|hh
      · exact Or.inl ⟨(congrArg owner hh.1).trans (ownMid e),
          (congrArg owner hh.2).trans (ownOld (G.dst e))⟩
      · exact Or.inr ⟨(congrArg owner hh.2).trans (ownMid e),
          (congrArg owner hh.1).trans (ownOld (G.dst e))⟩
  let root : V := .inl (.inl hole)
  have walks (v : V) : ∃ W : M.adjacency.Walk (pos v) (pos root), W.length ≤ 2*(r+1)+2 := by
    obtain ⟨w,hw⟩ := all_hybrid_vertices_empty_radius A ha hole (2*(r+1)) rad v
    exact ⟨w.map hom,by simpa using hw⟩
  have conn : M.adjacency.Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨pos root,fun x => ?_⟩
    obtain ⟨v,rfl⟩ := surj x
    obtain ⟨w,_⟩ := walks v
    exact ⟨w.reverse⟩
  have hw : ∀ x, twoRootDistance (LocalDrawing.support M.G) (pos root) (pos root) x ≤ 2*r+5 := by
    intro x
    obtain ⟨v,rfl⟩ := surj x
    obtain ⟨w,hw⟩ := walks v
    unfold twoRootDistance
    rw [← M.adjacency_eq_support]
    apply (min_le_left _ _).trans
    exact (SimpleGraph.dist_le w).trans (by simpa using (show w.length ≤ 2*r+5 by omega))
  have simple : SimpleFiniteGraph M.G := emb.restrictedFiniteModel_simple le_rfl univ
    (fun {_ _} h => ends h)
  obtain ⟨J,ord,X,_,covers,_⟩ := M.localDraw.projected_capped_band_bags_of_radius
    simple M.full (M.adjacency_eq_support ▸ conn) (pos root) (pos root) (pos root) (2*r+5) 0 (18*(r+1)) (by omega) hw projection
    (∅ : Finset G.Vertex) (by simp)
  letI := ord
  exact ⟨J,ord,⟨X.toAnnular rfl covers⟩⟩

theorem actual_off_drawing_extraction_twoConnected_tight
    (G : FiniteMultigraph) (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (two : d.asPlaneGraph.IsTwoConnected)
    (r : ℕ) (hr : 4 ≤ r) (mark : Q23.Repair.Plane)
    (off : mark ∉ d.graphImage univ d.localEdges) :
    (∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags G (18*(r+1)) J)) ∨
      Nonempty (AnnularMarkedNestedFamily d r mark) := by
  classical
  obtain ⟨N⟩ := d.exists_nativeNestingRedraw simple full mark off
  obtain ⟨A⟩ := exists_nativeAtomicFaces d full N.drawing N.drawn N.polygonal two
  obtain ⟨B,hole,anchor⟩ := A.exists_anchor_face _ N.markerOff
  have eq : eucl (B.z hole) = mark := by rw [anchor,Q23.External.planeHomeomorph.apply_symm_apply]
  have shared := exists_packed_hybrid_with_ambient_radius_of_reflection B N.drawn simple N.polygonal two
    hole r (by rw [eq]; exact N.reflection B simple r)
  rcases actual_packed_segments_and_terminal_face_routes_tight B N.drawn hole r hr shared with nested | bags
  · exact Or.inr (eq ▸ nested)
  · obtain ⟨S,b,R,o,Q,W,hd,emb,dis,mid,endpoint,empty⟩ := bags
    left
    by_cases hQ : Q = ∅
    · exact actual_empty_packing_bags_tight B N.drawn R emb hole r hr (empty hQ)
    letI : Nonempty Q := (Finset.nonempty_iff_ne_empty.mpr hQ).coe_sort
    apply complete_bags_from_nonempty_physical_packing (fun i : Q => (W i).disk)
      (eucl (R.label.point (.inl (.inl hole)))) (fun i => (W i).inside) dis
      (fun v => eucl (d.planeVertex v)) (fun e => eucl (R.label.point (.inl (.inr e))))
    · intro i ext
      obtain ⟨C,hV,hE,he,hx⟩ := actual_terminal_placed_chain_tight B R N.drawn emb
        (W i).walk (W i).cycle (W i).disk true (W i).boundary_eq hole r hr (W i).charged
        (endpoint i true ext)
      exact ⟨C,hV,hE,hx⟩
    · intro i ext
      obtain ⟨C,hV,hE,he,hx⟩ := actual_terminal_placed_chain_tight B R N.drawn emb
        (W i).walk (W i).cycle (W i).disk false (W i).boundary_eq hole r hr (W i).charged
        (endpoint i false ext)
      exact ⟨C,hV,hE,he⟩
    · exact mid

theorem actual_tight_twoConnected_marked_alternative : TightTwoConnectedMarkedAlternative :=
  actual_off_drawing_extraction_twoConnected_tight

end Q23.Repair
#print axioms Q23.Repair.actual_tight_twoConnected_marked_alternative
