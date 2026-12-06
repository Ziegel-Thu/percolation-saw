import RepairCombingCutAllBandRadius
import RepairCombingCutDisconnectedCaps

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- Assemble the actual two-sided capped-band bags. Its inputs are
a true clipped face radius, connectivity of this cap component, and the
physical labelled branch projection. No assumed triangulation, block
decomposition, radius at the old edge midpoints, or local bags remain. -/
theorem actual_interior_capped_band_with_components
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
      (X : @PlacedBandBags K univ (18*(r+1)+1) J order),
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
    (18*(r+1)+1) (by omega) near P seam hs

end Q23.Repair
#print axioms Q23.Repair.actual_interior_capped_band_with_components
