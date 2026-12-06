import RepairCombingCutHybridEmbedding
import RepairCombingCutPlaneWalkDirection

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

def PlanePolylineLabelling.inducedLabel {V : Type*} {H : SimpleGraph V}
    (P : PlanePolylineLabelling H) (U : Set V) : PlanePolylineLabelling ((H).induce U) where
  point x := P.point x.val
  pieces x y := P.pieces x.val y.val
  reversal x y := P.reversal x.val y.val
  edgeChain h := P.edgeChain h

theorem PolylineEmbedded.induced {V : Type*} {H : SimpleGraph V}
    {P : PlanePolylineLabelling H} (R : PolylineEmbedded P) (U : Set V) :
    PolylineEmbedded (P.inducedLabel U) where
  inj _ _ h := Subtype.ext (R.inj h)
  arc := by intro x y h; exact R.arc h
  vertexOnly := by
    intro x y h v hp
    exact (R.vertexOnly h hp).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  overlap := by
    intro a b c d ha hb ne p h1 h2
    apply R.overlap ha hb _ h1 h2
    intro eq
    apply ne
    apply Sym2.eq_iff.mpr
    rcases Sym2.eq_iff.mp eq with ⟨e1,e2⟩|⟨e1,e2⟩
    · exact Or.inl ⟨Subtype.ext e1,Subtype.ext e2⟩
    · exact Or.inr ⟨Subtype.ext e1,Subtype.ext e2⟩

/-- A hybrid vertex outside the ball is off every piece of a walk in the
induced drawing, not just absent from its list of endpoints. -/
theorem PolylineEmbedded.induced_walk_avoids_outside_vertex {V : Type*} {H : SimpleGraph V}
    {P : PlanePolylineLabelling H} (R : PolylineEmbedded P) (U : Set V)
    {v : V} (hv : v ∉ U) {a b : U} (w : ((H).induce U).Walk a b) :
    P.point v ∉ cover ((P.inducedLabel U).walkPieces w) := by
  induction w with
  | nil => simp [PlanePolylineLabelling.walkPieces]
  | @cons x y z e W ih =>
    intro h
    rw [PlanePolylineLabelling.walkPieces,cover_append] at h
    rcases h with h|h
    · rcases R.vertexOnly e h with eq|eq
      · exact hv (eq.symm ▸ x.property)
      · exact hv (eq.symm ▸ y.property)
    · exact ih h

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {d : LocalDrawing G} {F : Type*}
variable {a : G.Edge → ℝ → E} {z : F → E}
variable {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
local notation "I" => nativeFaceIncidence d a z
local notation "H" => hybridRadialGraph I
local notation "HV" => ((F ⊕ G.Edge) ⊕ G.Vertex)

theorem exists_generic_direction (R : ActualHybridLabels d S b) [Finite F] :
    ∃ ray : E, Schoenflies.Plane.IsDirection ray ∧
      ∀ ⦃u v : HV⦄, (H).Adj u v → ∀ p ∈ R.label.pieces u v, hgt ray p.1 ≠ hgt ray p.2 := by
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
  obtain ⟨ray,hRay,hw⟩ := R.label.exists_global_walk_direction R.pieces_nondeg
  refine ⟨ray,hRay,?_⟩
  intro u v e p hp
  exact hw e.toWalk p (by simpa [PlanePolylineLabelling.walkPieces] using hp)

/-- In the actual marked hybrid drawing, an essential original frontier
produces a physically embedded short Jordan separator, with the original
vertex count bound. All ray registrations come from the actual edge
splits; they are not an additional premise. -/
theorem exists_short_actual_jordan_seam (R : ActualHybridLabels d S b)
    (hd : Graph.IsDrawing S.augmentedGraph b) (full : d.localEdges = univ)
    (left right : G.Edge → F) (root : F) (k : ℕ) (C : GraphCycle G)
    (reach : ∀ f, (faceContactGraph I).Reachable root f)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ I (left e) ∧ v ∈ I (right e))
    (front : C.edgeSet ⊆ radialLayerFrontier left right ((faceContactGraph I).dist root) k)
    (ray m o : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ ⦃u v : HV⦄, (H).Adj u v → ∀ p ∈ R.label.pieces u v, hgt ray p.1 ≠ hgt ray p.2)
    (odd : (∑ e ∈ C.edgeFinset, (parity ray (R.oldPiece e) m + parity ray (R.oldPiece e) o)) ≠ 0) :
    let U := frontierBall H (Sum.inl (Sum.inl root)) (2*k)
    let P := R.label.inducedLabel U
    ∃ (x : U) (w : ((H).induce U).Walk x x) (D : JordanDisk),
      w.IsCycle ∧ (w.darts.countP fun d => hybridOriginalColor I d.fst.val) ≤ 2*k ∧
      D.boundary = eucl '' cover (P.walkPieces w) ∧
      ∀ A : Set E, IsPreconnected A → A ⊆ (cover (P.walkPieces w))ᶜ → m ∈ A → o ∉ A := by
  let U := frontierBall H (Sum.inl (Sum.inl root)) (2*k)
  let P := R.label.inducedLabel U
  have g2 : ∀ ⦃u v : U⦄ (w : ((H).induce U).Walk u v), ∀ p ∈ P.walkPieces w,
      hgt ray p.1 ≠ hgt ray p.2 := by
    intro x y W p hp
    obtain ⟨u,v,h,hm⟩ := P.walkPieces_mem_edge W hp
    exact gen h p hm
  have reg (i : Fin C.length) :
      let p := Sum.inr (C.vertex i)
      let q := Sum.inl (Sum.inr (C.edge i))
      let w := Sum.inr (C.vertex (cycleNext C.length (by have := C.length_ge_two; omega) i))
      R.label.label ray m o p q + R.label.label ray m o q w =
        parity ray (R.oldPiece (C.edge i)) m + parity ray (R.oldPiece (C.edge i)) o := by
    dsimp only
    rcases C.incidence i with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [← h1,← h2]
      exact R.oldTags _ _ _ _
    · rw [← h2,← h1,
        R.label.label_symm ray m o (Sum.inr (G.dst (C.edge i))) (Sum.inl (Sum.inr (C.edge i))),
        R.label.label_symm ray m o (Sum.inl (Sum.inr (C.edge i))) (Sum.inr (G.src (C.edge i))),
        add_comm]
      exact R.oldTags _ _ _ _
  obtain ⟨x,w,hc,count,_,sep⟩ := hybrid_frontier_has_short_essential_separator I left right root k C
    reach incident front P ray m o hRay g2
    (fun e => parity ray (R.oldPiece e) m + parity ray (R.oldPiece e) o)
    (fun i _ _ _ => by simpa only [P,PlanePolylineLabelling.inducedLabel,PlanePolylineLabelling.label]
                        using reg i) odd
  obtain ⟨D,hD⟩ := ((R.polylineEmbedded hd full).induced U).exists_disk_of_walk_cycle w hc
  exact ⟨x,w,D,hc,count,hD,sep⟩
end ActualHybridLabels
end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.exists_short_actual_jordan_seam
