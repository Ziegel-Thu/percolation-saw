import RepairCombingCutDualFrontierAccess
import RepairCombingCutNativeAtomicFaces

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- Same verified access construction, using the very same side-window
labels already supplied by the original atomic face certificate. -/
theorem overlay_frontier_steps_of_windows {full : List Piece} (clean : CleanAtomicOverlay full)
    (d : GeoPlane) (hd : Schoenflies.Plane.IsDirection d)
    (hlev : ∀ P ∈ full, hgt d P.1 ≠ hgt d P.2)
    (L R : {p : Piece // p ∈ full} → OverlayFace full)
    (windows : ∀ (P : {p : Piece // p ∈ full}) (u : GeoPlane) (W : EdgeSideWindow full u),
      W.a = P.val.1 → W.b = P.val.2 →
        (OverlayFace.minus W = L P ∧ OverlayFace.plus W = R P) ∨
        (OverlayFace.minus W = R P ∧ OverlayFace.plus W = L P)) :
    ∀ (front : List Piece) (hsub : front ⊆ full) (hn : front.Nodup)
      (below : OverlayFace full → Bool)
      (hF : ∀ P : {p : Piece // p ∈ full}, P.val ∈ front ↔ below (L P) ≠ below (R P))
      (sample : OverlayFace full → GeoPlane) (hSample : ∀ U, sample U ∈ U.val)
      {x y : OverlayFace full}, (OverlayFace.dual full).Adj x y →
        FrontierDualStep d front (sample x) (sample y) (decide (below x ≠ below y)) := by
  classical
  intro front hsub hn below hF sample hSample x y hxy
  obtain ⟨_,d',W,hW⟩ := hxy
  let p : {P : Piece // P ∈ full} := ⟨(W.a,W.b),W.piece_mem⟩
  have hpair := windows p d' W rfl rfl
  have XY : (x = L p ∧ y = R p) ∨ (x = R p ∧ y = L p) := by
    rcases hpair with a|a <;> rcases hW with b|b
    · exact Or.inl ⟨b.1.trans a.1,b.2.trans a.2⟩
    · exact Or.inr ⟨b.1.trans a.2,b.2.trans a.1⟩
    · exact Or.inr ⟨b.1.trans a.1,b.2.trans a.2⟩
    · exact Or.inl ⟨b.1.trans a.2,b.2.trans a.1⟩
  have here : (W.a,W.b) ∈ front ↔ below x ≠ below y := by
    have h := hF p
    change (W.a,W.b) ∈ front ↔ below (L p) ≠ below (R p) at h
    rcases XY with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hx,hy]; exact h
    · rw [hx,hy]; exact h.trans ne_comm
  have eq : decide ((W.a,W.b) ∈ front) = decide (below x ≠ below y) := by
    by_cases h : (W.a,W.b) ∈ front
    · rw [decide_eq_true h,decide_eq_true (here.mp h)]
    · rw [decide_eq_false h,decide_eq_false (fun hn => h (here.mpr hn))]
  let M : openSegment ℝ p.val.1 p.val.2 :=
    ⟨midpoint ℝ p.val.1 p.val.2,midpoint_mem_openSegment _ _⟩
  let K := (atomicWindowAt clean d hd hlev p.val p.property M).val
  have hK : K.a = p.val.1 ∧ K.b = p.val.2 ∧ K.p = M.val :=
    (atomicWindowAt clean d hd hlev p.val p.property M).property
  have sp := windows p d K hK.1 hK.2.1
  have hX : (x = OverlayFace.minus K ∧ y = OverlayFace.plus K) ∨
      (x = OverlayFace.plus K ∧ y = OverlayFace.minus K) := by
    rcases sp with a|a <;> rcases XY with b|b
    · exact Or.inl ⟨b.1.trans a.1.symm,b.2.trans a.2.symm⟩
    · exact Or.inr ⟨b.1.trans a.2.symm,b.2.trans a.1.symm⟩
    · exact Or.inr ⟨b.1.trans a.2.symm,b.2.trans a.1.symm⟩
    · exact Or.inl ⟨b.1.trans a.1.symm,b.2.trans a.2.symm⟩
  have eq' : decide ((K.a,K.b) ∈ front) = decide (below x ≠ below y) := by
    rw [hK.1,hK.2.1]
    exact eq
  rw [← eq']
  rcases hX with h|h
  · have hx' : sample x ∈ K.minusFace := by
      change sample x ∈ (OverlayFace.minus K).val
      rw [← congrArg Subtype.val h.1]; exact hSample x
    have hy' : sample y ∈ K.plusFace := by
      change sample y ∈ (OverlayFace.plus K).val
      rw [← congrArg Subtype.val h.2]; exact hSample y
    exact K.frontier_step hsub hn hx' hy'
  · have hx' : sample x ∈ K.plusFace := by
      change sample x ∈ (OverlayFace.plus K).val
      rw [← congrArg Subtype.val h.1]; exact hSample x
    have hy' : sample y ∈ K.minusFace := by
      change sample y ∈ (OverlayFace.minus K).val
      rw [← congrArg Subtype.val h.2]; exact hSample y
    exact (K.frontier_step hsub hn hy' hx').symm

end Q23.Repair
#print axioms Q23.Repair.overlay_frontier_steps_of_windows

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}

local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
local instance : DecidableEq G.Edge := inferInstanceAs (DecidableEq (Fin G.edgeCount))

variable (B : NativeAtomicFaces d a)
local notation "F" => OverlayFace B.routes.full

def edgeLabel (e : G.Edge) : E(d.asPlaneGraph) :=
  ⟨e,show e ∈ d.localEdges from B.allEdges.symm ▸ mem_univ e⟩

noncomputable def oldPieces (e : G.Edge) : List Piece :=
  (B.routes.route (B.edgeLabel e)).W

theorem chain_of_oldPieces (e : G.Edge) :
    IsChainFrom (B.oldPieces e) (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) := by
  have hl : d.asPlaneGraph.IsLink e (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
    ⟨(B.edgeLabel e).property,Or.inl ⟨rfl,rfl⟩⟩
  let R := B.routes.route (B.edgeLabel e)
  have h := R.chain
  rcases (B.routes.link (B.edgeLabel e)).eq_and_eq_or_eq_and_eq hl with ⟨h1,h2⟩|⟨h1,h2⟩
  · intro f
    refine (h f).trans ?_
    rw [h1,h2]
  · intro f
    refine (h f).trans ?_
    rw [h1,h2,add_comm]

noncomputable def cutEdges (below : F → Bool) : Finset G.Edge := by
  classical exact Finset.univ.filter (fun e => below (B.left e) ≠ below (B.right e))

noncomputable def cutPieces (below : F → Bool) : List Piece :=
  (B.cutEdges below).toList.flatMap B.oldPieces

theorem mem_cutEdges (below : F → Bool) (e : G.Edge) :
    e ∈ B.cutEdges below ↔ below (B.left e) ≠ below (B.right e) := by
  classical simp [cutEdges]

theorem cutPieces_subset (below : F → Bool) :
    B.cutPieces below ⊆ B.routes.full := by
  intro p h
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp h
  exact (B.routes.mem_full p).mpr ⟨B.edgeLabel e,hp⟩

theorem cutPieces_nodup (drawn : Graph.IsDrawing d.asPlaneGraph a) (below : F → Bool) :
    (B.cutPieces below).Nodup := by
  rw [cutPieces,List.nodup_flatMap]
  refine ⟨fun e _ => (B.routes.route (B.edgeLabel e)).clean.nodup,?_⟩
  apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
  intro e f _ _ ne
  apply List.disjoint_left.mpr
  intro p hp hq
  exact ne (congrArg Subtype.val (B.routes.piece_unique_owner drawn hp hq))

theorem mem_cutPieces_iff (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (below : F → Bool) (p : {p : Piece // p ∈ B.routes.full}) :
    p.val ∈ B.cutPieces below ↔ below (B.atomL p) ≠ below (B.atomR p) := by
  have tr (e : G.Edge) (h : p.val ∈ B.oldPieces e) :
      below (B.atomL p) ≠ below (B.atomR p) ↔ below (B.left e) ≠ below (B.right e) := by
    rcases Sym2.eq_iff.mp (B.atomic_pairs (B.edgeLabel e) p h) with hh|hh
    · rw [hh.1,hh.2]; rfl
    · rw [hh.1,hh.2,ne_comm]; rfl
  constructor
  · intro h
    obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp h
    exact (tr e hp).mpr ((B.mem_cutEdges _ _).mp (Finset.mem_toList.mp he))
  · intro h
    let e := B.routes.oldOwner p
    have hp : p.val ∈ B.oldPieces e.val := B.routes.oldOwner_mem p
    exact List.mem_flatMap.mpr ⟨e.val,Finset.mem_toList.mpr ((B.mem_cutEdges _ _).mpr ((tr _ hp).mp h)),hp⟩

theorem cutPieces_closed (below : F → Bool) : IsClosedChain (B.cutPieces below) := by
  apply evenFrontier_polygonal_closed
  · exact dual_frontier_even_of_rotation B.left B.right B.rotation below
  · exact fun e _ => B.chain_of_oldPieces e

theorem samples_in_face (f : F) : B.z f ∈ f.val :=
  (B.actual f).2.symm ▸ Graph.mem_face (B.actual f).1

/-- Original frontiers now satisfy actual dual crossings at every atom
with no independent geometric access hypothesis. -/
theorem cutPieces_dual_step (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (ray : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ p ∈ B.routes.full, hgt ray p.1 ≠ hgt ray p.2)
    (below : F → Bool) {f g : F} (hfg : (OverlayFace.dual B.routes.full).Adj f g) :
    FrontierDualStep ray (B.cutPieces below) (B.z f) (B.z g) (decide (below f ≠ below g)) :=
  overlay_frontier_steps_of_windows (B.routes.full_clean drawn) ray hRay gen
    B.atomL B.atomR B.atomic_windows (B.cutPieces below) (B.cutPieces_subset below)
    (B.cutPieces_nodup drawn below) below (B.mem_cutPieces_iff drawn below) B.z B.samples_in_face hfg

/-- The parity of the entire geometric frontier equals whether two genuine
face representatives lie on opposite sides of the Boolean threshold. -/
theorem cutPieces_parity_of_actual_faces (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (ray : E) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ p ∈ B.routes.full, hgt ray p.1 ≠ hgt ray p.2)
    (below : F → Bool) (f g : F) :
    parity ray (B.cutPieces below) (B.z f) + parity ray (B.cutPieces below) (B.z g) =
      if below f ≠ below g then 1 else 0 := by
  letI : Nonempty F := overlayFace_nonempty _
  obtain ⟨w⟩ := overlay_dual_connected _ (B.routes.full_clean drawn) f g
  let label (x y : F) : ZMod 2 := if below x ≠ below y then 1 else 0
  let tag (x : F) : ZMod 2 := if below x then 1 else 0
  let rayTag (x : F) : ZMod 2 := parity ray (B.cutPieces below) (B.z x)
  have hl₁ : ∀ ⦃u v⦄, (OverlayFace.dual B.routes.full).Adj u v → label u v = tag u + tag v := by
    intro u v _
    cases hu : below u <;> cases hv : below v <;> simp [label,tag,hu,hv] <;> decide
  have hl₂ : ∀ ⦃u v⦄, (OverlayFace.dual B.routes.full).Adj u v → label u v = rayTag u + rayTag v := by
    intro u v e
    have h := (B.cutPieces_dual_step drawn ray hRay gen below e).parity_eq hRay
      (fun p hp => gen p (B.cutPieces_subset below hp)) (B.cutPieces_closed below)
    simpa [rayTag,label] using h.symm
  have h₁ := frontierWalkParity_of_vertex_potential tag label hl₁ w
  have h₂ := frontierWalkParity_of_vertex_potential rayTag label hl₂ w
  change rayTag f + rayTag g = label f g
  rw [← h₂,h₁]
  cases hf : below f <;> cases hg : below g <;> simp [label,tag,hf,hg] <;> decide

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.cutPieces_dual_step
#print axioms Q23.Repair.NativeAtomicFaces.cutPieces_parity_of_actual_faces
