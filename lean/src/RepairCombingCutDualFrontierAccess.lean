import RepairCombingCutDualAtomicIndex

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

theorem FrontierDualStep.symm {d x y : GeoPlane} {L : List Piece} {b : Bool}
    (h : FrontierDualStep d L x y b) : FrontierDualStep d L y x b := by
  cases h with
  | same S hS hsub hx hy => exact .same S hS hsub hy hx
  | crossing L₁ L₂ a b p hs hp h₁ h₂ hacc => exact .crossingReverse L₁ L₂ a b p hs hp h₁ h₂ hacc
  | crossingReverse L₁ L₂ a b p hs hp h₁ h₂ hacc => exact .crossing L₁ L₂ a b p hs hp h₁ h₂ hacc

/-- For every actual dual adjacency and arbitrary true face samples,
the Boolean face cut chooses exactly the pieces where the transition
is a crossing. In particular ray-access need not be assumed
independently for every frontier and every marked level. -/
theorem overlay_frontier_steps {full : List Piece} (clean : CleanAtomicOverlay full)
    (d : GeoPlane) (hd : Schoenflies.Plane.IsDirection d)
    (hlev : ∀ P ∈ full, hgt d P.1 ≠ hgt d P.2) :
    ∃ L R : {P : Piece // P ∈ full} → OverlayFace full,
      ∀ (front : List Piece) (hsub : front ⊆ full) (hn : front.Nodup)
        (below : OverlayFace full → Bool)
        (hF : ∀ P : {P : Piece // P ∈ full},
          P.val ∈ front ↔ below (L P) ≠ below (R P))
        (sample : OverlayFace full → GeoPlane) (hSample : ∀ U, sample U ∈ U.val)
        {x y : OverlayFace full}, (OverlayFace.dual full).Adj x y →
          FrontierDualStep d front (sample x) (sample y) (decide (below x ≠ below y)) := by
  classical
  let P := {p : Piece // p ∈ full}
  have pair (p : P) := atomic_facePair_all_windows clean d hd hlev p.val p.property
  let L (p : P) := (pair p).choose
  let R (p : P) := (pair p).choose_spec.choose
  refine ⟨L,R,?_⟩
  intro front hsub hn below hF sample hSample x y hxy
  obtain ⟨_,d',W,hW⟩ := hxy
  let p : P := ⟨(W.a,W.b),W.piece_mem⟩
  have hpair := (pair p).choose_spec.choose_spec d' W rfl rfl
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
  have sp := (pair p).choose_spec.choose_spec d K hK.1 hK.2.1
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
#print axioms Q23.Repair.overlay_frontier_steps
