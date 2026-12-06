import RepairCombingCutDualWindowsStable

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

noncomputable def atomicWindowAt {full : List Piece}
    (clean : CleanAtomicOverlay full) (dir : GeoPlane)
    (hd : Schoenflies.Plane.IsDirection dir)
    (hlev : ∀ P ∈ full, hgt dir P.1 ≠ hgt dir P.2)
    (P : Piece) (hP : P ∈ full) (x : openSegment ℝ P.1 P.2) :
    {W : EdgeSideWindow full dir // W.a = P.1 ∧ W.b = P.2 ∧ W.p = x.val} := by
  classical
  have hu : ∀ q ∈ full, q ≠ (P.1,P.2) → x.val ∉ q.seg := by
    intro q hq h
    exact Set.disjoint_left.mp (clean.interiors_avoid P hP q hq (by simpa [eq_comm] using h))
      x.property
  have hw := exists_edgeSideWindow full dir P.1 P.2 x.val
    hd hlev clean.nodup (by simpa using hP) x.property hu
  exact ⟨hw.choose,hw.choose_spec⟩

/-- The selected positive and negative components of a real
atomic piece are locally constant as its crossing point moves
through the open segment. -/
theorem atomic_facePair_locallyConstant {full : List Piece}
    (clean : CleanAtomicOverlay full) (dir : GeoPlane)
    (hd : Schoenflies.Plane.IsDirection dir)
    (hlev : ∀ P ∈ full, hgt dir P.1 ≠ hgt dir P.2)
    (P : Piece) (hP : P ∈ full) :
    IsLocallyConstant (fun x : openSegment ℝ P.1 P.2 =>
      let W := (atomicWindowAt clean dir hd hlev P hP x).val
      (OverlayFace.minus W,OverlayFace.plus W)) := by
  classical
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  let W := (atomicWindowAt clean dir hd hlev P hP x).val
  have hW : W.a = P.1 ∧ W.b = P.2 ∧ W.p = x.val :=
    (atomicWindowAt clean dir hd hlev P hP x).property
  obtain ⟨ε,hε,hB⟩ := W.exists_isolating_halfball
  refine ⟨ball x ε,isOpen_ball,mem_ball_self hε,?_⟩
  intro y hy
  let K := (atomicWindowAt clean dir hd hlev P hP y).val
  have hK : K.a = P.1 ∧ K.b = P.2 ∧ K.p = y.val :=
    (atomicWindowAt clean dir hd hlev P hP y).property
  let φ := windowSide P.1 P.2 dir
  have hφ : 0 < φ dir := windowSide_pos (hlev P hP)
  have hclose : K.p ∈ ball W.p ε := by rw [hW.2.2,hK.2.2]; exact hy
  have hφeq : φ K.p = φ W.p := by
    rw [hW.2.2,hK.2.2]
    apply windowSide_level
    exact (atomicSide_eq_of_mem _ _ _ (openSegment_subset_segment ℝ _ _ y.property)).trans
      (atomicSide_eq_of_mem _ _ _ (openSegment_subset_segment ℝ _ _ x.property)).symm
  have hgeom : ∀ z ∈ ball W.p ε, z ∈ cover full → φ z = φ W.p := by
    intro z hz hc
    apply windowSide_level
    simpa only [hW.1,hW.2.1] using hB z hz hc
  have h := (align_edgeSideWindows W K φ hφ hφ.ne' hclose hφeq hgeom).1 hφ
  exact Prod.ext h.1 h.2

/-- Pick the two real face components at a canonical midpoint of each
piece; every other directed window on that piece has this same pair,
possibly reversed if its ray direction reverses the normal. -/
theorem atomic_facePair_all_windows {full : List Piece}
    (clean : CleanAtomicOverlay full) (dir : GeoPlane)
    (hd : Schoenflies.Plane.IsDirection dir)
    (hlev : ∀ P ∈ full, hgt dir P.1 ≠ hgt dir P.2)
    (P : Piece) (hP : P ∈ full) :
    ∃ (L R : OverlayFace full), ∀ (w : GeoPlane) (K : EdgeSideWindow full w),
      K.a = P.1 → K.b = P.2 →
      (OverlayFace.minus K = L ∧ OverlayFace.plus K = R) ∨
      (OverlayFace.minus K = R ∧ OverlayFace.plus K = L) := by
  classical
  let A := openSegment ℝ P.1 P.2
  let M : A := ⟨midpoint ℝ P.1 P.2, midpoint_mem_openSegment _ _⟩
  let W₀ := (atomicWindowAt clean dir hd hlev P hP M).val
  refine ⟨OverlayFace.minus W₀,OverlayFace.plus W₀,?_⟩
  intro w K hKa hKb
  have hp : K.p ∈ A := by simpa only [A,← hKa,← hKb] using K.on_edge
  let x : A := ⟨K.p,hp⟩
  let W := (atomicWindowAt clean dir hd hlev P hP x).val
  have hW : W.a = P.1 ∧ W.b = P.2 ∧ W.p = K.p :=
    (atomicWindowAt clean dir hd hlev P hP x).property
  letI : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp
    ((convex_openSegment (𝕜 := ℝ) P.1 P.2).isPreconnected)
  have hf := atomic_facePair_locallyConstant clean dir hd hlev P hP
  have hh : (OverlayFace.minus W,OverlayFace.plus W) =
      (OverlayFace.minus W₀,OverlayFace.plus W₀) :=
    hf.apply_eq_of_preconnectedSpace x M
  obtain ⟨ε,hε,hB⟩ := W.exists_isolating_halfball
  let φ := windowSide P.1 P.2 dir
  have hφ : 0 < φ dir := windowSide_pos (hlev P hP)
  have hv : φ w ≠ 0 := windowSide_ne_zero (by simpa only [hKa,hKb] using K.nonlevel)
  have hclose : K.p ∈ ball W.p ε := by rw [hW.2.2]; exact mem_ball_self hε
  have hsame : φ K.p = φ W.p := by rw [hW.2.2]
  have hg : ∀ z ∈ ball W.p ε, z ∈ cover full → φ z = φ W.p := by
    intro z hz hc
    apply windowSide_level
    simpa only [hW.1,hW.2.1] using hB z hz hc
  obtain ⟨hh₁,hh₂⟩ := align_edgeSideWindows W K φ hφ hv hclose hsame hg
  rcases lt_or_gt_of_ne hv with hn|hp'
  · obtain ⟨hl,hr⟩ := hh₂ hn
    exact Or.inr ⟨hl.trans (congrArg Prod.snd hh),hr.trans (congrArg Prod.fst hh)⟩
  · obtain ⟨hl,hr⟩ := hh₁ hp'
    exact Or.inl ⟨hl.trans (congrArg Prod.fst hh),hr.trans (congrArg Prod.snd hh)⟩

end Q23.Repair
#print axioms Q23.Repair.atomic_facePair_all_windows
