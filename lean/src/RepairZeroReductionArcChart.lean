import RepairDrawnCycleJordan
import RepairFiniteArcCollapse
import RepairSchoenfliesInside
import Schoenflies.MatchedArc
import Schoenflies.TwoArcs
import Mathlib.Topology.MetricSpace.Thickening

open Set Metric
namespace Q23.Repair

local notation "E" => Schoenflies.Plane
local notation "I" => (Set.Icc (0 : ℝ) 1)
private noncomputable abbrev F := Q23.External.planeHomeomorph

private theorem exists_complementary_arc {C P : Set E} {p q : E}
    (hC : Schoenflies.IsJordanCurve C) (hP : Schoenflies.IsArcBetween P p q)
    (hpq : p ≠ q) (hPC : P ⊆ C) :
    ∃ A, Schoenflies.IsArcBetween A q p ∧
      ∀ z ∈ P, z ∈ A → z = p ∨ z = q := by
  obtain ⟨A,B,hA,hB,hcov,hmeet⟩ :=
    hC.two_arcs (hPC hP.left_mem) (hPC hP.right_mem) hpq
  have hp' : IsPreconnected (P \ {p,q}) := hP.isPreconnected_diff
  have hsub : P \ {p,q} ⊆ A ∪ B := hcov ▸ (sdiff_subset.trans hPC)
  have hside : P \ {p,q} ⊆ A ∨ P \ {p,q} ⊆ B := by
    by_contra hh
    rw [not_or] at hh
    obtain ⟨x,hx,hxA⟩ := Set.not_subset.mp hh.1
    obtain ⟨y,hy,hyB⟩ := Set.not_subset.mp hh.2
    have closed_arc {Z : Set E} (h : Schoenflies.IsArcBetween Z p q) : IsClosed Z := by
      obtain ⟨f,hf,_,rfl,_,_⟩ := h
      exact (Schoenflies.isCompact_I.image_of_continuousOn hf).isClosed
    obtain ⟨z,hz,hAB⟩ := isPreconnected_closed_iff.mp hp' A B
      (closed_arc hA) (closed_arc hB) hsub
      ⟨y,hy,(hsub hy).resolve_right hyB⟩ ⟨x,hx,(hsub hx).resolve_left hxA⟩
    exact hz.2 (hmeet ▸ hAB)
  have extend (Z : Set E) (hZ : Schoenflies.IsArcBetween Z p q)
      (hs : P \ {p,q} ⊆ Z) : P ⊆ Z := by
    intro x hx
    by_cases hh : x ∈ ({p,q} : Set E)
    · rcases hh with rfl | rfl
      · exact hZ.left_mem
      · exact hZ.right_mem
    · exact hs ⟨hx,hh⟩
  rcases hside with hside | hside
  · have hPA := hP.eq_of_subset_arc hA hA (extend A hA hside) Subset.rfl
    refine ⟨B,hB.reverse,fun z hz hzB => ?_⟩
    have hh : z ∈ A ∩ B := ⟨hPA ▸ hz,hzB⟩
    rw [hmeet] at hh
    exact hh
  · have hPB := hP.eq_of_subset_arc hB hB (extend B hB hside) Subset.rfl
    refine ⟨A,hA.reverse,fun z hz hzA => ?_⟩
    have hh : z ∈ A ∩ B := ⟨hzA,hPB ▸ hz⟩
    rw [hmeet] at hh
    exact hh

private theorem arc_chart_loop_params {A P : Set E} {a b : E}
    (hP : Schoenflies.IsArcBetween P a b) (hA : Schoenflies.IsArcBetween A b a)
    (hmeet : ∀ z ∈ P, z ∈ A → z = a ∨ z = b) :
    ∃ f g : ℝ → E, Schoenflies.IsLoop (Schoenflies.concatenate f g) ∧ f '' I = P := by
  obtain ⟨f,hfc,hfi,hfr,hf0,hf1⟩ := hP
  obtain ⟨g,hgc,hgi,hgr,hg0,hg1⟩ := hA
  refine ⟨f,g,Schoenflies.IsLoop.concatenate hfc hfi hgc hgi
    (hf1.trans hg0.symm) (hg1.trans hf0.symm) ?_,hfr⟩
  simpa only [hfr,hgr,hf0,hf1] using hmeet

private theorem exists_ambient_map_upperSides {A P : Set E} {a b : E}
    (hP : Schoenflies.IsArcBetween P a b) (hA : Schoenflies.IsArcBetween A b a)
    (hmeet : ∀ z ∈ P, z ∈ A → z = a ∨ z = b) :
    ∃ T : E ≃ₜ E, T '' P = Schoenflies.sideTop ∪ Schoenflies.sideLeft := by
  obtain ⟨f,g,hfg,hf⟩ := arc_chart_loop_params hP hA hmeet
  obtain ⟨u,v,huv,hu⟩ := arc_chart_loop_params
    Schoenflies.isArcBetween_upperSides Schoenflies.isArcBetween_lowerSides
    Schoenflies.upperSides_meet_lowerSides
  obtain ⟨e,he⟩ := hfg.exists_homeomorph huv
  obtain ⟨T,hT⟩ := Schoenflies.jordan_schoenflies_of_homeomorph ⟨_,hfg,rfl⟩ ⟨_,huv,rfl⟩ e
  have htu (x : ℝ) (hx : x ∈ I) : T (f x) = u x := by
    have ht : x/2 ∈ I := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hle : x/2 ≤ 1/2 := by linarith [hx.2]
    have hEq := (hT ⟨Schoenflies.concatenate f g (x/2),mem_image_of_mem _ ht⟩).trans (he _ ht)
    simpa only [Schoenflies.concatenate_of_le hle,show 2*(x/2) = x by ring] using hEq
  refine ⟨T,?_⟩
  rw [← hf,← hu]
  ext z
  constructor
  · rintro ⟨w,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(htu x hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨f x,⟨x,hx,rfl⟩,htu x hx⟩

/-- The horizontal interval in the collapse model, with an exact orientation-
free image assertion. -/
def zeroReductionHorizontal : Set Plane := (Icc (-1 : ℝ) 1).prod {0}

/-- Closed rectangular margin around the model interval. -/
def zeroReductionArcMargin (ε : ℝ) : Set Plane :=
  (Icc (-1-ε) (1+ε)).prod (Icc (-ε) ε)

private noncomputable def upperCornerStraightener : Plane ≃ₜ Plane where
  toFun z := ((z.1+z.2)/2,(z.2-z.1)/2-1+|(z.1+z.2)/2|)
  invFun z := (z.1-(z.2+1-|z.1|),z.1+(z.2+1-|z.1|))
  left_inv z := by
    apply Prod.ext <;> dsimp <;> ring
  right_inv z := by
    have he : ((z.1-(z.2+1-|z.1|))+(z.1+(z.2+1-|z.1|)))/2 = z.1 := by ring
    apply Prod.ext
    · exact he
    · dsimp
      rw [he]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem upperCornerStraightener_image_upper :
    upperCornerStraightener '' (F '' (Schoenflies.sideTop ∪ Schoenflies.sideLeft)) =
      zeroReductionHorizontal := by
  ext z
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    change ((w 0+w 1)/2,(w 1-w 0)/2-1+|(w 0+w 1)/2|) ∈ zeroReductionHorizontal
    rcases hw with hw | hw
    · obtain ⟨h1,h0⟩ := Schoenflies.mem_sideTop.mp hw
      rw [h1]
      obtain ⟨hlo,hhi⟩ := abs_le.mp h0
      refine ⟨⟨by linarith,by linarith⟩,?_⟩
      change (1-w 0)/2-1+|(w 0+1)/2| = 0
      rw [abs_of_nonneg (by linarith)]
      ring
    · obtain ⟨h0,h1⟩ := Schoenflies.mem_sideLeft.mp hw
      rw [h0]
      obtain ⟨hlo,hhi⟩ := abs_le.mp h1
      refine ⟨⟨by linarith,by linarith⟩,?_⟩
      change (w 1 - -1)/2-1+|(-1+w 1)/2| = 0
      rw [abs_of_nonpos (by linarith)]
      ring
  · rintro ⟨⟨hlo,hhi⟩,hz⟩
    change z.2 = 0 at hz
    refine ⟨upperCornerStraightener.symm z, ?_,upperCornerStraightener.apply_symm_apply z⟩
    refine ⟨F.symm (upperCornerStraightener.symm z), ?_,F.apply_symm_apply _⟩
    have hx0 : F.symm (upperCornerStraightener.symm z) 0 = z.1-(z.2+1-|z.1|) := by
      have h := Q23.External.planeHomeomorph_fst (F.symm (upperCornerStraightener.symm z))
      change (F (F.symm (upperCornerStraightener.symm z))).1 = _ at h
      rw [F.apply_symm_apply] at h
      exact h.symm
    have hx1 : F.symm (upperCornerStraightener.symm z) 1 = z.1+(z.2+1-|z.1|) := by
      have h := Q23.External.planeHomeomorph_snd (F.symm (upperCornerStraightener.symm z))
      change (F (F.symm (upperCornerStraightener.symm z))).2 = _ at h
      rw [F.apply_symm_apply] at h
      exact h.symm
    by_cases h : 0 ≤ z.1
    · left
      rw [Schoenflies.mem_sideTop,hx0,hx1]
      simp only [hz,abs_of_nonneg h]
      constructor
      · ring
      · apply abs_le.mpr
        constructor <;> linarith
    · right
      have hn : z.1 ≤ 0 := (not_le.mp h).le
      rw [Schoenflies.mem_sideLeft,hx0,hx1]
      simp only [hz,abs_of_nonpos hn]
      constructor
      · ring
      · apply abs_le.mpr
        constructor <;> linarith

/-- An arbitrary prescribed compact subarc of a Jordan boundary admits a
global straightening chart. This is a chart only; finite supported
operations in its image are transferred by conjugation. -/
theorem JordanDisk.exists_arc_straightening (D : JordanDisk) {P : Set Plane} {p q : Plane}
    (hP : Schoenflies.IsArcBetween (F ⁻¹' P) (F.symm p) (F.symm q))
    (hne : p ≠ q) (hsub : P ⊆ D.boundary) :
    ∃ L : Plane ≃ₜ Plane, L '' P = zeroReductionHorizontal := by
  obtain ⟨A,hA,hm⟩ := exists_complementary_arc D.boundary_isJordanCurve hP
    (fun h => hne (F.symm.injective h)) (preimage_mono hsub)
  obtain ⟨T,hT⟩ := exists_ambient_map_upperSides hP hA hm
  refine ⟨F.symm.trans (T.trans (F.trans upperCornerStraightener)),?_⟩
  change (upperCornerStraightener ∘ F ∘ T ∘ F.symm) '' P = _
  simp only [Set.image_comp,Homeomorph.image_symm,hT]
  exact upperCornerStraightener_image_upper

/-- The max metric on the product plane makes the entire closed margin
rectangle lie in the closed epsilon neighborhood of the model interval. -/
theorem zeroReductionArcMargin_subset_cthickening (ε : ℝ) :
    zeroReductionArcMargin ε ⊆ cthickening ε zeroReductionHorizontal := by
  intro z hz
  obtain ⟨hzx,hzy⟩ := hz
  change -1-ε ≤ z.1 ∧ z.1 ≤ 1+ε at hzx
  change -ε ≤ z.2 ∧ z.2 ≤ ε at hzy
  let x := max (-1 : ℝ) (min 1 z.1)
  have hxr : x ∈ Icc (-1:ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  apply mem_cthickening_of_dist_le z (x,0) ε zeroReductionHorizontal ⟨hxr,rfl⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  refine ⟨abs_le.mpr ?_, abs_le.mpr (by simpa only [sub_zero] using hzy)⟩
  dsimp [x]
  constructor
  · have hx : max (-1 : ℝ) (min 1 z.1) ≤ z.1 + ε :=
      max_le (by linarith [hzx.1]) (le_trans (min_le_right _ _) (by linarith [hzy.1,hzy.2]))
    linarith
  · have hx : z.1 - ε ≤ min (1 : ℝ) z.1 :=
      le_min (by linarith [hzx.2]) (by linarith [hzy.1,hzy.2])
    have hh := hx.trans (le_max_right (-1 : ℝ) (min 1 z.1))
    linarith

/-- Straightening chart with a closed model rectangle inside the image of
any prescribed open neighborhood of the original compact arc. -/
theorem JordanDisk.exists_arc_straightening_margin (D : JordanDisk) {P U : Set Plane}
    {p q : Plane} (hP : Schoenflies.IsArcBetween (F ⁻¹' P) (F.symm p) (F.symm q))
    (hne : p ≠ q) (hsub : P ⊆ D.boundary) (hU : IsOpen U) (hPU : P ⊆ U) :
    ∃ L : Plane ≃ₜ Plane, ∃ ε > 0,
      L '' P = zeroReductionHorizontal ∧ L ⁻¹' (zeroReductionArcMargin ε) ⊆ U := by
  obtain ⟨L,hL⟩ := D.exists_arc_straightening hP hne hsub
  have hCompact : IsCompact zeroReductionHorizontal :=
    isCompact_Icc.prod isCompact_singleton
  have hIm : zeroReductionHorizontal ⊆ L '' U := hL ▸ image_mono hPU
  obtain ⟨ε,hε,hεsub⟩ := hCompact.exists_cthickening_subset_open (L.isOpenMap U hU) hIm
  refine ⟨L,ε,hε,hL,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hεsub (zeroReductionArcMargin_subset_cthickening ε hx)
  exact L.injective hxy ▸ hy

/-- Consumer form for a physical nontrivial branch path lying on a genuine
drawn Jordan boundary. The open support can exclude all other branches and
all protected points without imposing any smoothness on the drawing. -/
theorem LocalDrawing.exists_branch_arc_chart {G : FiniteMultigraph} (d : LocalDrawing G)
    (D : JordanDisk) (p : GraphPath G) (hp : 0 < p.length) (hl : p.edgeSet ⊆ d.localEdges)
    (hsub : d.pathImage p ⊆ D.boundary) {U : Set Plane}
    (hU : IsOpen U) (hPU : d.pathImage p ⊆ U) :
    ∃ L : Plane ≃ₜ Plane, ∃ ε > 0,
      L '' d.pathImage p = zeroReductionHorizontal ∧ L ⁻¹' (zeroReductionArcMargin ε) ⊆ U := by
  have hne : d.vertexPoint p.start ≠ d.vertexPoint p.finish := by
    intro h
    have hh := congrArg Fin.val (p.vertex_injective (d.vertex_injective h))
    change 0 = p.length at hh
    omega
  exact D.exists_arc_straightening_margin (d.drawn_path_schoenflies_arc p hp hl) hne hsub hU hPU

/-- Graph-support form used for a nontrivial physical zero component
contained in one of the original circles. -/
theorem EmbeddedJordanCycle.exists_physical_branch_arc_chart
    {G : FiniteMultigraph} {d : LocalDrawing G} (C : EmbeddedJordanCycle d)
    (p : GraphPath G) (hp : 0 < p.length)
    (hv : p.vertexSet ⊆ C.cycle.vertexSet) (he : p.edgeSet ⊆ C.cycle.edgeSet)
    {U : Set Plane} (hU : IsOpen U) (hPU : d.pathImage p ⊆ U) :
    ∃ L : Plane ≃ₜ Plane, ∃ ε > 0,
      L '' d.pathImage p = zeroReductionHorizontal ∧ L ⁻¹' (zeroReductionArcMargin ε) ⊆ U := by
  apply d.exists_branch_arc_chart C.disk p hp (he.trans C.edges_local) ?_ hU hPU
  rw [← C.image_eq_boundary]
  rintro x (⟨v,hv',hEq⟩ | hx)
  · exact Or.inl ⟨v,hv hv',hEq⟩
  · obtain ⟨e,h⟩ := mem_iUnion.mp hx
    obtain ⟨he',heq⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he he',heq⟩⟩)

/-- The model and the straightening chart compose to collapse a single
physical branch, supported in any specified open neighborhood of its trace. -/
theorem EmbeddedJordanCycle.exists_supported_branch_collapse
    {G : FiniteMultigraph} {d : LocalDrawing G} (C : EmbeddedJordanCycle d)
    (p : GraphPath G) (hp : 0 < p.length)
    (hv : p.vertexSet ⊆ C.cycle.vertexSet) (he : p.edgeSet ⊆ C.cycle.edgeSet)
    {U : Set Plane} (hU : IsOpen U) (hPU : d.pathImage p ⊆ U) :
    ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ x ∉ U, f x = x) ∧
      ∀ x y, f x = f y ↔ x = y ∨ x ∈ d.pathImage p ∧ y ∈ d.pathImage p := by
  obtain ⟨L,ε,hε,hL,hMargin⟩ := C.exists_physical_branch_arc_chart p hp hv he hU hPU
  have heq : (-(1+ε) : ℝ) = -1-ε := by ring
  exact exists_collapse_of_arc_chart L hL ε hε (by rw [heq]; exact hMargin)

#print axioms JordanDisk.exists_arc_straightening
#print axioms JordanDisk.exists_arc_straightening_margin
#print axioms LocalDrawing.exists_branch_arc_chart
#print axioms EmbeddedJordanCycle.exists_physical_branch_arc_chart
#print axioms EmbeddedJordanCycle.exists_supported_branch_collapse
end Q23.Repair
