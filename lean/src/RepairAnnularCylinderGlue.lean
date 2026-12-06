import RepairAnnularCollarDisks

open Set
namespace Q23.Repair.AnnularSlit
noncomputable section

/-- Continuous and injective angular and height coordinates on a closed
annulus. Height zero and one are assigned to the physical outer and inner
circles. The chart itself chooses one shared circular orientation. -/
structure SignedAnnulusChart (O I : JordanDisk) where
  coord : Plane → Circle × ℝ
  cont : ContinuousOn coord (closedAnnulus O I)
  inj : Set.InjOn coord (closedAnnulus O I)
  height : ∀ p ∈ closedAnnulus O I, 0 ≤ (coord p).2 ∧ (coord p).2 ≤ 1
  outer_height : ∀ p ∈ O.boundary, (coord p).2 = 0
  inner_height : ∀ p ∈ I.boundary, (coord p).2 = 1

/-- Two marked rectangular disk charts, with the same geometric collars
on the glued vertical sides. The seam equations are both directions:
matching physical seam points and matching rectangle parameters. -/
structure RectangularAnnulusCharts (O I W V : JordanDisk) where
  left : Plane → ℝ × ℝ
  right : Plane → ℝ × ℝ
  cover : W.closedDisk ∪ V.closedDisk = closedAnnulus O I
  left_cont : ContinuousOn left W.closedDisk
  right_cont : ContinuousOn right V.closedDisk
  left_inj : Set.InjOn left W.closedDisk
  right_inj : Set.InjOn right V.closedDisk
  left_bounds : ∀ p ∈ W.closedDisk,
    0 ≤ (left p).1 ∧ (left p).1 ≤ Real.pi ∧ 0 ≤ (left p).2 ∧ (left p).2 ≤ 1
  right_bounds : ∀ p ∈ V.closedDisk,
    Real.pi ≤ (right p).1 ∧ (right p).1 ≤ 2*Real.pi ∧ 0 ≤ (right p).2 ∧ (right p).2 ≤ 1
  agree : ∀ p ∈ W.closedDisk ∩ V.closedDisk,
    Circle.exp (left p).1 = Circle.exp (right p).1 ∧ (left p).2 = (right p).2
  seam_pi : ∀ p ∈ W.closedDisk, ∀ q ∈ V.closedDisk,
    (left p).1 = Real.pi → (right q).1 = Real.pi → (left p).2 = (right q).2 → p = q
  seam_zero : ∀ p ∈ W.closedDisk, ∀ q ∈ V.closedDisk,
    (left p).1 = 0 → (right q).1 = 2*Real.pi → (left p).2 = (right q).2 → p = q
  outer_all : O.boundary ⊆ W.closedDisk ∪ V.closedDisk
  inner_all : I.boundary ⊆ W.closedDisk ∪ V.closedDisk
  outer_left : ∀ p ∈ O.boundary ∩ W.closedDisk, (left p).2 = 0
  outer_right : ∀ p ∈ O.boundary ∩ V.closedDisk, (right p).2 = 0
  inner_left : ∀ p ∈ I.boundary ∩ W.closedDisk, (left p).2 = 1
  inner_right : ∀ p ∈ I.boundary ∩ V.closedDisk, (right p).2 = 1

private theorem exp_eq_on_halves {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Real.pi)
    (hy : Real.pi ≤ y) (hy' : y ≤ 2*Real.pi) (h : Circle.exp x = Circle.exp y) :
    (x = Real.pi ∧ y = Real.pi) ∨ (x = 0 ∧ y = 2*Real.pi) := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  have hp := Real.pi_pos
  have lm : (-1 : ℤ) ≤ m := by
    by_contra! hn
    have hm' : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
    have hh := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*Real.pi by positivity)
    linarith
  have um : m ≤ 0 := by
    by_contra! hn
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*Real.pi by positivity)
    linarith
  have hh : m = 0 ∨ m = -1 := by omega
  rcases hh with rfl | rfl
  · simp at hm
    exact Or.inl ⟨by linarith,by linarith⟩
  · simp at hm
    exact Or.inr ⟨by linarith,by linarith⟩

private theorem exp_inj_half {x y l : ℝ} (hxl : l ≤ x) (hxu : x ≤ l+Real.pi)
    (hyl : l ≤ y) (hyu : y ≤ l+Real.pi) (h : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  have hp := Real.pi_pos
  have hzero : m = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have hM := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*Real.pi by positivity)
      linarith
    · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
      have hM := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*Real.pi by positivity)
      linarith
  rwa [hzero,Int.cast_zero,zero_mul,add_zero] at hm

/-- Glue two genuine marked square charts into an injective common
angular cylinder chart. The use of exp is precisely what identifies
only the two matching copies of the seam, including the full-turn seam. -/
def RectangularAnnulusCharts.toSigned {O I W V : JordanDisk}
    (S : RectangularAnnulusCharts O I W V) : SignedAnnulusChart O I := by
  classical
  let gL (p : Plane) := (Circle.exp (S.left p).1,(S.left p).2)
  let gR (p : Plane) := (Circle.exp (S.right p).1,(S.right p).2)
  let g := fun p => if p ∈ W.closedDisk then gL p else gR p
  have hL : EqOn g gL W.closedDisk := by intro p hp; simp [g,hp]
  have hR : EqOn g gR V.closedDisk := by
    intro p hp
    by_cases hl : p ∈ W.closedDisk
    · rw [hL hl]
      exact Prod.ext (S.agree p ⟨hl,hp⟩).1 (S.agree p ⟨hl,hp⟩).2
    · simp [g,hl]
  have hinjL : InjOn gL W.closedDisk := by
    intro p hp q hq h
    have pb := S.left_bounds p hp
    have qb := S.left_bounds q hq
    exact S.left_inj hp hq (Prod.ext (exp_inj_half pb.1 (by simpa using pb.2.1) qb.1
      (by simpa using qb.2.1) (congrArg Prod.fst h)) (congrArg (fun z : Circle × ℝ => z.2) h))
  have hinjR : InjOn gR V.closedDisk := by
    intro p hp q hq h
    have pb := S.right_bounds p hp
    have qb := S.right_bounds q hq
    exact S.right_inj hp hq (Prod.ext (exp_inj_half pb.1 (by have := pb.2.1; linarith) qb.1
      (by have := qb.2.1; linarith) (congrArg Prod.fst h)) (congrArg (fun z : Circle × ℝ => z.2) h))
  have hcross (p : Plane) (hp : p ∈ W.closedDisk) (q : Plane) (hq : q ∈ V.closedDisk)
      (h : gL p = gR q) : p = q := by
    have hL := S.left_bounds p hp
    have hR := S.right_bounds q hq
    rcases exp_eq_on_halves hL.1 hL.2.1 hR.1 hR.2.1 (congrArg Prod.fst h) with hh | hh
    · exact S.seam_pi p hp q hq hh.1 hh.2 (congrArg (fun z : Circle × ℝ => z.2) h)
    · exact S.seam_zero p hp q hq hh.1 hh.2 (congrArg (fun z : Circle × ℝ => z.2) h)
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · rw [← S.cover,continuousOn_union_iff_of_isClosed W.closedDisk_isClosed V.closedDisk_isClosed]
    exact ⟨((Circle.exp.continuous.comp_continuousOn S.left_cont.fst).prodMk
      S.left_cont.snd).congr hL,((Circle.exp.continuous.comp_continuousOn S.right_cont.fst).prodMk
      S.right_cont.snd).congr hR⟩
  · rw [← S.cover]
    intro p hp q hq h
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact hinjL hp hq ((hL hp).symm.trans (h.trans (hL hq)))
    · exact hcross p hp q hq ((hL hp).symm.trans (h.trans (hR hq)))
    · exact (hcross q hq p hp ((hL hq).symm.trans (h.symm.trans (hR hp)))).symm
    · exact hinjR hp hq ((hR hp).symm.trans (h.trans (hR hq)))
  · intro p hp
    rcases (S.cover.symm ▸ hp : p ∈ W.closedDisk ∪ V.closedDisk) with h | h
    · rw [hL h]; exact (S.left_bounds p h).2.2
    · rw [hR h]; exact (S.right_bounds p h).2.2
  · intro p hp
    rcases S.outer_all hp with h | h
    · rw [hL h]; exact S.outer_left p ⟨hp,h⟩
    · rw [hR h]; exact S.outer_right p ⟨hp,h⟩
  · intro p hp
    rcases S.inner_all hp with h | h
    · rw [hL h]; exact S.inner_left p ⟨hp,h⟩
    · rw [hR h]; exact S.inner_right p ⟨hp,h⟩

/-- Feed genuine physical connectors directly to the common signed-chart
primitive; no replacement of their trajectories or endpoints occurs. -/
def SignedAnnulusChart.ofPath {O I : JordanDisk} (C : SignedAnnulusChart O I)
    {p q : Plane} (P : Path p q) (hP : ∀ t, P t ∈ closedAnnulus O I)
    (h0 : p ∈ O.boundary) (h1 : q ∈ I.boundary) : CylinderPath where
  angle := ⟨fun t => (C.coord (P t)).1, (C.cont.comp_continuous P.continuous hP).fst⟩
  height := ⟨fun t => (C.coord (P t)).2, (C.cont.comp_continuous P.continuous hP).snd⟩
  start_height := by dsimp; rw [P.source]; exact C.outer_height _ h0
  finish_height := by dsimp; rw [P.target]; exact C.inner_height _ h1
  in_height := fun t => C.height _ (hP t)

theorem SignedAnnulusChart.path_separated {O I : JordanDisk} (C : SignedAnnulusChart O I)
    {p q u v : Plane} (P : Path p q) (Q : Path u v)
    (hP : ∀ t, P t ∈ closedAnnulus O I) (hQ : ∀ t, Q t ∈ closedAnnulus O I)
    (hp : p ∈ O.boundary) (hq : q ∈ I.boundary) (hu : u ∈ O.boundary) (hv : v ∈ I.boundary)
    (hdis : Disjoint (range P) (range Q)) :
    (C.ofPath P hP hp hq).Separated (C.ofPath Q hQ hu hv) := by
  intro t s h1 h2
  exact Set.disjoint_left.mp hdis ⟨t,rfl⟩
    ⟨s,(C.inj (hP t) (hQ s) (Prod.ext h1 h2)).symm⟩

#print axioms RectangularAnnulusCharts.toSigned
#print axioms SignedAnnulusChart.path_separated
end
end Q23.Repair.AnnularSlit
