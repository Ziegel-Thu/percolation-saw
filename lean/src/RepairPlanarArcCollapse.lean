import RepairPlane
import Mathlib.Topology.Order.IntermediateValue

open Set
namespace Q23.Repair

noncomputable section

/-- A positive ramp used to collapse exactly a bounded interval. -/
def collapseRamp (B x : ℝ) : ℝ := max 0 (min x (B*(x-1)/(B-1)))

/-- This is the identity outside the interval with radius B, zero
on [-1,1], and strictly increasing on each outside piece. -/
def collapseHorizontal (B x : ℝ) : ℝ := collapseRamp B x - collapseRamp B (-x)

private theorem ramp_zero {B x : ℝ} (hB : 1 < B) (hx : x ≤ 1) : collapseRamp B x = 0 := by
  have h₀ : 0 ≤ B := by linarith
  have hd : 0 ≤ B-1 := by linarith
  have h : B*(x-1)/(B-1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₀ (by linarith)) hd
  unfold collapseRamp
  exact max_eq_left ((min_le_right _ _).trans h)

private theorem ramp_eq_id {B x : ℝ} (hB : 1 < B) (hx : B ≤ x) : collapseRamp B x = x := by
  have h : x ≤ B*(x-1)/(B-1) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
  unfold collapseRamp
  rw [min_eq_left h,max_eq_right (by linarith)]

private theorem ramp_mono {B : ℝ} (hB : 1 < B) : Monotone (collapseRamp B) := by
  intro x y h
  unfold collapseRamp
  exact max_le_max le_rfl (min_le_min h ((div_le_div_iff_of_pos_right (by linarith)).mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (by linarith))))

private theorem ramp_pos {B x : ℝ} (hB : 1 < B) (hx : 1 < x) : 0 < collapseRamp B x := by
  have h : 0 < B*(x-1)/(B-1) := div_pos
    (mul_pos (by linarith) (by linarith)) (by linarith)
  unfold collapseRamp
  exact (lt_min (by linarith) h).trans_le (le_max_right _ _)

private theorem ramp_strict_to_right {B x y : ℝ} (hB : 1 < B) (hxy : x < y) (hy : 1 < y) :
    collapseRamp B x < collapseRamp B y := by
  have h : min x (B*(x-1)/(B-1)) < min y (B*(y-1)/(B-1)) :=
    min_lt_min hxy ((div_lt_div_iff_of_pos_right (by linarith)).mpr
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy 1) (by linarith)))
  unfold collapseRamp at *
  exact (max_lt_iff.mpr ⟨ramp_pos hB hy,h.trans_le (le_max_right _ _)⟩)

theorem collapseHorizontal_zero {B x : ℝ} (hB : 1 < B) (hx : x ∈ Icc (-1) 1) :
    collapseHorizontal B x = 0 := by
  unfold collapseHorizontal
  rw [ramp_zero hB hx.2,ramp_zero hB (by linarith [hx.1]),sub_self]

theorem collapseHorizontal_eq_self {B x : ℝ} (hB : 1 < B) (hx : B ≤ |x|) :
    collapseHorizontal B x = x := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h] at hx
    unfold collapseHorizontal
    rw [ramp_eq_id hB hx,ramp_zero hB (by linarith),sub_zero]
  · rw [abs_of_neg h] at hx
    unfold collapseHorizontal
    rw [ramp_zero hB (by linarith),ramp_eq_id hB hx,zero_sub,neg_neg]

theorem collapseHorizontal_mono {B : ℝ} (hB : 1 < B) : Monotone (collapseHorizontal B) := by
  intro x y hxy
  unfold collapseHorizontal
  exact sub_le_sub (ramp_mono hB hxy) (ramp_mono hB (neg_le_neg hxy))

private theorem collapseHorizontal_lt_of_outside
    {B x y : ℝ} (hB : 1 < B) (hxy : x < y) (h : x < -1 ∨ 1 < y) :
    collapseHorizontal B x < collapseHorizontal B y := by
  unfold collapseHorizontal
  rcases h with hx|hy
  · have hm := ramp_mono hB hxy.le
    have hs := ramp_strict_to_right hB (neg_lt_neg hxy) (show 1 < -x by linarith)
    linarith
  · have hm := ramp_mono hB (neg_le_neg hxy.le)
    have hs := ramp_strict_to_right hB hxy hy
    linarith

theorem collapseHorizontal_fiber {B x y : ℝ} (hB : 1 < B) :
    collapseHorizontal B x = collapseHorizontal B y ↔
      x = y ∨ (x ∈ Icc (-1) 1 ∧ y ∈ Icc (-1) 1) := by
  have compare (a b : ℝ) (hab : a < b) (he : collapseHorizontal B a = collapseHorizontal B b) :
      a ∈ Icc (-1) 1 ∧ b ∈ Icc (-1) 1 := by
    have hn : ¬ (a < -1 ∨ 1 < b) := fun h => (collapseHorizontal_lt_of_outside hB hab h).ne he
    push Not at hn
    exact ⟨⟨hn.1,hab.le.trans hn.2⟩,⟨hn.1.trans hab.le,hn.2⟩⟩
  constructor
  · intro h
    rcases lt_trichotomy x y with hl|he|hr
    · exact Or.inr (compare x y hl h)
    · exact Or.inl he
    · exact Or.inr (compare y x hr h.symm).symm
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    · rw [collapseHorizontal_zero hB hx,collapseHorizontal_zero hB hy]

theorem continuous_collapseHorizontal (B : ℝ) : Continuous (collapseHorizontal B) := by
  have hRamp : Continuous (collapseRamp B) := by
    unfold collapseRamp
    exact continuous_const.max (continuous_id.min
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))
  unfold collapseHorizontal
  exact hRamp.sub (hRamp.comp continuous_neg)

/-- A rectangle-supported surjection whose only nonsingleton fiber is
the horizontal modeled arc Icc(-1,1) × {0}. -/
def collapsePlane (B H : ℝ) (p : Plane) : Plane :=
  let u := min 1 (|p.2| / H)
  (u*p.1 + (1-u)*collapseHorizontal B p.1,p.2)

def horizontalCollapseArc : Set Plane := {p | p.1 ∈ Icc (-1) 1 ∧ p.2 = 0}

theorem continuous_collapsePlane (B H : ℝ) : Continuous (collapsePlane B H) := by
  have hU : Continuous (fun p : Plane => min 1 (|p.2| / H)) :=
    continuous_const.min ((continuous_abs.comp continuous_snd).div_const _)
  exact ((hU.mul continuous_fst).add ((continuous_const.sub hU).mul
    ((continuous_collapseHorizontal B).comp continuous_fst))).prodMk continuous_snd

theorem collapsePlane_eq_self {B H : ℝ} (hB : 1 < B) (hH : 0 < H) (p : Plane)
    (h : B ≤ |p.1| ∨ H ≤ |p.2|) : collapsePlane B H p = p := by
  apply Prod.ext
  · change min 1 (|p.2|/H)*p.1 + (1-min 1 (|p.2|/H))*collapseHorizontal B p.1 = p.1
    rcases h with h|h
    · rw [collapseHorizontal_eq_self hB h]; ring
    · rw [min_eq_left ((le_div_iff₀ hH).mpr (by simpa using h))]
      ring
  · rfl

theorem collapsePlane_surjective {B H : ℝ} (hB : 1 < B) (hH : 0 < H) :
    Function.Surjective (collapsePlane B H) := by
  intro z
  let A := max B |z.1|
  let f : ℝ → ℝ := fun x => (collapsePlane B H (x,z.2)).1
  have hA : 0 ≤ A := by dsimp [A]; linarith [le_max_left B |z.1|]
  have hF : Continuous f :=
    continuous_fst.comp ((continuous_collapsePlane B H).comp (continuous_id.prodMk continuous_const))
  have hform {x : ℝ} (hx : B ≤ |x|) : f x = x :=
    congrArg Prod.fst (collapsePlane_eq_self hB hH (x,z.2) (Or.inl hx))
  have left : f (-A) = -A := hform (by rw [abs_neg,abs_of_nonneg hA]; exact le_max_left _ _)
  have right : f A = A := hform (by rw [abs_of_nonneg hA]; exact le_max_left _ _)
  have hz : z.1 ∈ Icc (f (-A)) (f A) := by
    rw [left,right]
    exact ⟨(neg_abs_le z.1).trans' (neg_le_neg (le_max_right B |z.1|)),
      (le_abs_self z.1).trans (le_max_right _ _)⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -A ≤ A by linarith) hF.continuousOn hz
  exact ⟨(x,z.2),Prod.ext hx rfl⟩

theorem collapsePlane_fiber {B H : ℝ} (hB : 1 < B) (hH : 0 < H) (p q : Plane) :
    collapsePlane B H p = collapsePlane B H q ↔
      p = q ∨ (p ∈ horizontalCollapseArc ∧ q ∈ horizontalCollapseArc) := by
  constructor
  · intro hpq
    have hsy : p.2 = q.2 := by
      change (collapsePlane B H p).2 = (collapsePlane B H q).2
      exact congrArg Prod.snd hpq
    have hfx := congrArg Prod.fst hpq
    let u := min (1:ℝ) (|p.2|/H)
    change u*p.1+(1-u)*collapseHorizontal B p.1 =
      min 1 (|q.2|/H)*q.1+(1-min 1 (|q.2|/H))*collapseHorizontal B q.1 at hfx
    rw [← hsy] at hfx
    change u*p.1+(1-u)*collapseHorizontal B p.1 = u*q.1+(1-u)*collapseHorizontal B q.1 at hfx
    by_cases hz : p.2 = 0
    · have hu : u = 0 := by simp [u,hz]
      rw [hu,zero_mul,zero_mul,sub_zero,one_mul,one_mul,zero_add,zero_add] at hfx
      rcases (collapseHorizontal_fiber hB).mp hfx with h|h
      · exact Or.inl (Prod.ext h hsy)
      · exact Or.inr ⟨⟨h.1,hz⟩,⟨h.2,hsy.symm.trans hz⟩⟩
    · have hup : 0 < u := lt_min zero_lt_one (div_pos (abs_pos.mpr hz) hH)
      have huc : 0 ≤ 1-u := sub_nonneg.mpr (min_le_left _ _)
      have mono : StrictMono (fun x : ℝ => u*x+(1-u)*collapseHorizontal B x) := by
        intro a b h
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hup)
          (mul_le_mul_of_nonneg_left (collapseHorizontal_mono hB h.le) huc)
      exact Or.inl (Prod.ext (mono.injective hfx) hsy)
  · rintro (rfl|⟨hp,hq⟩)
    · rfl
    · apply Prod.ext
      · change min 1 (|p.2|/H)*p.1 + (1 - min 1 (|p.2|/H))*collapseHorizontal B p.1 =
          min 1 (|q.2|/H)*q.1 + (1 - min 1 (|q.2|/H))*collapseHorizontal B q.1
        simp [hp.2,hq.2,collapseHorizontal_zero hB hp.1,collapseHorizontal_zero hB hq.1]
      · exact hp.2.trans hq.2.symm

#print axioms collapsePlane_fiber
#print axioms collapsePlane_eq_self
#print axioms continuous_collapsePlane
#print axioms collapsePlane_surjective
end
end Q23.Repair
