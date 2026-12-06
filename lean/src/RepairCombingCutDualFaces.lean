import RepairCombingCutDualHalfBall
import RepairCombingCutDualPathGlue
import Mathlib.Order.Interval.Set.Infinite

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- Real face components, with no combinatorial rotation or face count
built into the type. -/
def OverlayFace (full : List Piece) :=
  {S : Set GeoPlane // ∃ x ∉ cover full, S = connectedComponentIn (cover full)ᶜ x}

namespace OverlayFace

variable {full : List Piece}

def atPoint (x : GeoPlane) (hx : x ∉ cover full) : OverlayFace full :=
  ⟨connectedComponentIn (cover full)ᶜ x, x,hx,rfl⟩

theorem at_eq_of_mem {x y : GeoPlane} (hx : x ∉ cover full) (hy : y ∉ cover full)
    (h : y ∈ connectedComponentIn (cover full)ᶜ x) :
    atPoint x hx = atPoint y hy :=
  Subtype.ext (connectedComponentIn_eq h)

private theorem minus_mem {dir : GeoPlane} (W : EdgeSideWindow full dir) :
    W.p - W.t₀ • dir ∉ cover full := by
  rw [sub_eq_add_neg,← neg_smul]
  exact W.avoid _ le_rfl (by linarith [W.tpos]) (by linarith [W.tpos])

private theorem plus_mem {dir : GeoPlane} (W : EdgeSideWindow full dir) :
    W.p + W.t₀ • dir ∉ cover full :=
  W.avoid _ (by linarith [W.tpos]) le_rfl (by linarith [W.tpos])

def minus {dir : GeoPlane} (W : EdgeSideWindow full dir) : OverlayFace full :=
  atPoint _ (minus_mem W)

def plus {dir : GeoPlane} (W : EdgeSideWindow full dir) : OverlayFace full :=
  atPoint _ (plus_mem W)

theorem at_eq_minus {dir : GeoPlane} (W : EdgeSideWindow full dir) {x : GeoPlane}
    (hx : x ∉ cover full) (h : x ∈ W.minusFace) :
    atPoint x hx = minus W := (at_eq_of_mem (minus_mem W) hx h).symm

theorem at_eq_plus {dir : GeoPlane} (W : EdgeSideWindow full dir) {x : GeoPlane}
    (hx : x ∉ cover full) (h : x ∈ W.plusFace) :
    atPoint x hx = plus W := (at_eq_of_mem (plus_mem W) hx h).symm

/-- The actual dual support graph. It allows all true local geometric
windows belonging to the supplied overlay; a bridge's two equal
faces give no simple graph loop. -/
def dual (full : List Piece) : SimpleGraph (OverlayFace full) where
  Adj U V := U ≠ V ∧
    ∃ (dir : GeoPlane) (W : EdgeSideWindow full dir),
      (U = minus W ∧ V = plus W) ∨ (U = plus W ∧ V = minus W)
  symm := by
    constructor
    rintro U V ⟨hne,d,W,h⟩
    exact ⟨hne.symm,d,W,h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
  loopless.irrefl := fun _ h => h.1 rfl

theorem window_reachable {dir : GeoPlane} (W : EdgeSideWindow full dir) :
    (dual full).Reachable (minus W) (plus W) := by
  classical
  by_cases h : minus W = plus W
  · rw [h]
  · exact (show (dual full).Adj (minus W) (plus W) from
      ⟨h,dir,W,Or.inl ⟨rfl,rfl⟩⟩).reachable

theorem reachable_of_windows {dir : GeoPlane} (W : EdgeSideWindow full dir)
    {x y : GeoPlane} (hx : x ∉ cover full) (hy : y ∉ cover full)
    (hxf : x ∈ W.minusFace ∨ x ∈ W.plusFace)
    (hyf : y ∈ W.minusFace ∨ y ∈ W.plusFace) :
    (dual full).Reachable (atPoint x hx) (atPoint y hy) := by
  rcases hxf with hm|hp <;> rcases hyf with hm'|hp'
  · rw [at_eq_minus W hx hm,at_eq_minus W hy hm']
  · rw [at_eq_minus W hx hm,at_eq_plus W hy hp']; exact window_reachable W
  · rw [at_eq_plus W hx hp,at_eq_minus W hy hm']; exact (window_reachable W).symm
  · rw [at_eq_plus W hx hp,at_eq_plus W hy hp']

end OverlayFace

private theorem line_regular_dense {A : Set ℝ} (h : Aᶜ.Finite) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : A, dist x.val t < ε := by
  classical
  by_contra! hn
  have hf : (Ioo t (t+ε)).Finite := h.subset (by
    intro u hu
    by_contra! hm
    have hm' : u ∈ A := by simpa using hm
    have hh := hn ⟨u,hm'⟩
    change ε ≤ |u - t| at hh
    rw [abs_of_pos (by linarith [hu.1])] at hh
    linarith [hu.2])
  exact (Ioo_infinite (by linarith : t < t+ε)).not_finite hf

/-- A continuous sweep of the actual drawing is a dual connection if
every singular time crosses only one isolated supporting line locally.
The signed scalar may be any positive orientation of that line. -/
theorem overlay_dual_reachable_of_transverse_sweep
    (full : List Piece) (p : ℝ → GeoPlane) (hp : Continuous p)
    (hfin : {t | p t ∈ cover full}.Finite)
    (hcross : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ cover full →
      ∃ (dir : GeoPlane) (W : EdgeSideWindow full dir)
        (φ : GeoPlane →ₗ[ℝ] ℝ) (ε δ : ℝ),
        W.p = p t ∧ Schoenflies.Plane.IsDirection dir ∧ 0 < φ dir ∧ 0 < ε ∧ 0 < δ ∧
        (∀ x ∈ ball W.p ε, x ∈ cover full → φ x = φ W.p) ∧
        (∀ u : ℝ, dist u t < δ → u ≠ t → φ (p u) ≠ φ W.p))
    (h0 : p 0 ∉ cover full) (h1 : p 1 ∉ cover full) :
    (OverlayFace.dual full).Reachable (OverlayFace.atPoint (p 0) h0) (OverlayFace.atPoint (p 1) h1) := by
  classical
  let A : Set ℝ := {t | p t ∉ cover full}
  let f (x : A) : OverlayFace full := OverlayFace.atPoint (p x.val) x.property
  have hnear : ∀ t ∈ Icc (0:ℝ) 1, ∀ ε > 0, ∃ x : A, dist x.val t < ε := by
    intro t _ ε hε
    apply line_regular_dense _ t hε
    have he : Aᶜ = {t | p t ∈ cover full} := by ext t; simp [A]
    rw [he]
    exact hfin
  have hlinked : ∀ t ∈ Icc (0:ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ x y : A,
      dist x.val t < ε → dist y.val t < ε → (OverlayFace.dual full).Reachable (f x) (f y) := by
    intro t ht
    by_cases h : p t ∈ cover full
    · obtain ⟨dir,W,φ,ε,δ,hW,hd,hφ,hε,hδ,hB,hcross'⟩ := hcross t ht h
      obtain ⟨η,hη,hstay⟩ := Metric.continuousAt_iff.mp hp.continuousAt ε hε
      refine ⟨min η δ,lt_min hη hδ,?_⟩
      intro x y hx hy
      have hh (a : A) (ha : dist a.val t < min η δ) :
          p a.val ∈ W.minusFace ∨ p a.val ∈ W.plusFace := by
        have hm : p a.val ∈ ball W.p ε := by
          rw [hW,Metric.mem_ball]
          exact hstay (ha.trans_le (min_le_left _ _))
        have hn : a.val ≠ t := fun h' => a.property (h' ▸ h)
        obtain ⟨hM,hP⟩ := W.halfball_minus_plus hd φ hφ hε hB
        rcases lt_or_gt_of_ne (hcross' a.val (ha.trans_le (min_le_right _ _)) hn) with he|he
        · exact Or.inl (hM _ hm he)
        · exact Or.inr (hP _ hm he)
      exact OverlayFace.reachable_of_windows W x.property y.property (hh x hx) (hh y hy)
    · obtain ⟨ε,hε,hball⟩ := exists_ball_avoiding h
      obtain ⟨η,hη,hstay⟩ := Metric.continuousAt_iff.mp hp.continuousAt ε hε
      refine ⟨η,hη,?_⟩
      intro x y hx hy
      have hx' : p x.val ∈ ball (p t) ε := hstay hx
      have hy' : p y.val ∈ ball (p t) ε := hstay hy
      have hpre : IsPreconnected (ball (p t) ε) := (convex_ball _ _).isPreconnected
      have hm := hpre.subset_connectedComponentIn hx' (fun _ h => hball _ h) hy'
      have eq := OverlayFace.at_eq_of_mem x.property y.property hm
      change (OverlayFace.dual full).Reachable (OverlayFace.atPoint (p x.val) x.property) (OverlayFace.atPoint (p y.val) y.property)
      rw [eq]
  exact dual_reachable_of_locally_linked_samples isPreconnected_Icc hnear f hlinked
    (a := ⟨0,h0⟩) (b := ⟨1,h1⟩) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩

end Q23.Repair
#print axioms Q23.Repair.overlay_dual_reachable_of_transverse_sweep
