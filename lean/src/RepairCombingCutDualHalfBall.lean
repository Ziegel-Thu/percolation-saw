import RepairCombingCutDualLocalGeometry
import Mathlib.Analysis.Convex.Topology

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- The affine test for one geometric half-ball near an atomic piece. -/
noncomputable def atomicSide (a b : GeoPlane) : GeoPlane →ₗ[ℝ] ℝ where
  toFun := hgt (b-a)
  map_add' x y := by simp only [hgt_eq,Plane.add_apply]; ring
  map_smul' t x := by simp only [hgt_eq,Plane.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

@[simp] theorem atomicSide_a_eq_b (a b : GeoPlane) : atomicSide a b a = atomicSide a b b := by
  change hgt (b-a) a = hgt (b-a) b
  simp only [hgt_eq,Plane.sub_apply]
  ring

theorem atomicSide_eq_of_mem (a b x : GeoPlane) (hx : x ∈ segment ℝ a b) :
    atomicSide a b x = atomicSide a b a := by
  obtain ⟨t,_,_,rfl,_⟩ := exists_param_of_mem_segment hx
  rw [AffineMap.lineMap_apply_module',map_add,map_smul,map_sub,← atomicSide_a_eq_b,sub_self,smul_zero,zero_add]

private theorem full_cover_member {x : GeoPlane} {l : List Piece} :
    x ∈ cover l ↔ ∃ p ∈ l, x ∈ p.seg := by simp [cover,Set.mem_iUnion]

/-- For a genuinely isolated point on a chosen atomic segment, inside
a small ball any point of the full drawing lies on the supporting line.
This permits arbitrary nearby crossing paths, not just the parity ray. -/
theorem EdgeSideWindow.exists_isolating_halfball {full : List Piece} {dir : GeoPlane}
    (W : EdgeSideWindow full dir) :
    ∃ ε > 0, ∀ x ∈ ball W.p ε, x ∈ cover full →
      atomicSide W.a W.b x = atomicSide W.a W.b W.p := by
  classical
  let others := full.filter (fun P => P ≠ (W.a,W.b))
  have hp : W.p ∉ cover others := by
    intro h
    obtain ⟨P,hP,hm⟩ := full_cover_member.mp h
    exact W.unique P (List.mem_filter.mp hP).1 (by simpa using (List.mem_filter.mp hP).2) hm
  obtain ⟨ε,hε,hb⟩ := exists_ball_avoiding hp
  refine ⟨ε,hε,?_⟩
  intro x hx hc
  obtain ⟨P,hP,hm⟩ := full_cover_member.mp hc
  by_cases he : P = (W.a,W.b)
  · subst P
    exact (atomicSide_eq_of_mem _ _ _ hm).trans
      (atomicSide_eq_of_mem _ _ _ (openSegment_subset_segment ℝ _ _ W.on_edge)).symm
  · exact False.elim (hb x hx (mem_cover (List.mem_filter.mpr ⟨hP,by simpa using he⟩) hm))

private theorem geo_ray_dist {p u : GeoPlane} (hu : Schoenflies.Plane.IsDirection u) (t : ℝ) :
    dist (p+t • u) p = |t| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hu,mul_one]

/-- Here the half-ball can be witnessed by any linear functional whose
level set contains the drawing near the crossing. All points in a
half-ball lead to the same genuine component, with orientation fixed by
the ray. -/
theorem EdgeSideWindow.halfball_minus_plus {full : List Piece} {dir : GeoPlane}
    (W : EdgeSideWindow full dir) (hd : Schoenflies.Plane.IsDirection dir)
    (φ : GeoPlane →ₗ[ℝ] ℝ) (hφ : 0 < φ dir)
    {ε : ℝ} (hε : 0 < ε)
    (hBall : ∀ x ∈ ball W.p ε, x ∈ cover full → φ x = φ W.p) :
    (∀ x ∈ ball W.p ε, φ x < φ W.p → x ∈ W.minusFace) ∧
    (∀ x ∈ ball W.p ε, φ W.p < φ x → x ∈ W.plusFace) := by
  let t := min ε W.t₀ / 2
  have ht : 0 < t := half_pos (lt_min hε W.tpos)
  have htε : t < ε := by have := min_le_left ε W.t₀; dsimp [t]; linarith
  have ht₀ : t ≤ W.t₀ := by have := min_le_right ε W.t₀; dsimp [t]; linarith [W.tpos]
  let K₁ := ball W.p ε ∩ {z | φ z < φ W.p}
  let K₂ := ball W.p ε ∩ {z | φ W.p < φ z}
  have hK₁ : IsPreconnected K₁ := ((convex_ball _ _).inter
    (convex_halfSpace_lt φ.isLinear _)).isPreconnected
  have hK₂ : IsPreconnected K₂ := ((convex_ball _ _).inter
    (convex_halfSpace_gt φ.isLinear _)).isPreconnected
  have hsub₁ : K₁ ⊆ (cover full)ᶜ := fun x hx hx' => hx.2.ne (hBall x hx.1 hx')
  have hsub₂ : K₂ ⊆ (cover full)ᶜ := fun x hx hx' => hx.2.ne (hBall x hx.1 hx').symm
  have hf₁ : W.p-t • dir ∈ K₁ := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_ball,sub_eq_add_neg,← neg_smul,geo_ray_dist hd,abs_neg,abs_of_pos ht]
      exact htε
    · change φ (W.p-t • dir) < φ W.p
      rw [map_sub,map_smul,smul_eq_mul]
      exact sub_lt_self _ (mul_pos ht hφ)
  have hf₂ : W.p+t • dir ∈ K₂ := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_ball,geo_ray_dist hd,abs_of_pos ht]
      exact htε
    · change φ W.p < φ (W.p+t • dir)
      rw [map_add,map_smul,smul_eq_mul]
      exact lt_add_of_pos_right _ (mul_pos ht hφ)
  constructor
  · intro x hx hϕ
    have h := hK₁.subset_connectedComponentIn hf₁ hsub₁ ⟨hx,hϕ⟩
    have hsame := connectedComponentIn_eq (W.nearby_minus ht ht₀)
    rw [EdgeSideWindow.minusFace,hsame]
    exact h
  · intro x hx hϕ
    have h := hK₂.subset_connectedComponentIn hf₂ hsub₂ ⟨hx,hϕ⟩
    have hsame := connectedComponentIn_eq (W.nearby_plus ht ht₀)
    rw [EdgeSideWindow.plusFace,hsame]
    exact h

end Q23.Repair
#print axioms Q23.Repair.EdgeSideWindow.exists_isolating_halfball
#print axioms Q23.Repair.EdgeSideWindow.halfball_minus_plus
