import Schoenflies.ModelCurve
import Schoenflies.Graph.Redrawing

open Set Metric
namespace Q23.External

local notation "E" => Schoenflies.Plane

private noncomputable def normalized (z : E) : E := ‖z‖⁻¹ • z

private theorem modelCurve_ne_zero {z : E} (hz : z ∈ Schoenflies.modelCurve) : z ≠ 0 := by
  intro r
  subst z
  norm_num [Schoenflies.modelCurve, Schoenflies.Plane.supNorm] at hz

private theorem normalized_injOn : InjOn normalized Schoenflies.modelCurve := by
  intro x hx y hy h
  have hx' : Schoenflies.Plane.supNorm x = 1 := hx
  have hy' : Schoenflies.Plane.supNorm y = 1 := hy
  have hinv := congrArg Schoenflies.Plane.supNorm h
  simp only [normalized,Schoenflies.Plane.supNorm_smul,abs_inv,abs_norm,hx',hy',mul_one] at hinv
  have hn : ‖x‖ = ‖y‖ := inv_injective hinv
  have hg := congrArg (fun z : E => ‖x‖ • z) h
  simpa only [normalized,← hn,smul_inv_smul₀ (norm_ne_zero_iff.mpr (modelCurve_ne_zero hx))] using hg

private theorem normalized_image : normalized '' Schoenflies.modelCurve = sphere (0:E) 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simp only [normalized,norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (modelCurve_ne_zero hx))
  · intro hz
    let a : ℝ := Schoenflies.Plane.supNorm z
    have ha : 0 < a := by
      have hb := Schoenflies.Plane.norm_le_sqrt_two_mul_supNorm z
      have hc := Schoenflies.Plane.supNorm_nonneg z
      change 0 < Schoenflies.Plane.supNorm z
      by_contra! hn
      have he : Schoenflies.Plane.supNorm z = 0 := le_antisymm hn hc
      norm_num [hz,he] at hb
    refine ⟨a⁻¹ • z, ?_, ?_⟩
    · change Schoenflies.Plane.supNorm (a⁻¹ • z) = 1
      rw [Schoenflies.Plane.supNorm_smul, abs_of_pos (inv_pos.mpr ha)]
      exact inv_mul_cancel₀ ha.ne'
    · simp only [normalized,norm_smul,norm_inv,norm_norm]
      rw [show ‖a‖ = a by exact Real.norm_of_nonneg ha.le, hz, mul_one, inv_inv,
        smul_inv_smul₀ ha.ne']

theorem unitSphere_isJordanCurve :
    Schoenflies.IsJordanCurve (sphere (0:E) 1) := by
  obtain ⟨f,hf,hImage⟩ := Schoenflies.isJordanCurve_modelCurve
  have hmaps : MapsTo f unitInterval Schoenflies.modelCurve := fun z hz =>
    hImage ▸ mem_image_of_mem f hz
  have hc : ContinuousOn normalized Schoenflies.modelCurve :=
    ((continuous_norm.continuousOn.inv₀ (fun z hz => norm_ne_zero_iff.mpr (modelCurve_ne_zero hz))).smul
      continuousOn_id)
  refine ⟨normalized ∘ f, ⟨hc.comp hf.continuousOn hmaps, congrArg normalized hf.closes, ?_⟩, ?_⟩
  · intro x hx y hy h
    exact hf.injOn hx hy (normalized_injOn
      (hmaps ⟨hx.1,hx.2.le⟩) (hmaps ⟨hy.1,hy.2.le⟩) h)
  · calc
      _ = normalized '' (f '' unitInterval) := by simp only [image_image]; rfl
      _ = _ := by rw [hImage,normalized_image]

#print axioms unitSphere_isJordanCurve
end Q23.External
