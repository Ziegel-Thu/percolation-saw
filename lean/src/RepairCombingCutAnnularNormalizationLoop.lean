import RepairDrawnCycleJordan

open Set
namespace Q23.Repair

/-- A retained drawn self-loop has its own Jordan disk. It need not be
converted into a two-edge graph cycle or erased from geometric support. -/
theorem LocalDrawing.exists_loopJordanDisk {G : FiniteMultigraph} (d : LocalDrawing G)
    (e : G.Edge) (he : e ∈ d.localEdges) (hloop : G.src e = G.dst e) :
    ∃ J : JordanDisk, J.boundary = d.edgeImage e := by
  let H := Q23.External.planeHomeomorph
  let proj := Set.projIcc (0 : ℝ) 1 (by norm_num)
  let f := H.symm ∘ d.edgeArc e he ∘ proj
  have hp (t : UnitInterval) : proj t.val = t := Set.projIcc_of_mem _ t.property
  have h₀ : proj 0 = intervalZero := hp intervalZero
  have h₁ : proj 1 = intervalOne := hp intervalOne
  have hf : Schoenflies.IsLoop f := by
    refine ⟨(H.symm.continuous.comp ((d.arc_continuous e he).comp continuous_projIcc)).continuousOn,?_,?_⟩
    · change H.symm (d.edgeArc e he (proj 0)) = H.symm (d.edgeArc e he (proj 1))
      rw [h₀,h₁,d.arc_start,d.arc_end,hloop]
    · intro x hx y hy h
      let u : UnitInterval := ⟨x,⟨hx.1,hx.2.le⟩⟩
      let v : UnitInterval := ⟨y,⟨hy.1,hy.2.le⟩⟩
      have h' := H.symm.injective h
      change d.edgeArc e he (proj u.val) = d.edgeArc e he (proj v.val) at h'
      rw [hp,hp] at h'
      rcases d.arc_simple e he u v h' with hh|⟨hh,_⟩
      · exact congrArg Subtype.val hh
      · rcases hh with ⟨_,h₁⟩|⟨h₁,_⟩
        · exact (hy.2.ne (congrArg Subtype.val h₁)).elim
        · exact (hx.2.ne (congrArg Subtype.val h₁)).elim
  apply Q23.External.exists_repairJordanDisk
  refine ⟨f,hf,?_⟩
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    change H (H.symm (d.edgeArc e he (proj t))) ∈ d.edgeImage e
    rw [H.apply_symm_apply]
    exact mem_iUnion.mpr ⟨he,⟨_,rfl⟩⟩
  · intro hz
    change H z ∈ d.edgeImage e at hz
    obtain ⟨h,t,ht⟩ := mem_iUnion.mp hz
    refine ⟨t.val,t.property,?_⟩
    change H.symm (d.edgeArc e he (proj t.val)) = z
    rw [hp,show d.edgeArc e he t = H z from ht,H.symm_apply_apply]

end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.exists_loopJordanDisk
