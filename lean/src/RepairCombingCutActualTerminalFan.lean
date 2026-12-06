import RepairCombingCutRestrictedPolylineModel
import RepairCombingCutActualBandCaps
import RepairCombingCutPlacedInterior

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph

/-- For the single actual terminal seam, the new fan lies on the
deleted side. Its only contacts with the retained side are the actual
seam vertices and each is reached by its own spoke. -/
structure DrawnTerminalCapFan {V : Type*} {H : SimpleGraph V} (P : PlanePolylineLabelling H)
    {u : V} (p : H.Walk u u) (D : JordanDisk) (keepsInside : Bool) where
  spokes : OpenRegionSpokes (D.strictSide (!keepsInside))
    (fun x : {v : V // v ∈ p.support} => eucl (P.point x.val))
  meets_retained : ∀ x t, spokes.arc x t ∈ D.closedSide keepsInside ↔ t = intervalOne

theorem PolylineEmbedded.exists_drawnTerminalCapFan
    {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
    (emb : PolylineEmbedded P) {u : V} (p : H.Walk u u) (pc : p.IsCycle)
    (D : JordanDisk) (bd : D.boundary = eucl '' cover (P.walkPieces p)) (keep : Bool) :
    Nonempty (DrawnTerminalCapFan P p D keep) := by
  have on (x : {v : V // v ∈ p.support}) : eucl (P.point x.val) ∈ D.boundary :=
    (emb.vertex_on_seam_iff p pc D bd).mp x.property
  have inj : Function.Injective (fun x : {v : V // v ∈ p.support} => eucl (P.point x.val)) :=
    Q23.External.planeHomeomorph.injective.comp (emb.inj.comp Subtype.val_injective)
  letI : Finite {v : V // v ∈ p.support} := p.support.finite_toSet
  cases keep
  · obtain ⟨f⟩ := D.exists_interiorSpokes _ inj on
    refine ⟨⟨f.toOpenRegion,fun x t => ⟨?_,?_⟩⟩⟩
    · intro h
      by_contra hn
      exact h (f.inside x t hn)
    · rintro rfl
      change f.arc x intervalOne ∈ D.closedSide false
      rw [f.finish]
      exact D.boundary_subset_closedSide false (on x)
  · obtain ⟨f⟩ := D.exists_exteriorSpokes _ inj on
    refine ⟨⟨f,fun x t => ⟨?_,?_⟩⟩⟩
    · intro h
      by_contra hn
      exact f.inside x t hn h
    · rintro rfl
      rw [f.finish]
      exact D.boundary_subset_closedSide true (on x)

end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.exists_drawnTerminalCapFan
