import RepairCombingCutFiniteDrawingReindex

open Set Schoenflies SimpleGraph
namespace Q23.Repair.ArcGraphSystem
variable {V B : Type*} (S : ArcGraphSystem V B)

def edgeScope (U : Set V) : Set B :=
  {e | S.src e ∈ U ∧ S.dst e ∈ U}

/-- Restrict to an actual induced scope. Every selected edge is kept
whole, with the identical arc, not clipped or redrawn. -/
def induced (U : Set V) : ArcGraphSystem U (S.edgeScope U) where
  point v := S.point v.val
  injective := fun _ _ h => Subtype.ext (S.injective h)
  src e := ⟨S.src e.val,e.property.1⟩
  dst e := ⟨S.dst e.val,e.property.2⟩
  curve e := S.curve e.val
  arc e := S.arc e.val
  only_vertices e v hv := (S.only_vertices e.val v.val hv).imp Subtype.ext Subtype.ext
  crossing := by
    intro e f h x hx hy
    obtain ⟨v,hv,he,hf⟩ := S.crossing (fun h' => h (Subtype.ext h')) hx hy
    have hU : v ∈ U := he.elim (fun h => h.symm ▸ e.property.1) (fun h => h.symm ▸ e.property.2)
    exact ⟨⟨v,hU⟩,hv,he.imp Subtype.ext Subtype.ext,hf.imp Subtype.ext Subtype.ext⟩

def support : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e : B,
      (S.src e = x ∧ S.dst e = y) ∨ (S.src e = y ∧ S.dst e = x)
  symm := by
    constructor
    rintro x y ⟨h,e,hxy|hyx⟩
    · exact ⟨h.symm,e,Or.inr hxy⟩
    · exact ⟨h.symm,e,Or.inl hyx⟩
  loopless.irrefl _ h := h.1 rfl

theorem induced_support (U : Set V) : (S.induced U).support = S.support.induce U := by
  ext x y
  change (x ≠ y ∧ ∃ e : S.edgeScope U,
      ((S.induced U).src e = x ∧ (S.induced U).dst e = y) ∨
      ((S.induced U).src e = y ∧ (S.induced U).dst e = x)) ↔
    x.val ≠ y.val ∧ ∃ e : B, (S.src e = x.val ∧ S.dst e = y.val) ∨
      (S.src e = y.val ∧ S.dst e = x.val)
  constructor
  · rintro ⟨ne,e,h|h⟩
    · exact ⟨fun q => ne (Subtype.ext q),e.val,Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩⟩
    · exact ⟨fun q => ne (Subtype.ext q),e.val,Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩⟩
  · rintro ⟨ne,e,h|h⟩
    · exact ⟨fun q => ne (congrArg Subtype.val q),
        ⟨e,⟨h.1.symm ▸ x.property,h.2.symm ▸ y.property⟩⟩,
        Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩⟩
    · exact ⟨fun q => ne (congrArg Subtype.val q),
        ⟨e,⟨h.1.symm ▸ y.property,h.2.symm ▸ x.property⟩⟩,
        Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩⟩

namespace FiniteModel
variable {S} (M : S.FiniteModel)

def supportIso : M.adjacency ≃g S.support where
  toEquiv := M.vertexLabel
  map_rel_iff' := by
    intro x y
    change (M.vertexLabel x ≠ M.vertexLabel y ∧ _) ↔ (x ≠ y ∧ _)
    exact and_congr (not_congr M.vertexLabel.injective.eq_iff) (M.label_link_iff x y).symm

end FiniteModel
end Q23.Repair.ArcGraphSystem
#print axioms Q23.Repair.ArcGraphSystem.induced
#print axioms Q23.Repair.ArcGraphSystem.induced_support
#print axioms Q23.Repair.ArcGraphSystem.FiniteModel.supportIso
