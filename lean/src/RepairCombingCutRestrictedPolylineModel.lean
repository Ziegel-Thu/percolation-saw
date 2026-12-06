import RepairCombingCutFiniteCappedBand
import RepairCombingCutSingleSeamClip

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair

namespace PolylineEmbedded
variable {V : Type*} {H H' : SimpleGraph V} {P : PlanePolylineLabelling H}
variable (R : PolylineEmbedded P) (sub : H' ≤ H) (U : Set V)
variable (ends : ∀ {x y}, H'.Adj x y → x ∈ U ∧ y ∈ U)

private theorem edgeOut_adj (e : H'.edgeSet) : H'.Adj e.val.out.1 e.val.out.2 := by
  rw [← SimpleGraph.mem_edgeSet,Sym2.mk,e.val.out_eq]
  exact e.property

private noncomputable def restrictedSrc (e : H'.edgeSet) : U := ⟨e.val.out.1,(ends (edgeOut_adj e)).1⟩
private noncomputable def restrictedDst (e : H'.edgeSet) : U := ⟨e.val.out.2,(ends (edgeOut_adj e)).2⟩

/-- The unfilled side is a genuine finite arc drawing. Restriction
keeps the exact realized carriers, not just endpoints retained in a region. -/
noncomputable def restrictedArcSystem : ArcGraphSystem U H'.edgeSet where
  point x := P.point x.val
  injective := R.inj.comp Subtype.val_injective
  src := restrictedSrc U ends
  dst := restrictedDst U ends
  curve e := cover (P.pieces e.val.out.1 e.val.out.2)
  arc e := R.arc (sub (edgeOut_adj e))
  only_vertices e x hx := (R.vertexOnly (sub (edgeOut_adj e)) hx).imp Subtype.ext Subtype.ext
  crossing e f ne x hx hy := by
    have hne : s(e.val.out.1,e.val.out.2) ≠ s(f.val.out.1,f.val.out.2) := by
      intro h
      apply ne
      apply Subtype.ext
      simpa only [Sym2.mk,e.val.out_eq,f.val.out_eq] using h
    rcases R.overlap (sub (edgeOut_adj e)) (sub (edgeOut_adj f)) hne hx hy with h|h
    · refine ⟨restrictedSrc U ends e,h,Or.inl rfl,?_⟩
      exact (R.vertexOnly (sub (edgeOut_adj f)) (h ▸ hy)).imp Subtype.ext Subtype.ext
    · refine ⟨restrictedDst U ends e,h,Or.inr rfl,?_⟩
      exact (R.vertexOnly (sub (edgeOut_adj f)) (h ▸ hy)).imp Subtype.ext Subtype.ext

section Finite
variable [Finite V]

noncomputable def restrictedFiniteModel :=
  (R.restrictedArcSystem sub U ends).finiteModel

theorem restrictedFiniteModel_simple :
    SimpleFiniteGraph (R.restrictedFiniteModel sub U ends).G := by
  apply ArcGraphSystem.FiniteModel.is_simple
  · intro e he
    exact (edgeOut_adj e).ne (congrArg Subtype.val he)
  · intro e f h
    apply Subtype.ext
    rw [← e.val.out_eq,← f.val.out_eq]
    apply Sym2.eq_iff.mpr
    exact h.imp (fun h => ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
      (fun h => ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)

theorem restrictedFiniteModel_adj (x y : (R.restrictedFiniteModel sub U ends).G.Vertex) :
    (R.restrictedFiniteModel sub U ends).adjacency.Adj x y ↔
      H'.Adj ((R.restrictedFiniteModel sub U ends).vertexLabel x).val
        ((R.restrictedFiniteModel sub U ends).vertexLabel y).val := by
  let M := R.restrictedFiniteModel sub U ends
  change x ≠ y ∧ (∃ f, M.G.Incident f x y) ↔ H'.Adj (M.vertexLabel x).val (M.vertexLabel y).val
  rw [M.label_link_iff]
  constructor
  · rintro ⟨_,e,h|h⟩
    · exact (congrArg Subtype.val h.1) ▸ (congrArg Subtype.val h.2) ▸ edgeOut_adj e
    · exact (congrArg Subtype.val h.2) ▸ (congrArg Subtype.val h.1) ▸ (edgeOut_adj e).symm
  · intro h
    have ne : x ≠ y := fun eq => h.ne (congrArg (fun t => (M.vertexLabel t).val) eq)
    let e : H'.edgeSet := ⟨s((M.vertexLabel x).val,(M.vertexLabel y).val), h⟩
    have he := Sym2.eq_iff.mp e.val.out_eq
    exact ⟨ne,e,he.imp (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
      (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)⟩

end Finite
end PolylineEmbedded
end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.restrictedFiniteModel_simple
#print axioms Q23.Repair.PolylineEmbedded.restrictedFiniteModel_adj
