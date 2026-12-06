import RepairCombingCutActualBandCaps

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- Build an actual plane graph from its geometrically certified arcs.
All finite vertex and edge labels are preserved in the graph. -/
structure ArcGraphSystem (V B : Type*) where
  point : V → E
  injective : Function.Injective point
  src : B → V
  dst : B → V
  curve : B → Set E
  arc : ∀ e, IsArcBetween (curve e) (point (src e)) (point (dst e))
  only_vertices : ∀ e v, point v ∈ curve e → v = src e ∨ v = dst e
  crossing : ∀ ⦃e f⦄, e ≠ f → ∀ ⦃x⦄, x ∈ curve e → x ∈ curve f →
    ∃ v, x = point v ∧ (v = src e ∨ v = dst e) ∧ (v = src f ∨ v = dst f)

namespace ArcGraphSystem
variable {V B : Type*} (S : ArcGraphSystem V B)

def graph : Graph E B where
  vertexSet := Set.range S.point
  edgeSet := univ
  IsLink e x y := (x = S.point (S.src e) ∧ y = S.point (S.dst e)) ∨
    (x = S.point (S.dst e) ∧ y = S.point (S.src e))
  isLink_symm := by
    intro e _
    constructor
    intro x y h
    exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  edge_mem_iff_exists_isLink := fun _ => ⟨fun _ => ⟨_,_,Or.inl ⟨rfl,rfl⟩⟩,fun _ => mem_univ _⟩
  left_mem_of_isLink := by
    rintro _ _ _ (⟨rfl,_⟩|⟨rfl,_⟩) <;> exact mem_range_self _

theorem isLink (e : B) : S.graph.IsLink e (S.point (S.src e)) (S.point (S.dst e)) :=
  Or.inl ⟨rfl,rfl⟩

theorem graph_finite [Finite V] [Finite B] : S.graph.Finite :=
  ⟨finite_range _,Set.toFinite _⟩

noncomputable def drawing (e : B) : ℝ → E := Classical.choose (S.arc e)

theorem exact_carrier (e : B) : Graph.edgeArc S.drawing e = S.curve e :=
  (Classical.choose_spec (S.arc e)).2.2.1

theorem isDrawing : Graph.IsDrawing S.graph S.drawing := by
  refine ⟨?_,?_,?_⟩
  · intro e _
    obtain ⟨hc,hi,_,at0,at1⟩ := Classical.choose_spec (S.arc e)
    exact ⟨hc,hi,Or.inl ⟨at0,at1⟩⟩
  · rintro e x y z h ⟨v,rfl⟩ hp
    rw [S.exact_carrier] at hp
    rcases S.only_vertices e v hp with hV|hV <;> subst v
    · exact h.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.symm)
    · exact h.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.1.symm)
  · intro e f _ _ ne x he hf
    rw [S.exact_carrier] at he hf
    obtain ⟨v,rfl,ve,vf⟩ := S.crossing ne he hf
    refine ⟨mem_range_self _,?_,?_⟩
    · rcases ve with h|h
      · exact h.symm ▸ (S.isLink e).inc_left
      · exact h.symm ▸ (S.isLink e).inc_right
    · rcases vf with h|h
      · exact h.symm ▸ (S.isLink f).inc_left
      · exact h.symm ▸ (S.isLink f).inc_right

end ArcGraphSystem

/-- The cap arcs are actual arcs in Euclidean coordinates, including
the center and its individually labelled endpoint. -/
theorem OpenRegionSpokes.arcRange_isArcBetween {U : Set Q23.Repair.Plane}
    {V : Type*} {tip : V → Q23.Repair.Plane} (S : OpenRegionSpokes U tip) (i : V) :
    IsArcBetween (Q23.External.planeHomeomorph.symm '' Set.range (S.arc i))
      (Q23.External.planeHomeomorph.symm S.center) (Q23.External.planeHomeomorph.symm (tip i)) := by
  let f (t : ℝ) := Q23.External.planeHomeomorph.symm
    (S.arc i (Set.projIcc 0 1 (by norm_num) t))
  have eq (t : UnitInterval) : f t.val = Q23.External.planeHomeomorph.symm (S.arc i t) := by
    unfold f
    rw [Set.projIcc_of_mem _ t.property]
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · exact (Q23.External.planeHomeomorph.symm.continuous.comp
      ((S.continuous i).comp continuous_projIcc)).continuousOn
  · intro x hx y hy ne
    have ee := S.injective i (Q23.External.planeHomeomorph.symm.injective
      ((eq ⟨x,hx⟩).symm.trans (ne.trans (eq ⟨y,hy⟩))))
    exact congrArg Subtype.val ee
  · ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,⟨⟨t,ht⟩,rfl⟩,(eq ⟨t,ht⟩).symm⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨_,t.property,eq t⟩
  · exact (eq intervalZero).trans (congrArg _ (S.start i))
  · exact (eq intervalOne).trans (congrArg _ (S.finish i))

end Q23.Repair
#print axioms Q23.Repair.ArcGraphSystem.isDrawing
#print axioms Q23.Repair.OpenRegionSpokes.arcRange_isArcBetween
