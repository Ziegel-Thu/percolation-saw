import RepairCombingCutActualTerminalFan

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace ArcGraphSystem
variable {V B I : Type*} (S : ArcGraphSystem V B) (tip : I ↪ V)
variable {U C : Set Q23.Repair.Plane}
variable (f : OpenRegionSpokes U (fun i => eucl (S.point (tip i))))

noncomputable def capPoint : V ⊕ Unit → E
  | .inl x => S.point x
  | .inr _ => Q23.External.planeHomeomorph.symm f.center

def capSrc : B ⊕ I → V ⊕ Unit
  | .inl e => .inl (S.src e)
  | .inr _ => .inr ()

def capDst : B ⊕ I → V ⊕ Unit
  | .inl e => .inl (S.dst e)
  | .inr i => .inl (tip i)

noncomputable def capCurve : B ⊕ I → Set E
  | .inl e => S.curve e
  | .inr i => Q23.External.planeHomeomorph.symm '' range (f.arc i)

private theorem cap_witness {i : I} {x : E} (hx : x ∈ S.capCurve tip f (.inr i)) :
    ∃ t, f.arc i t = eucl x := by
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hx
  exact ⟨t,(Q23.External.planeHomeomorph.apply_symm_apply _).symm⟩

private theorem cap_contact {i : I} {x : E}
    (hit : ∀ i t, f.arc i t ∈ C ↔ t = intervalOne)
    (hx : x ∈ S.capCurve tip f (.inr i)) (hC : eucl x ∈ C) :
    x = S.point (tip i) := by
  obtain ⟨t,h⟩ := S.cap_witness tip f hx
  have ht := (hit i t).mp (h.symm ▸ hC)
  subst t
  rw [f.finish] at h
  exact Q23.External.planeHomeomorph.injective h.symm

/-- Attach exactly one fan on the deleted side of an actual retained
arc drawing. Old curves and endpoints remain unchanged. -/
noncomputable def withOneDrawnCap
    (vC : ∀ x, eucl (S.point x) ∈ C) (eC : ∀ e, eucl '' S.curve e ⊆ C)
    (off : f.center ∉ C) (hit : ∀ i t, f.arc i t ∈ C ↔ t = intervalOne) :
    ArcGraphSystem (V ⊕ Unit) (B ⊕ I) := by
  have dis (x : V) : S.point x ≠ Q23.External.planeHomeomorph.symm f.center := by
    intro h
    have he := congrArg Q23.External.planeHomeomorph h
    rw [Q23.External.planeHomeomorph.apply_symm_apply] at he
    exact off (he ▸ vC x)
  have only (e : B ⊕ I) (x : V ⊕ Unit)
      (h : S.capPoint tip f x ∈ S.capCurve tip f e) : x = S.capSrc e ∨ x = S.capDst tip e := by
    rcases e with e|i <;> rcases x with x|⟨⟩
    · exact (S.only_vertices e x h).imp (congrArg Sum.inl) (congrArg Sum.inl)
    · have hc : eucl (Q23.External.planeHomeomorph.symm f.center) ∈ C :=
        eC e ⟨_,h,rfl⟩
      rw [Q23.External.planeHomeomorph.apply_symm_apply] at hc
      exact (off hc).elim
    · exact Or.inr (congrArg Sum.inl (S.injective (S.cap_contact tip f hit h (vC x))))
    · exact Or.inl rfl
  refine ⟨S.capPoint tip f,?_,S.capSrc,S.capDst tip,S.capCurve tip f,?_,only,?_⟩
  · rintro (x|⟨⟩) (y|⟨⟩) h
    · exact congrArg Sum.inl (S.injective h)
    · exact (dis x h).elim
    · exact (dis y h.symm).elim
    · rfl
  · rintro (e|i)
    · exact S.arc e
    · have h := f.arcRange_isArcBetween i
      rw [Q23.External.planeHomeomorph.symm_apply_apply] at h
      exact h
  · intro e g ne x hx hy
    rcases e with e|i <;> rcases g with g|j
    · have hne : e ≠ g := fun h => ne (congrArg Sum.inl h)
      obtain ⟨v,hv,he,hg⟩ := S.crossing hne hx hy
      exact ⟨.inl v,hv,he.imp (congrArg Sum.inl) (congrArg Sum.inl),
        hg.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · have he := S.cap_contact tip f hit hy (eC e ⟨x,hx,rfl⟩)
      have h : S.point (tip j) ∈ S.curve e := he ▸ (show x ∈ S.curve e from hx)
      exact ⟨.inl (tip j),he,only (.inl e) (.inl (tip j)) h,Or.inr rfl⟩
    · have he := S.cap_contact tip f hit hx (eC g ⟨x,hy,rfl⟩)
      have h : S.point (tip i) ∈ S.curve g := he ▸ (show x ∈ S.curve g from hy)
      exact ⟨.inl (tip i),he,Or.inr rfl,only (.inl g) (.inl (tip i)) h⟩
    · have ne' : i ≠ j := fun h => ne (congrArg Sum.inr h)
      obtain ⟨s,hs⟩ := S.cap_witness tip f hx
      obtain ⟨t,ht⟩ := S.cap_witness tip f hy
      have h0 := (f.only_common_center ne' s t (hs.trans ht.symm)).1
      rw [h0,f.start] at hs
      have h : x = Q23.External.planeHomeomorph.symm f.center := by
        apply Q23.External.planeHomeomorph.injective
        rw [Q23.External.planeHomeomorph.apply_symm_apply]
        exact hs.symm
      exact ⟨.inr (),h,Or.inl rfl,Or.inl rfl⟩

theorem withOneDrawnCap_simple [Finite V] [Finite B] [Finite I]
    (vC : ∀ x, eucl (S.point x) ∈ C) (eC : ∀ e, eucl '' S.curve e ⊆ C)
    (off : f.center ∉ C) (hit : ∀ i t, f.arc i t ∈ C ↔ t = intervalOne)
    (noLoop : ∀ e, S.src e ≠ S.dst e)
    (uniq : ∀ e g, (S.src e = S.src g ∧ S.dst e = S.dst g) ∨
      (S.src e = S.dst g ∧ S.dst e = S.src g) → e = g) :
    SimpleFiniteGraph (S.withOneDrawnCap tip f vC eC off hit).finiteModel.G := by
  apply ArcGraphSystem.FiniteModel.is_simple
  · rintro (e|i) h
    · exact noLoop e (Sum.inl.inj h)
    · cases h
  · rintro (e|i) (g|j) (h|h)
    · exact congrArg Sum.inl (uniq e g (Or.inl ⟨Sum.inl.inj h.1,Sum.inl.inj h.2⟩))
    · exact congrArg Sum.inl (uniq e g (Or.inr ⟨Sum.inl.inj h.1,Sum.inl.inj h.2⟩))
    · cases h.1
    · cases h.2
    · cases h.1
    · cases h.1
    · exact congrArg Sum.inr (tip.injective (Sum.inl.inj h.2))
    · cases h.1

end ArcGraphSystem
end Q23.Repair
#print axioms Q23.Repair.ArcGraphSystem.withOneDrawnCap_simple
