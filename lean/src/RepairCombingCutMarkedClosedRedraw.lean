import RepairCombingCutJordanSideHomotopy

open Set unitInterval
open scoped Topology
namespace Q23.Repair

private theorem image_Ico_eq_Icc_of_closed (L : ℝ) (hL : 0 < L)
    (f : ℝ → Plane) (h : f 0 = f L) : f '' Ico 0 L = f '' Icc 0 L := by
  ext y
  constructor
  · have hh : Ico (0:ℝ) L ⊆ Icc 0 L := Ico_subset_Icc_self
    intro hy
    exact image_mono (f := f) hh hy
  · rintro ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.2 with hh | rfl
    · exact ⟨t,⟨ht.1,hh⟩,rfl⟩
    · exact ⟨0,⟨le_rfl,hL⟩,h⟩

/-- An explicit and commonly parametrized closed Jordan cycle need only be
specified on one fundamental interval. If redrawing it is connected by a
straight homotopy avoiding a mark, the mark lies in the same side. -/
theorem JordanDisk.marked_side_eq_of_closed_straight_redraw {D B : JordanDisk}
    (L : ℝ) (hL : 0 < L) (f g : ℝ → Plane)
    (cf : ContinuousOn f (Icc 0 L)) (cg : ContinuousOn g (Icc 0 L))
    (endF : f 0 = f L) (endG : g 0 = g L)
    (injF : InjOn f (Ico 0 L)) (injG : InjOn g (Ico 0 L))
    (imgF : f '' Icc 0 L = D.boundary) (imgG : g '' Icc 0 L = B.boundary)
    (m : Plane)
    (avoid : ∀ t ∈ Ico 0 L, ∀ s : I, (1-s.val) • f t + s.val • g t ≠ m) :
    m ∈ D.openDisk ↔ m ∈ B.openDisk := by
  letI : Fact (0 < L) := ⟨hL⟩
  let E := AddCircle.homeomorphCircle hL.ne'
  let rep : Circle ≃ Ico (0:ℝ) L :=
    E.symm.toEquiv.trans ((AddCircle.equivIco L 0).trans (Equiv.setCongr (by rw [zero_add])))
  let F := AddCircle.liftIco L 0 f ∘ E.symm
  let G := AddCircle.liftIco L 0 g ∘ E.symm
  have HF (x : Circle) : F x = f (rep x).val := rfl
  have HG (x : Circle) : G x = g (rep x).val := rfl
  have hcF : Continuous F := (AddCircle.liftIco_zero_continuous endF cf).comp E.symm.continuous
  have hcG : Continuous G := (AddCircle.liftIco_zero_continuous endG cg).comp E.symm.continuous
  have ha (x : Circle) (s : I) : (1-s.val) • F x + s.val • G x ≠ m := by
    rw [HF,HG]
    exact avoid _ (rep x).property s
  have hfAway (x : Circle) : F x ≠ m := by simpa using ha x (0:I)
  have hgAway (x : Circle) : G x ≠ m := by simpa using ha x (1:I)
  let f' : C(Circle,MarkPuncturedPlane m) := ⟨fun x => ⟨F x,hfAway x⟩,hcF.subtype_mk _⟩
  let g' : C(Circle,MarkPuncturedPlane m) := ⟨fun x => ⟨G x,hgAway x⟩,hcG.subtype_mk _⟩
  have fi : Function.Injective f' := by
    intro a b h
    have e : f (rep a).val = f (rep b).val := by
      have e' := congrArg (fun z : MarkPuncturedPlane m => z.val) h
      change F a = F b at e'
      simpa only [HF] using e' 
    exact rep.injective (Subtype.ext (injF (rep a).property (rep b).property e))
  have gi : Function.Injective g' := by
    intro a b h
    have e : g (rep a).val = g (rep b).val := by
      have e' := congrArg (fun z : MarkPuncturedPlane m => z.val) h
      change G a = G b at e'
      simpa only [HG] using e' 
    exact rep.injective (Subtype.ext (injG (rep a).property (rep b).property e))
  have rangeRep (k : ℝ → Plane) : range (fun w : Circle => k (rep w).val) = k '' Ico 0 L := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(rep x).property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨x,hx⟩ := rep.surjective ⟨t,ht⟩
      exact ⟨x,congrArg (fun i : Ico (0:ℝ) L => k i.val) hx⟩
  have hFr : range (fun x => (f' x).val) = D.boundary := by
    change range F = _
    rw [show F = _ from funext HF,rangeRep,image_Ico_eq_Icc_of_closed L hL f endF,imgF]
  have hGr : range (fun x => (g' x).val) = B.boundary := by
    change range G = _
    rw [show G = _ from funext HG,rangeRep,image_Ico_eq_Icc_of_closed L hL g endG,imgG]
  let H (s : I × Circle) : Plane := (1-s.1.val) • F s.2 + s.1.val • G s.2
  have hH : Continuous H := by
    have hs : Continuous (fun s : I × Circle => s.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs).smul (hcF.comp continuous_snd)).add
      (hs.smul (hcG.comp continuous_snd))
  let h : f'.Homotopy g' :=
    ⟨⟨fun s => ⟨H s,ha s.2 s.1⟩,hH.subtype_mk _⟩,
      fun x => Subtype.ext (by simp [H,f']),fun x => Subtype.ext (by simp [H,g'])⟩
  exact JordanDisk.marked_side_eq_of_boundary_homotopy f' g' fi gi hFr hGr h

end Q23.Repair
#print axioms Q23.Repair.JordanDisk.marked_side_eq_of_closed_straight_redraw
