import RepairCombingCutPuncturedChart

open Set unitInterval
open scoped Topology
namespace Q23.Repair

/-- A parametrized Jordan boundary cannot contract in the plane with any
one of its actual interior points removed. -/
theorem JordanDisk.no_boundary_contraction_at {D : JordanDisk} {m : Plane}
    (hm : m ∈ D.openDisk) (f : C(Circle,MarkPuncturedPlane m))
    (inj : Function.Injective f)
    (rangeF : range (fun w => (f w).val) = D.boundary)
    (q : MarkPuncturedPlane m) (H : (ContinuousMap.const Circle q).Homotopy f) : False := by
  obtain ⟨A,hA,ha⟩ := D.exists_unitCollarChart_at m hm
  let B (w : Circle) : D.boundary := ⟨(f w).val,rangeF ▸ ⟨w,rfl⟩⟩
  have BijB : Function.Bijective B := by
    constructor
    · intro a b h
      exact inj (Subtype.ext (congrArg (fun x : D.boundary => x.val) h))
    · rintro ⟨x,hx⟩
      obtain ⟨a,e⟩ := rangeF.symm ▸ hx
      exact ⟨a,Subtype.ext e⟩
  let he : Circle ≃ₜ D.boundary :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective B BijB)
      (((continuous_subtype_val.comp f.continuous).subtype_mk _))
  let mod (w : Circle) : D.boundary :=
    ⟨A (planeComplexHomeo.symm w.val),hA ▸ ⟨_,(planeComplexHomeo_mem_unitCircle w.val).mpr w.norm_coe,rfl⟩⟩
  have modCont : Continuous mod := ((A.continuous.comp
    (planeComplexHomeo.symm.continuous.comp continuous_subtype_val))).subtype_mk _
  let P := markedCircleProjection A ha
  let K : C(I × Circle,Circle) := ⟨fun p => P (H (p.1,he.symm (mod p.2))),
    P.continuous.comp (H.continuous.comp (continuous_fst.prodMk
      (he.symm.continuous.comp (modCont.comp continuous_snd))))⟩
  apply circle_no_constant_to_identity K (P q)
  · intro x
    change P (H (0, he.symm (mod x))) = P q
    rw [H.apply_zero]
    rfl
  · intro x
    change P (H (1, he.symm (mod x))) = x
    rw [H.apply_one]
    have e := congrArg Subtype.val (he.apply_symm_apply (mod x))
    change (f (he.symm (mod x))).val = A (planeComplexHomeo.symm x.val) at e
    exact (show f (he.symm (mod x)) = ⟨A (planeComplexHomeo.symm x.val), e ▸
        (f (he.symm (mod x))).property⟩ from Subtype.ext e) ▸
      markedCircleProjection_on_chart A ha x _

private theorem unitClosed_smul (t : I) {p : Plane} (hp : p ∈ unitClosedDisk) :
    t.val • p ∈ unitClosedDisk := by
  change p.1^2+p.2^2 ≤ 1 at hp
  change (t.val*p.1)^2 + (t.val*p.2)^2 ≤ 1
  have eq : (t.val*p.1)^2 + (t.val*p.2)^2 = t.val^2*(p.1^2+p.2^2) := by ring
  rw [eq]
  have ht : t.val^2 ≤ 1 := by
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
  exact (mul_le_of_le_one_right (sq_nonneg _) hp).trans ht

/-- A puncture outside the actual closed disk gives a boundary contraction
using the disk itself, not an assumed homotopy. -/
theorem JordanDisk.exists_boundary_contraction_away {D : JordanDisk} {m : Plane}
    (hm : m ∉ D.closedDisk) (f : C(Circle,MarkPuncturedPlane m))
    (rangeF : range (fun w => (f w).val) = D.boundary) :
    ∃ q : MarkPuncturedPlane m, Nonempty ((ContinuousMap.const Circle q).Homotopy f) := by
  obtain ⟨A,hB,hD⟩ := D.exists_unitCollarChart
  have hCD : ∀ w, A.symm (f w).val ∈ unitClosedDisk := by
    intro w
    have hb : (f w).val ∈ D.boundary := rangeF ▸ ⟨w,rfl⟩
    have hd : (f w).val ∈ D.closedDisk := by
      rw [D.boundary_eq_closed_sdiff_open] at hb
      exact hb.1
    rw [← hD] at hd
    obtain ⟨y,hy,e⟩ := hd
    rwa [← e,A.symm_apply_apply]
  let k (y : I × Circle) : Plane := A (y.1.val • A.symm (f y.2).val)
  have kCont : Continuous k := A.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).smul
      (A.symm.continuous.comp ((continuous_subtype_val.comp f.continuous).comp continuous_snd)))
  have kDisk (y : I × Circle) : k y ∈ D.closedDisk :=
    hD ▸ ⟨_,unitClosed_smul y.1 (hCD y.2),rfl⟩
  have h0 : (0:Plane) ∈ unitClosedDisk := by norm_num [unitClosedDisk]
  have hq : A 0 ∈ D.closedDisk := hD ▸ ⟨0,h0,rfl⟩
  let q : MarkPuncturedPlane m := ⟨A 0,fun h => hm (h ▸ hq)⟩
  refine ⟨q,⟨⟨⟨fun y => ⟨k y,fun h => hm (h ▸ kDisk y)⟩,kCont.subtype_mk _⟩,?_,?_⟩⟩⟩
  · intro w
    apply Subtype.ext
    simp [k,q]
  · intro w
    apply Subtype.ext
    simp [k]

/-- A homotopy avoiding a specified mark preserves which of the two actual
Jordan disks contains it. This supports controlled polygonal redrawing. -/
theorem JordanDisk.marked_side_eq_of_boundary_homotopy {D B : JordanDisk} {m : Plane}
    (f g : C(Circle,MarkPuncturedPlane m)) (injF : Function.Injective f) (injG : Function.Injective g)
    (rangeF : range (fun w => (f w).val) = D.boundary)
    (rangeG : range (fun w => (g w).val) = B.boundary)
    (H : f.Homotopy g) : m ∈ D.openDisk ↔ m ∈ B.openDisk := by
  have outside {J : JordanDisk} (p : C(Circle,MarkPuncturedPlane m))
      (r : range (fun w => (p w).val) = J.boundary)
      (h : m ∉ J.openDisk) : m ∉ J.closedDisk := by
    intro hD
    have e : m ∈ J.boundary := by rw [J.boundary_eq_closed_sdiff_open]; exact ⟨hD,h⟩
    obtain ⟨x,hx⟩ := r.symm ▸ e
    exact (p x).property hx
  constructor
  · intro h
    by_contra hn
    obtain ⟨q,⟨K⟩⟩ := JordanDisk.exists_boundary_contraction_away (D := B) (outside g rangeG hn) g rangeG
    exact JordanDisk.no_boundary_contraction_at (D := D) h f injF rangeF q (K.trans H.symm)
  · intro h
    by_contra hn
    obtain ⟨q,⟨K⟩⟩ := JordanDisk.exists_boundary_contraction_away (D := D) (outside f rangeF hn) f rangeF
    exact JordanDisk.no_boundary_contraction_at (D := B) h g injG rangeG q (K.trans H)

end Q23.Repair
#print axioms Q23.Repair.JordanDisk.marked_side_eq_of_boundary_homotopy
