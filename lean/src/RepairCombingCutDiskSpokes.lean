import RepairPlane

open Set
namespace Q23.Repair

/-- Face augmentation from an actual disk parametrization. These arcs have
disjoint interiors and meet the old boundary only at their labelled tips. -/
structure JordanDisk.InteriorSpokes (D : JordanDisk) {ι : Type*} (tip : ι → Plane) where
  center : Plane
  center_mem : center ∈ D.openDisk
  arc : ι → UnitInterval → Plane
  start : ∀ i, arc i intervalZero = center
  finish : ∀ i, arc i intervalOne = tip i
  continuous : ∀ i, Continuous (arc i)
  injective : ∀ i, Function.Injective (arc i)
  inside : ∀ i t, t ≠ intervalOne → arc i t ∈ D.openDisk
  only_common_center : ∀ ⦃i j⦄, i ≠ j → ∀ t u,
    arc i t = arc j u → t = intervalZero ∧ u = intervalZero

private def radialPoint (p : unitClosedDisk) (t : UnitInterval) : Plane :=
  (t.val * p.val.1, t.val * p.val.2)

private theorem radialNorm (p : unitClosedDisk) (h : p.val ∈ unitCircle)
    (t : UnitInterval) : (radialPoint p t).1^2 + (radialPoint p t).2^2 = t.val^2 := by
  change p.val.1^2 + p.val.2^2 = 1 at h
  calc
    _ = t.val^2 * (p.val.1^2 + p.val.2^2) := by simp only [radialPoint]; ring
    _ = _ := by rw [h, mul_one]

/-- Concrete simultaneous spokes, with no finiteness or polygonality assumption. -/
theorem JordanDisk.exists_interiorSpokes (D : JordanDisk) {ι : Type*}
    (tip : ι → Plane) (inj : Function.Injective tip) (on : ∀ i, tip i ∈ D.boundary) :
    Nonempty (D.InteriorSpokes tip) := by
  classical
  choose p hp htip using on
  let z : unitClosedDisk := ⟨(0,0), by norm_num [unitClosedDisk]⟩
  have hsq (t : UnitInterval) : t.val^2 ≤ 1 := by
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
  let sub (i : ι) (t : UnitInterval) : unitClosedDisk :=
    ⟨radialPoint (p i) t, by
      change (radialPoint (p i) t).1^2 + (radialPoint (p i) t).2^2 ≤ 1
      rw [radialNorm _ (hp i)]
      exact hsq t⟩
  have subZero (i : ι) : sub i intervalZero = z := by
    apply Subtype.ext
    simp [sub, z, radialPoint, intervalZero]
  have subOne (i : ι) : sub i intervalOne = p i := by
    apply Subtype.ext
    simp [sub, radialPoint, intervalOne]
  have sameTime (i j : ι) (t u : UnitInterval) (e : sub i t = sub j u) : t = u := by
    have en := congrArg (fun w : unitClosedDisk => w.val.1^2 + w.val.2^2) e
    change (radialPoint (p i) t).1^2 + (radialPoint (p i) t).2^2 =
      (radialPoint (p j) u).1^2 + (radialPoint (p j) u).2^2 at en
    rw [radialNorm _ (hp i), radialNorm _ (hp j)] at en
    apply Subtype.ext
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp en with h|h
    · exact h
    · linarith [t.property.1,u.property.1]
  refine ⟨⟨D.map z, ⟨z, by norm_num [z,unitOpenDisk], rfl⟩,
    fun i t => D.map (sub i t), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    rw [subZero]
  · intro i
    rw [subOne]
    exact htip i
  · intro i
    apply D.continuous.comp
    apply Continuous.subtype_mk
    unfold radialPoint
    fun_prop
  · intro i t u h
    exact sameTime i i t u (D.injective h)
  · intro i t ht
    refine ⟨sub i t, ?_, rfl⟩
    change (radialPoint (p i) t).1^2 + (radialPoint (p i) t).2^2 < 1
    rw [radialNorm _ (hp i)]
    have h1 : t.val < 1 :=
      lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
    nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1 + t.val by linarith [t.property.1])]
  · intro i j hij t u e
    have es := D.injective e
    have eu := sameTime i j t u es
    subst u
    by_contra hh
    have ht : t.val ≠ 0 := fun h => hh ⟨Subtype.ext h, Subtype.ext h⟩
    have x := congrArg (fun w : unitClosedDisk => w.val.1) es
    have y := congrArg (fun w : unitClosedDisk => w.val.2) es
    change t.val * (p i).val.1 = t.val * (p j).val.1 at x
    change t.val * (p i).val.2 = t.val * (p j).val.2 at y
    have he : p i = p j := Subtype.ext
      (Prod.ext (mul_left_cancel₀ ht x) (mul_left_cancel₀ ht y))
    exact hij (inj ((htip i).symm.trans ((congrArg D.map he).trans (htip j))))
end Q23.Repair
#print axioms Q23.Repair.JordanDisk.exists_interiorSpokes
