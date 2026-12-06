import RepairPlane

open Set
namespace Q23.Repair

/-- Two legs are forced by actual coverage of the innermost circle and
singleton top contacts. This is not additional input to the preparation. -/
theorem dryWell_preparation_at_least_two_legs {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {w : ℕ} (hw : 0 < w)
    (C : NestedJordanCycles D w) (n : ℕ) (P : Fin n → GraphPath G)
    (lev : Fin n → Fin w)
    (hcover : ∀ k v, v ∈ (C.circle k).cycle.vertexSet → ∃ i, v ∈ (P i).vertexSet)
    (hlow : ∀ i k, k.val < (lev i).val → pathCycleVertices (P i) (C.circle k).cycle = ∅)
    (htop : ∀ i, (pathCycleVertices (P i) (C.circle (lev i)).cycle).ncard = 1) :
    2 ≤ n := by
  classical
  let bottom : Fin w := ⟨0,hw⟩
  let Q := (C.circle bottom).cycle
  have hQ := Q.length_ge_two
  let a : Fin Q.length := ⟨0,by omega⟩
  let b : Fin Q.length := ⟨1,by omega⟩
  obtain ⟨i,hi⟩ := hcover bottom (Q.vertex a) ⟨a,rfl⟩
  obtain ⟨j,hj⟩ := hcover bottom (Q.vertex b) ⟨b,rfl⟩
  have hne : i ≠ j := by
    intro he
    subst j
    have hm : Q.vertex a ∈ pathCycleVertices (P i) Q := ⟨hi,⟨a,rfl⟩⟩
    have hn : Q.vertex b ∈ pathCycleVertices (P i) Q := ⟨hj,⟨b,rfl⟩⟩
    have hlev : lev i = bottom := by
      apply Fin.ext
      by_contra h
      have hb : bottom.val < (lev i).val := by
        change 0 < (lev i).val
        change (lev i).val ≠ 0 at h
        omega
      change Q.vertex a ∈ pathCycleVertices (P i) (C.circle bottom).cycle at hm
      rw [hlow i bottom hb] at hm
      exact hm
    have ht := htop i
    rw [hlev] at ht
    obtain ⟨v,hv⟩ := ncard_eq_one.mp ht
    change Q.vertex a ∈ pathCycleVertices (P i) (C.circle bottom).cycle at hm
    change Q.vertex b ∈ pathCycleVertices (P i) (C.circle bottom).cycle at hn
    rw [hv] at hm hn
    have h : Q.vertex a = Q.vertex b := (show Q.vertex a = v from hm).trans
      (show Q.vertex b = v from hn).symm
    have h' := congrArg Fin.val (Q.vertex_injective h)
    change (0:ℕ) = 1 at h'
    omega
  have hi' := i.isLt
  have hj' := j.isLt
  have hne' := Fin.val_ne_of_ne hne
  omega

end Q23.Repair
#print axioms Q23.Repair.dryWell_preparation_at_least_two_legs
