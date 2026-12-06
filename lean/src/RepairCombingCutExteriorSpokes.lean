import RepairCombingCutPuncturedSpokes
import RepairCombingCutInnerInvertDisk

open Set
namespace Q23.Repair

/-- A star attached to distinct boundary points and otherwise entirely
within a specified open region; in particular it can be an unbounded face. -/
structure OpenRegionSpokes (U : Set Plane) {ι : Type*} (tip : ι → Plane) where
  center : Plane
  center_mem : center ∈ U
  arc : ι → UnitInterval → Plane
  start : ∀ i, arc i intervalZero = center
  finish : ∀ i, arc i intervalOne = tip i
  continuous : ∀ i, Continuous (arc i)
  injective : ∀ i, Function.Injective (arc i)
  inside : ∀ i t, t ≠ intervalOne → arc i t ∈ U
  only_common_center : ∀ ⦃i j⦄, i ≠ j → ∀ t u,
    arc i t = arc j u → t = intervalZero ∧ u = intervalZero

def JordanDisk.InteriorSpokes.toOpenRegion {D : JordanDisk} {ι : Type*} {tip : ι → Plane}
    (S : D.InteriorSpokes tip) : OpenRegionSpokes D.openDisk tip :=
  ⟨S.center,S.center_mem,S.arc,S.start,S.finish,S.continuous,S.injective,S.inside,
    S.only_common_center⟩

/-- The unrestricted exterior of a Jordan disk admits drawably simultaneous
incidences. Inversion changes it to a punctured actual disk; no spoke uses
infinity or meets the old curve except at its own boundary endpoint. -/
theorem JordanDisk.exists_exteriorSpokes (D : JordanDisk) {ι : Type*} [Finite ι]
    (tip : ι → Plane) (inj : Function.Injective tip) (on : ∀ i, tip i ∈ D.boundary) :
    Nonempty (OpenRegionSpokes D.closedDiskᶜ tip) := by
  obtain ⟨c,hc⟩ := D.openDisk_isConnected.nonempty
  obtain ⟨B⟩ := combing_inverted_disk_exists c D hc
  let f := combingInvert c
  have iv : Function.Involutive f := combingInvert_involutive c
  have on' (i : ι) : f (tip i) ∈ B.disk.boundary := by
    rw [B.boundary]
    exact ⟨tip i,on i,rfl⟩
  obtain ⟨S,hcS,hS⟩ := B.disk.exists_interiorSpokes_avoiding
    (f ∘ tip) (iv.injective.comp inj) on' c B.center
  have outside {x : Plane} (hx : x ∈ B.disk.openDisk) (hn : x ≠ c) :
      f x ∈ D.closedDiskᶜ := by
    have hf : f x ≠ c := by
      intro eq
      apply hn
      exact iv.injective (eq.trans (combingInvert_center c).symm)
    exact (B.open_swap (f x) hf).1 (show f (f x) ∈ B.disk.openDisk from (iv x).symm ▸ hx)
  refine ⟨⟨f S.center,outside S.center_mem hcS,fun i t => f (S.arc i t),
    fun i => congrArg f (S.start i),fun i => (congrArg f (S.finish i)).trans (iv _),
    ?_,fun i => iv.injective.comp (S.injective i),
    fun i t ht => outside (S.inside i t ht) (hS i t),
    fun _ _ h t u e => S.only_common_center h t u (iv.injective e)⟩⟩
  intro i
  apply continuousOn_univ.mp
  exact (combingInvert_continuousOn c).comp (S.continuous i).continuousOn
    (fun t _ h => hS i t (mem_singleton_iff.mp h))
end Q23.Repair
#print axioms Q23.Repair.JordanDisk.exists_exteriorSpokes
