import RepairCombingCutDiskSpokes

open Set
namespace Q23.Repair

/-- The indexed incidences of a radial overlay are genuine topological arcs.
A crossing of two stars can occur only at a shared old tip or at a single
face center for distinct incidence edges of the same star. -/
structure DiskFaceStars {F : Type*} (S : Set Plane) (D : F → JordanDisk)
    (I : F → Type*) (tip : ∀ f, I f → Plane) where
  star : ∀ f, (D f).InteriorSpokes (tip f)
  center_off : ∀ f, (star f).center ∉ S
  center_injective : Function.Injective (fun f => (star f).center)
  meets_carrier : ∀ f i t, (star f).arc i t ∈ S ↔ t = intervalOne
  center_on_arc : ∀ f g i t, (star g).arc i t = (star f).center →
    f = g ∧ t = intervalZero
  across_faces : ∀ ⦃f g⦄, f ≠ g → ∀ i j t u,
    (star f).arc i t = (star g).arc j u →
      t = intervalOne ∧ u = intervalOne ∧ tip f i = tip g j

theorem diskFaceStars_of_disjoint_open_faces {F : Type*}
    (S : Set Plane) (D : F → JordanDisk)
    (I : F → Type*) (tip : ∀ f, I f → Plane)
    (on : ∀ f i, tip f i ∈ (D f).boundary)
    (inside_disjoint : ∀ f, Disjoint (D f).openDisk S)
    (between_faces : Pairwise (fun f g => Disjoint (D f).openDisk (D g).openDisk))
    (incidence_unique : ∀ f, Function.Injective (tip f))
    (on_carrier : ∀ f i, tip f i ∈ S) :
    Nonempty (DiskFaceStars S D I tip) := by
  classical
  let star (f : F) := Classical.choice ((D f).exists_interiorSpokes (tip f)
    (incidence_unique f) (on f))
  have off (f : F) : (star f).center ∉ S :=
    fun h => Set.disjoint_left.mp (inside_disjoint f) (star f).center_mem h
  have meets (f : F) (i : I f) (t : UnitInterval) :
      (star f).arc i t ∈ S ↔ t = intervalOne := by
    constructor
    · intro h
      by_contra ht
      exact Set.disjoint_left.mp (inside_disjoint f) ((star f).inside i t ht) h
    · intro h
      rw [h,(star f).finish]
      exact on_carrier f i
  refine ⟨⟨star,off,?_,meets,?_,?_⟩⟩
  · intro f g eq
    change (star f).center = (star g).center at eq
    by_contra hne
    exact Set.disjoint_left.mp (between_faces hne) (star f).center_mem
      (eq.symm ▸ (star g).center_mem)
  · intro f g i t e
    have ht : t ≠ intervalOne := by
      intro h
      exact off f (e ▸ (meets g i t).2 h)
    have eq : f = g := by
      by_contra hne
      exact Set.disjoint_left.mp (between_faces hne) (star f).center_mem
        (e ▸ (star g).inside i t ht)
    subst f
    exact ⟨rfl, (star g).injective i (e.trans ((star g).start i).symm)⟩
  · intro f g hfg i j t u h
    have ht : t = intervalOne := by
      by_contra hnt
      by_cases hu : u = intervalOne
      · exact hnt ((meets f i t).1 (h.symm ▸ (meets g j u).2 hu))
      · exact Set.disjoint_left.mp (between_faces hfg) ((star f).inside i t hnt)
          (h.symm ▸ (star g).inside j u hu)
    have hu := (meets g j u).1 (h ▸ (meets f i t).2 ht)
    exact ⟨ht, hu, by rw [ht,hu,(star f).finish,(star g).finish] at h; exact h⟩
end Q23.Repair
#print axioms Q23.Repair.diskFaceStars_of_disjoint_open_faces
