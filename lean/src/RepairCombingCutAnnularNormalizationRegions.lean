import RepairCombingCutAnnularNormalizationFiber
import RepairSaturatedJordanImage

open Set
namespace Q23.Repair
namespace AnnularContactFiber

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

private theorem outside_open_injective (p q : Plane) (hp : p ∉ A.openRegion)
    (h : X.map p = X.map q) : p = q := by
  rcases (X.fiber _ _).mp h with h' | ⟨i,hi,hj⟩
  · exact h'
  · have hn : ¬ 0 < (B.branch i).length := fun h => hp (annular_work_branch_boundary R B i h hi)
    have he := A.drawing.pathImage_eq_singleton_of_length_zero (B.branch i) (by omega)
    rw [he,mem_singleton_iff] at hi hj
    exact hi.trans hj.symm

theorem preserves_openRegion (p : Plane) : X.map p ∈ A.openRegion ↔ p ∈ A.openRegion := by
  constructor
  · intro h
    by_contra hn
    exact hn (X.fixed p hn ▸ h)
  · intro h
    by_contra hn
    have hh : X.map (X.map p) = X.map p := X.fixed _ hn
    exact hn ((X.outside_open_injective _ _ hn hh).symm ▸ h)

theorem preserves_closedRegion (p : Plane) : X.map p ∈ A.closedRegion ↔ p ∈ A.closedRegion := by
  by_cases hp : p ∈ A.openRegion
  · have hsub : A.openRegion ⊆ A.closedRegion := fun z hz =>
      ⟨combing_openDisk_subset_closedDisk _ hz.1,
        fun hh => hz.2 (combing_openDisk_subset_closedDisk _ hh)⟩
    exact iff_of_true (hsub ((X.preserves_openRegion p).mpr hp)) (hsub hp)
  · rw [X.fixed _ hp]

private theorem branch_subset_row_boundary (i : Fin B.count) (hi : 0 < (B.branch i).length) :
    ∃ k, A.drawing.pathImage (B.branch i) ⊆ (R.circle k).disk.boundary := by
  obtain ⟨k,_,hv,he⟩ := annular_work_branch_circle R B i hi
  refine ⟨k,?_⟩
  rw [← (R.circle k).image_eq_boundary]
  rintro p (⟨v,hv',rfl⟩|hp)
  · exact Or.inl ⟨v,hv hv',rfl⟩
  · obtain ⟨e,he'⟩ := mem_iUnion.mp hp
    obtain ⟨hE,hp⟩ := mem_iUnion.mp he'
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he hE,hp⟩⟩)

theorem row_regions_saturated (j : Fin a) {p q : Plane} (hpq : X.map p = X.map q) :
    (p ∈ (R.circle j).disk.openDisk ↔ q ∈ (R.circle j).disk.openDisk) ∧
    (p ∈ (R.circle j).disk.closedDisk ↔ q ∈ (R.circle j).disk.closedDisk) := by
  rcases (X.fiber _ _).mp hpq with rfl|⟨i,hi,hj⟩
  · exact ⟨Iff.rfl,Iff.rfl⟩
  by_cases hpos : 0 < (B.branch i).length
  · obtain ⟨k,hk⟩ := branch_subset_row_boundary i hpos
    have h₁ := hk hi
    have h₂ := hk hj
    rw [(R.circle k).disk.boundary_eq_closed_sdiff_open] at h₁ h₂
    rcases lt_trichotomy j.val k.val with h|h|h
    · have hh₁ := R.nested j k h h₁.1
      have hh₂ := R.nested j k h h₂.1
      exact ⟨iff_of_true hh₁ hh₂,
        iff_of_true (combing_openDisk_subset_closedDisk _ hh₁) (combing_openDisk_subset_closedDisk _ hh₂)⟩
    · have he : j = k := Fin.ext h
      subst k
      exact ⟨iff_of_false h₁.2 h₂.2,iff_of_true h₁.1 h₂.1⟩
    · have hh₁ : p ∉ (R.circle j).disk.closedDisk := fun hh => h₁.2 (R.nested k j h hh)
      have hh₂ : q ∉ (R.circle j).disk.closedDisk := fun hh => h₂.2 (R.nested k j h hh)
      exact ⟨iff_of_false (fun hh => hh₁ (combing_openDisk_subset_closedDisk _ hh))
          (fun hh => hh₂ (combing_openDisk_subset_closedDisk _ hh)),iff_of_false hh₁ hh₂⟩
  · have he := A.drawing.pathImage_eq_singleton_of_length_zero (B.branch i) (by omega)
    rw [he,mem_singleton_iff] at hi hj
    rw [hi,hj]
    exact ⟨Iff.rfl,Iff.rfl⟩

/-- Any exact Jordan realization of a normalized row has the actual image
open and closed regions. No choice of graph center or side label is needed. -/
theorem row_image_regions (j : Fin a) (J : JordanDisk)
    (hJ : J.boundary = X.map '' (R.circle j).disk.boundary) :
    X.map '' (R.circle j).disk.openDisk = J.openDisk ∧
    X.map '' (R.circle j).disk.closedDisk = J.closedDisk :=
  (R.circle j).disk.image_regions_of_saturated_boundary J X.proper X.surjective hJ.symm
    (fun _ _ h => (X.row_regions_saturated j h).1)
    (fun _ _ h => (X.row_regions_saturated j h).2)

end AnnularContactFiber
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.preserves_closedRegion
#print axioms Q23.Repair.AnnularContactFiber.row_regions_saturated
#print axioms Q23.Repair.AnnularContactFiber.row_image_regions
