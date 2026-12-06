import RepairCombingCutPlanarTwoNests

open Set
namespace Q23.Repair

private theorem open_sub_closed (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rw [← D.closure_openDisk]
  exact subset_closure

/-- Disjoint genuine essential seams around the same interior mark are
strictly nested. Inclusion is between closed and open disks; there is no
vertex-only nesting premise. -/
theorem JordanDisk.strict_nesting_of_common_mark
    (A B : JordanDisk) {m : Plane} (hA : m ∈ A.openDisk) (hB : m ∈ B.openDisk)
    (dis : Disjoint A.boundary B.boundary) :
    A.closedDisk ⊆ B.openDisk ∨ B.closedDisk ⊆ A.openDisk := by
  have strengthen (D E : JordanDisk)
      (hh : Disjoint D.boundary E.boundary) (h : D.closedDisk ⊆ E.closedDisk) :
      D.closedDisk ⊆ E.openDisk := by
    intro x hx
    by_cases ho : x ∈ D.openDisk
    · exact JordanDisk.openDisk_subset_of_closedDisk_subset h ho
    · by_contra hn
      have hd : x ∈ D.boundary := by rw [D.boundary_eq_closed_sdiff_open]; exact ⟨hx,ho⟩
      have he : x ∈ E.boundary := by rw [E.boundary_eq_closed_sdiff_open]; exact ⟨h hx,hn⟩
      exact disjoint_left.mp hh hd he
  by_cases AB : A.closedDisk ⊆ B.closedDisk
  · exact Or.inl (strengthen A B dis AB)
  · by_cases BA : B.closedDisk ⊆ A.closedDisk
    · exact Or.inr (strengthen B A dis.symm BA)
    · exact (disjoint_left.mp
        (A.closedDisk_disjoint_of_disjoint_boundary_incomparable B dis AB BA)
        (open_sub_closed A hA) (open_sub_closed B hB)).elim

/-- In a finite disjoint essential-cut family, a point off all seams
has a pair of consecutive cuts around it whenever a lower and an upper
cut both exist. The parameter of a cut is its actual Jordan disk. -/
theorem exists_consecutive_essential_seams {ι : Type*} [Finite ι]
    (D : ι → JordanDisk) (m x : Plane) (around : ∀ i, m ∈ (D i).openDisk)
    (pair : Pairwise (fun i j => Disjoint (D i).boundary (D j).boundary))
    (off : ∀ i, x ∉ (D i).boundary)
    (lower : ∃ i, x ∉ (D i).closedDisk)
    (upper : ∃ j, x ∈ (D j).openDisk) :
    ∃ i j, i ≠ j ∧ (D i).closedDisk ⊆ (D j).openDisk ∧
      (x ∈ (D j).openDisk ∧ x ∉ (D i).closedDisk) ∧
      ∀ k, (D k).closedDisk ⊆ (D i).closedDisk ∨ (D j).closedDisk ⊆ (D k).closedDisk := by
  classical
  have total {i j : ι} (h : i ≠ j) : (D i).closedDisk ⊆ (D j).openDisk ∨
      (D j).closedDisk ⊆ (D i).openDisk :=
    (D i).strict_nesting_of_common_mark (D j) (around i) (around j) (pair h)
  let f (i : ι) := (D i).closedDisk
  have fin : Finite ι := inferInstance
  let A : Set (Set Plane) := f '' {i | x ∉ (D i).closedDisk}
  let B : Set (Set Plane) := f '' {i | x ∈ (D i).openDisk}
  have hA : A.Finite := (Set.toFinite _).image _
  have hB : B.Finite := (Set.toFinite _).image _
  obtain ⟨a,ha,top⟩ := hA.exists_maximal (by
    obtain ⟨i,hi⟩ := lower
    exact ⟨f i,i,hi,rfl⟩)
  obtain ⟨b,hb,bot⟩ := hB.exists_minimal (by
    obtain ⟨j,hj⟩ := upper
    exact ⟨f j,j,hj,rfl⟩)
  obtain ⟨i,hi,ri⟩ := ha
  obtain ⟨j,hj,rj⟩ := hb
  subst a
  subst b
  have hi' : x ∉ (D i).closedDisk := hi
  have hj' : x ∈ (D j).openDisk := hj
  have ne : i ≠ j := fun e => hi' (e.symm ▸ open_sub_closed _ hj')
  have nest : (D i).closedDisk ⊆ (D j).openDisk := by
    rcases total ne with h|h
    · exact h
    · exact (hi' (open_sub_closed _ (h (open_sub_closed _ hj')))).elim
  refine ⟨i,j,ne,nest,⟨hj',hi'⟩,?_⟩
  intro k
  by_cases ki : k = i
  · exact Or.inl (ki ▸ subset_rfl)
  by_cases kj : k = j
  · exact Or.inr (kj ▸ subset_rfl)
  by_cases hk : x ∈ (D k).closedDisk
  · have hko : x ∈ (D k).openDisk := by
      by_contra hh
      apply off k
      rw [(D k).boundary_eq_closed_sdiff_open]
      exact ⟨hk,hh⟩
    right
    rcases total kj with hab|hab
    · exact bot ⟨k,hko,rfl⟩ (hab.trans (open_sub_closed _))
    · exact hab.trans (open_sub_closed _)
  · left
    rcases total ki with hab|hab
    · exact hab.trans (open_sub_closed _)
    · exact top ⟨k,hk,rfl⟩ (hab.trans (open_sub_closed _))

end Q23.Repair
#print axioms Q23.Repair.exists_consecutive_essential_seams
