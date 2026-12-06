import RepairDryWellArmStrips
import RepairSchoenfliesDrySide
import Mathlib.Topology.Subpath

open Set
namespace Q23.Repair

private theorem diskOpen_subset_closed_cap (K : JordanDisk) : K.openDisk ⊆ K.closedDisk := by
  rintro _ ⟨v,_,rfl⟩
  exact ⟨v,rfl⟩

private theorem crosscutSide_left_closed_cap {K : JordanDisk} {P : Set Plane}
    (S : ClosedDiskCrosscutSides K P) : P ⊆ S.first.closedDisk := by
  intro x hx
  have H : x ∈ S.first.closedDisk ∩ S.second.closedDisk := S.closed_inter.symm ▸ hx
  exact H.1

private theorem crosscutSide_right_closed_cap {K : JordanDisk} {P : Set Plane}
    (S : ClosedDiskCrosscutSides K P) : P ⊆ S.second.closedDisk := by
  intro x hx
  have H : x ∈ S.first.closedDisk ∩ S.second.closedDisk := S.closed_inter.symm ▸ hx
  exact H.2

/-- Restricting a true disk crosscut to a strictly nested disk gives the two
literal closed intersections with the original side disks, provided the
restricted crosscut has a point strictly inside that nested disk. -/
theorem ClosedDiskCrosscutSides.match_nested_caps
    {D K : JordanDisk} {P Q : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (B : ClosedDiskCrosscutSides K Q)
    (hKD : K.closedDisk ⊆ D.openDisk)
    (hQ : K.closedDisk ∩ P = Q)
    (hvisit : (K.openDisk ∩ P).Nonempty) :
    (K.closedDisk ∩ S.first.closedDisk = B.first.closedDisk ∧
      K.closedDisk ∩ S.second.closedDisk = B.second.closedDisk) ∨
    (K.closedDisk ∩ S.first.closedDisk = B.second.closedDisk ∧
      K.closedDisk ∩ S.second.closedDisk = B.first.closedDisk) := by
  have inside (A : JordanDisk) (hA : A.openDisk ⊆ K.closedDisk \ Q) :
      A.openDisk ⊆ S.first.openDisk ∪ S.second.openDisk := by
    rw [← S.open_union]
    exact fun x hx => ⟨hKD (hA hx).1,fun hp => (hA hx).2 (hQ ▸ ⟨(hA hx).1,hp⟩)⟩
  have match_side (A : JordanDisk) (hA : A.openDisk ⊆ K.closedDisk \ Q) :
      A.openDisk ⊆ S.first.openDisk ∨ A.openDisk ⊆ S.second.openDisk :=
    A.openDisk_isConnected.isPreconnected.subset_or_subset S.first.openDisk_isOpen
      S.second.openDisk_isOpen S.open_disjoint (inside A hA)
  have reach (A : JordanDisk) (hA : P ⊆ A.closedDisk) : (K.openDisk ∩ A.openDisk).Nonempty := by
    obtain ⟨x,hx,hpx⟩ := hvisit
    have h := hA hpx
    rw [← A.closure_openDisk,mem_closure_iff_nhds] at h
    exact h K.openDisk (K.openDisk_isOpen.mem_nhds hx)
  have cant (A A' : JordanDisk) (hA : P ⊆ A'.closedDisk)
      (hnot : Disjoint A'.openDisk P) (hds : Disjoint A.openDisk A'.openDisk)
      (ha : B.first.openDisk ⊆ A.openDisk) (hb : B.second.openDisk ⊆ A.openDisk) : False := by
    obtain ⟨x,hx,hx'⟩ := reach A' hA
    have hxo : x ∉ P := disjoint_left.mp hnot hx'
    have hxsub : x ∈ B.first.openDisk ∪ B.second.openDisk := by
      rw [← B.open_union]
      exact ⟨hx,fun h => hxo (hQ.symm ▸ h).2⟩
    exact disjoint_left.mp hds (hxsub.elim (fun h => ha h) (fun h => hb h)) hx'
  -- Two closed restrictions are compared by the partition of K and the
  -- overlap equations, after extending the open subset by closure.
  have finish (A A' U V : JordanDisk) (hu : U.openDisk ⊆ A.openDisk)
      (hv : V.openDisk ⊆ A'.openDisk) (hun : U.closedDisk ∪ V.closedDisk = K.closedDisk)
      (hQboth : Q ⊆ U.closedDisk ∩ V.closedDisk)
      (hPboth : A.closedDisk ∩ A'.closedDisk = P) :
      K.closedDisk ∩ A.closedDisk = U.closedDisk ∧
      K.closedDisk ∩ A'.closedDisk = V.closedDisk := by
    have sub (R Z : JordanDisk) (h : R.openDisk ⊆ Z.openDisk) : R.closedDisk ⊆ Z.closedDisk := by
      rw [← R.closure_openDisk,← Z.closure_openDisk]
      exact closure_mono h
    have su := sub U A hu
    have sv := sub V A' hv
    have sK {x : Plane} (h : x ∈ K.closedDisk) : x ∈ U.closedDisk ∨ x ∈ V.closedDisk := by
      change x ∈ U.closedDisk ∪ V.closedDisk
      rwa [hun]
    constructor
    · apply Subset.antisymm
      · rintro x ⟨hk,ha⟩
        rcases sK hk with h|h
        · exact h
        · have hp : x ∈ P := hPboth ▸ ⟨ha,sv h⟩
          exact (hQboth (hQ ▸ ⟨hk,hp⟩)).1
      · exact fun x h => ⟨hun ▸ Or.inl h,su h⟩
    · apply Subset.antisymm
      · rintro x ⟨hk,ha⟩
        rcases sK hk with h|h
        · have hp : x ∈ P := hPboth ▸ ⟨su h,ha⟩
          exact (hQboth (hQ ▸ ⟨hk,hp⟩)).2
        · exact h
      · exact fun x h => ⟨hun ▸ Or.inr h,sv h⟩
  have hmeet : Q ⊆ B.first.closedDisk ∩ B.second.closedDisk := by rw [B.closed_inter]
  have hf : B.first.openDisk ⊆ K.closedDisk \ Q := by
    intro x hx
    have hx' := B.first_open_subset K Q hx
    exact ⟨B.closed_union ▸ Or.inl hx'.1,hx'.2⟩
  have hs : B.second.openDisk ⊆ K.closedDisk \ Q := by
    intro x hx
    have hx' := B.second_open_subset K Q hx
    exact ⟨B.closed_union ▸ Or.inr hx'.1,hx'.2⟩
  rcases match_side B.first hf with h₁|h₁ <;>
    rcases match_side B.second hs with h₂|h₂
  · exact (cant S.first S.second (crosscutSide_right_closed_cap S) (disjoint_left.mpr (fun _ h => (S.second_open_subset _ _ h).2)) S.open_disjoint h₁ h₂).elim
  · exact Or.inl (finish _ _ _ _ h₁ h₂ B.closed_union hmeet S.closed_inter)
  · exact Or.inr (finish _ _ _ _ h₂ h₁ ((union_comm _ _).trans B.closed_union)
      (fun _ h => ⟨(hmeet h).2,(hmeet h).1⟩) S.closed_inter)
  · exact (cant S.second S.first (crosscutSide_left_closed_cap S) (disjoint_left.mpr (fun _ h => (S.first_open_subset _ _ h).2)) S.open_disjoint.symm h₁ h₂).elim

#print axioms ClosedDiskCrosscutSides.match_nested_caps
end Q23.Repair
