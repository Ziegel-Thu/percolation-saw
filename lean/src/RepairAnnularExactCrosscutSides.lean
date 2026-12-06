import RepairAnnularMarkedDisks
import RepairStripBoundaryOrder

open Set
namespace Q23.Repair

/-- An exact proper cut assigns the two original boundary arcs to the two
disk sides. This supplements the decomposition with actual side arc
identities (up to the shared cut endpoints). -/
theorem ClosedDiskCrosscutSides.boundaries_from_original_arcs
    {D : JordanDisk} {P : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (A B : Set Plane) (p q : Plane) (hab : A ∪ B = D.boundary)
    (hcut : D.boundary ∩ P = {p,q})
    (hap : p ∈ A) (haq : q ∈ A) (hbp : p ∈ B) (hbq : q ∈ B)
    (ha : IsConnected (A \ {p,q})) (hb : IsConnected (B \ {p,q})) :
    (S.first.boundary = A ∪ P ∧ S.second.boundary = B ∪ P) ∨
    (S.first.boundary = B ∪ P ∧ S.second.boundary = A ∪ P) := by
  have psub : {p,q} ⊆ P := hcut ▸ inter_subset_right
  have hAs : A ⊆ D.boundary := hab ▸ subset_union_left
  have hBs : B ⊆ D.boundary := hab ▸ subset_union_right
  have boundC : D.boundary ⊆ D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open]; exact sdiff_subset
  have loc (Y : Set Plane) (hY : Y ⊆ D.boundary) (hc : IsConnected (Y \ {p,q})) :
      Y ⊆ S.first.closedDisk ∨ Y ⊆ S.second.closedDisk := by
    obtain ⟨y,hy⟩ := hc.nonempty
    have hs : Y \ {p,q} ⊆ D.closedDisk \ P := by
      intro z hz
      exact ⟨boundC (hY hz.1),fun hp => hz.2 (hcut ▸ ⟨hY hz.1,hp⟩)⟩
    have hcomp := hc.isPreconnected.subset_connectedComponentIn hy hs
    have hu : y ∈ S.first.closedDisk ∪ S.second.closedDisk := S.closed_union.symm ▸ (hs hy).1
    have addBack (E : JordanDisk) (he : P ⊆ E.closedDisk)
        (hY : Y \ {p,q} ⊆ E.closedDisk \ P) : Y ⊆ E.closedDisk := by
      intro z hz
      by_cases h : z ∈ ({p,q} : Set Plane)
      · exact he (psub h)
      · exact (hY ⟨hz,h⟩).1
    have hps : P ⊆ S.first.closedDisk ∩ S.second.closedDisk := S.closed_inter.symm ▸ subset_rfl
    rcases hu with hu | hu
    · rw [S.first_component y ⟨hu,(hs hy).2⟩] at hcomp
      exact Or.inl (addBack S.first (hps.trans inter_subset_left) hcomp)
    · rw [S.second_component y ⟨hu,(hs hy).2⟩] at hcomp
      exact Or.inr (addBack S.second (hps.trans inter_subset_right) hcomp)
  have noSame (U V : JordanDisk) (hUV : U.closedDisk ∩ V.closedDisk = P)
      (hUnion : U.closedDisk ∪ V.closedDisk = D.closedDisk)
      (hv : V.openDisk ⊆ V.closedDisk \ P)
      (hla : A ⊆ U.closedDisk) (hlb : B ⊆ U.closedDisk) : False := by
    have hC := D.closedDisk_subset_of_boundary_subset U (hab ▸ union_subset hla hlb)
    obtain ⟨z,hz⟩ := V.openDisk_isConnected.nonempty
    exact (hv hz).2 (hUV ▸ ⟨hC (hUnion ▸ Or.inr (hv hz).1),(hv hz).1⟩)
  have face (U V : JordanDisk) (X Y T T' : Set Plane)
      (hU : U.boundary = T ∪ P) (hV : V.boundary = T' ∪ P)
      (hT : T ∪ T' = D.boundary)
      (hxy : X ∪ Y = D.boundary)
      (hInt : U.closedDisk ∩ V.closedDisk = P)
      (hx : X ⊆ U.closedDisk) (hy : Y ⊆ V.closedDisk) :
      U.boundary = X ∪ P := by
    rw [hU]
    have htB : T ⊆ D.boundary := hT ▸ subset_union_left
    have ht'B : T' ⊆ D.boundary := hT ▸ subset_union_right
    have hTinside : T ⊆ U.closedDisk := by
      intro z hz
      have hh : z ∈ U.boundary := hU.symm ▸ Or.inl hz
      rw [U.boundary_eq_closed_sdiff_open] at hh
      exact hh.1
    have hT'inside : T' ⊆ V.closedDisk := by
      intro z hz
      have hh : z ∈ V.boundary := hV.symm ▸ Or.inl hz
      rw [V.boundary_eq_closed_sdiff_open] at hh
      exact hh.1
    ext z
    constructor
    · rintro (ht | hp)
      · rcases (show z ∈ X ∪ Y from hxy.symm ▸ htB ht) with hx' | hy'
        · exact Or.inl hx'
        · exact Or.inr (hInt ▸ ⟨hTinside ht,hy hy'⟩)
      · exact Or.inr hp
    · rintro (hx' | hp)
      · rcases (show z ∈ T ∪ T' from hT.symm ▸ (hxy ▸ Or.inl hx')) with ht | ht'
        · exact Or.inl ht
        · exact Or.inr (hInt ▸ ⟨hx hx',hT'inside ht'⟩)
      · exact Or.inr hp
  rcases loc A hAs ha with hA | hA <;> rcases loc B hBs hb with hB | hB
  · exact (noSame S.first S.second S.closed_inter S.closed_union (S.second_open_subset _ _) hA hB).elim
  · exact Or.inl ⟨face _ _ _ _ _ _ S.first_boundary S.second_boundary S.boundary_union hab
      S.closed_inter hA hB,
      face _ _ _ _ _ _ S.second_boundary S.first_boundary
        ((union_comm _ _).trans S.boundary_union) ((union_comm _ _).trans hab)
        ((inter_comm _ _).trans S.closed_inter) hB hA⟩
  · exact Or.inr ⟨face _ _ _ _ _ _ S.first_boundary S.second_boundary S.boundary_union
      ((union_comm _ _).trans hab) S.closed_inter hB hA,
      face _ _ _ _ _ _ S.second_boundary S.first_boundary
        ((union_comm _ _).trans S.boundary_union) hab
        ((inter_comm _ _).trans S.closed_inter) hA hB⟩
  · exact (noSame S.second S.first ((inter_comm _ _).trans S.closed_inter)
      ((union_comm _ _).trans S.closed_union) (S.first_open_subset _ _) hA hB).elim

#print axioms ClosedDiskCrosscutSides.boundaries_from_original_arcs
end Q23.Repair
