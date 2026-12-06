import RepairDryWellSideStrip
import RepairTightenChord

open Set
namespace Q23.Repair

/-- A genuine Jordan strip cannot connect opposite boundary intervals
without meeting the separating crosscut. The boundary intervals need not be
parameterized, straight, polygonal, or explicitly assigned to cut sides. -/
theorem ClosedDiskCrosscutSides.alternating_boundary_intersection
    {D : JordanDisk} {P U V X : Set Plane} (S : ClosedDiskCrosscutSides D P)
    (hD : D.boundary ⊆ (U ∪ V) ∪ P) (hU : U ⊆ D.boundary) (hV : V ⊆ D.boundary)
    (hu : IsPreconnected U) (hv : IsPreconnected V)
    (huP : Disjoint U P) (hvP : Disjoint V P)
    (hX : X ⊆ D.closedDisk) (hx : IsPreconnected X)
    (hXu : (X ∩ U).Nonempty) (hXv : (X ∩ V).Nonempty) :
    (X ∩ P).Nonempty := by
  have hd : D.boundary ⊆ D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open]
    exact sdiff_subset
  obtain ⟨u,hxu,hu'⟩ := hXu
  obtain ⟨v,hxv,hv'⟩ := hXv
  have loc (W : Set Plane) (hw : W ⊆ D.closedDisk) (hp : Disjoint W P)
      (hc : IsPreconnected W) (x : Plane) (hx : x ∈ W) :
      W ⊆ S.first.closedDisk \ P ∨ W ⊆ S.second.closedDisk \ P := by
    have hm : W ⊆ D.closedDisk \ P := fun _ h => ⟨hw h,disjoint_left.mp hp h⟩
    have hh := hc.subset_connectedComponentIn hx hm
    have hxu : x ∈ S.first.closedDisk ∪ S.second.closedDisk := S.closed_union.symm ▸ hw hx
    rcases hxu with h|h
    · exact Or.inl (S.first_component x ⟨h,(hm hx).2⟩ ▸ hh)
    · exact Or.inr (S.second_component x ⟨h,(hm hx).2⟩ ▸ hh)
  have same (A A' : JordanDisk) (hPA : P ⊆ A.closedDisk)
      (hInt : A.closedDisk ∩ A'.closedDisk = P)
      (hA'D : A'.closedDisk ⊆ D.closedDisk)
      (hA' : A'.openDisk ⊆ A'.closedDisk \ P)
      (hUL : U ⊆ A.closedDisk \ P) (hVL : V ⊆ A.closedDisk \ P) : False := by
    have hds : D.boundary ⊆ A.closedDisk := hD.trans
      (union_subset (union_subset (hUL.trans sdiff_subset) (hVL.trans sdiff_subset)) hPA)
    have hc := D.closedDisk_subset_of_boundary_subset A hds
    obtain ⟨y,hy⟩ := A'.openDisk_isConnected.nonempty
    have hy' : y ∈ A'.closedDisk := (hA' hy).1
    exact (hA' hy).2 (hInt ▸ ⟨hc (hA'D hy'),hy'⟩)
  have hp' : P ⊆ S.first.closedDisk ∩ S.second.closedDisk := by rw [S.closed_inter]
  have path_wrong (A A' : JordanDisk)
      (hA : ∀ x ∈ A.closedDisk \ P,
        connectedComponentIn (D.closedDisk \ P) x = A.closedDisk \ P)
      (hAA' : A.closedDisk ∩ A'.closedDisk = P)
      {u v : Plane} (hu : u ∈ X) (hv : v ∈ X)
      (huA : u ∈ A.closedDisk \ P) (hvA : v ∈ A'.closedDisk \ P) :
      (X ∩ P).Nonempty := by
    by_contra hn
    have hX' : X ⊆ D.closedDisk \ P :=
      fun x h => ⟨hX h,fun hp => hn ⟨x,h,hp⟩⟩
    have hp := hx.subset_connectedComponentIn hu hX'
    rw [hA u huA] at hp
    exact hvA.2 (hAA' ▸ ⟨(hp hv).1,hvA.1⟩)
  rcases loc U (hU.trans hd) huP hu u hu' with A|A <;>
    rcases loc V (hV.trans hd) hvP hv v hv' with B|B
  · exact (same S.first S.second (fun _ h => (hp' h).1) S.closed_inter
      (S.closed_union ▸ subset_union_right) (S.second_open_subset _ _) A B).elim
  · exact path_wrong _ _ S.first_component S.closed_inter hxu hxv (A hu') (B hv')
  · exact path_wrong _ _ S.first_component S.closed_inter hxv hxu (B hv') (A hu')
  · exact (same S.second S.first (fun _ h => (hp' h).2) ((inter_comm _ _).trans S.closed_inter)
      (S.closed_union ▸ subset_union_left) (S.first_open_subset _ _) A B).elim

#print axioms ClosedDiskCrosscutSides.alternating_boundary_intersection
end Q23.Repair
