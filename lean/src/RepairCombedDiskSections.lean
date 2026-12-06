import RepairCombedDiskBonds
import RepairLinkageClip

open Set
namespace Q23.Repair

theorem PhysicalBand.rail_image_disjoint {a q : ℕ} (B : PhysicalBand a q)
    {j k : Fin q} (h : j ≠ k) :
    Disjoint (B.annulus.drawing.pathImage (B.railData.rail j))
      (B.annulus.drawing.pathImage (B.railData.rail k)) :=
  (show PathLinkage B.graph from ⟨q,B.railData.rail,B.railData.rails_disjoint⟩).pathImage_disjoint
    B.annulus.drawing h

/-- One selected physical rail's complete crossing (possibly a segment, not
necessarily a point), carried into the actual recovered walk's indices. -/
def CombedOneRailCrossing : Prop :=
  ∀ {a q : ℕ} {v : Vertex} {m : ℕ}
    (B : PhysicalBand a q) (Q : SAW v m)
    (b : ℕ) (hfit : 2*b+2 ≤ a) (i : Fin a)
    (_hi₁ : b+1 < i.val) (_hi₂ : i.val+1 < a-1-b)
    (S : Finset (Fin q))
    (_hstart : endpointVertexPoint (Q.vertices 0) ∉ (B.endpointCircle i).disk.boundary)
    (_hend : endpointVertexPoint (Q.vertices (Fin.last m)) ∉ (B.endpointCircle i).disk.boundary)
    (_htrace : endpointWalkTrace Q ∩ B.railData.toWeakRailedAnnulus.trimOpen b hfit =
      (⋃ j ∈ S, B.annulus.drawing.pathImage (B.railData.rail j)) ∩
        B.railData.toWeakRailedAnnulus.trimOpen b hfit)
    (j : Fin q), j ∈ S →
    ∃ u w : ℕ, endpointTrueCrossing (B.endpointCircle i).disk Q u w ∧
      endpointWalkSection Q u w =
        (B.endpointCircle i).disk.boundary ∩ B.annulus.drawing.pathImage (B.railData.rail j)

theorem combed_indexed_crossings_of_one_rail (one : CombedOneRailCrossing) :
    CombedIndexedRowCrossings := by
  classical
  intro ω A n v P e C Q S b hfit i h₀ h₂ hcard hstart hend htrace
  let B := C.B
  have HI₁ : b+1 < i.val := by omega
  have HI₂ : i.val+1 < bandCircleCount n-1-b := by omega
  choose u w hu hw using fun j : S =>
    one B Q.2 b hfit i HI₁ HI₂ S hstart hend htrace j j.property
  let f := fun j : S => (u j,w j)
  let F := S.attach.image f
  refine ⟨F,(Finset.card_image_le.trans (by simpa)),?_,?_,?_⟩
  · intro ab hab
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hab
    exact hu j
  · intro ab hab cd hcd hneq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hab
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hcd
    have hjk : j.val ≠ k.val := by
      intro he
      exact hneq (congrArg f (Subtype.ext he))
    change w j < u k ∨ w k < u j
    by_contra hn
    have H := not_or.mp hn
    have hJ := hu j
    have hK := hu k
    let t := max (u j) (u k)
    have htJ : t ≤ w j := max_le hJ.2.1 (by omega)
    have htK : t ≤ w k := max_le (by omega) hK.2.1
    let x : Fin (Q.1+1) := ⟨t,by have := hJ.2.2.1; omega⟩
    have hxJ : endpointVertexPoint (Q.2.vertices x) ∈ endpointWalkSection Q.2 (u j) (w j) :=
      Or.inl ⟨x,le_max_left _ _,htJ,rfl⟩
    have hxK : endpointVertexPoint (Q.2.vertices x) ∈ endpointWalkSection Q.2 (u k) (w k) :=
      Or.inl ⟨x,le_max_right _ _,htK,rfl⟩
    rw [hw j] at hxJ
    rw [hw k] at hxK
    exact disjoint_left.mp (B.rail_image_disjoint hjk) hxJ.2 hxK.2
  · rw [Set.inter_comm]
    have hc := (combed_row_exact_contacts C Q b hfit i (by omega) (by omega) S htrace).1
    rw [hc]
    ext p
    constructor
    · intro hp
      obtain ⟨j,hj,hp'⟩ := mem_iUnion₂.mp hp
      let k : S := ⟨j,hj⟩
      exact ⟨f k,Finset.mem_image.mpr ⟨k,by simp,rfl⟩,(hw k).symm ▸ hp'⟩
    · rintro ⟨ab,hab,hp⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hab
      have hh : p ∈ endpointWalkSection Q.2 (u j) (w j) := hp
      rw [hw j] at hh
      exact mem_iUnion₂.mpr ⟨j.val,j.property,hh⟩

end Q23.Repair
#print axioms Q23.Repair.combed_indexed_crossings_of_one_rail
