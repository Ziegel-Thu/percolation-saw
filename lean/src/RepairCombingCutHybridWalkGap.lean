import RepairCombingCutActualShortHybridSeam
import RepairCombingCutNestedSeamOrder

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable (R : PolylineEmbedded P)
include R

theorem start_mem_nonempty_carrier {x y : V} (w : H.Walk x y) (hn : 0 < w.length) :
    P.point x ∈ cover (P.walkPieces w) := by
  cases w with
  | nil => simp at hn
  | cons e t =>
    rw [PlanePolylineLabelling.walkPieces,cover_append]
    exact Or.inl (R.arc e).left_mem

theorem isPreconnected_walk_carrier {x y : V} (w : H.Walk x y) :
    IsPreconnected (cover (P.walkPieces w)) := by
  induction w with
  | nil => simpa [PlanePolylineLabelling.walkPieces] using (isPreconnected_empty : IsPreconnected (∅ : Set E))
  | @cons u v z e W ih =>
    rw [PlanePolylineLabelling.walkPieces,cover_append]
    have he := (R.arc e).isArc.isConnected.isPreconnected
    cases W with
    | nil => simpa [PlanePolylineLabelling.walkPieces] using he
    | cons f W =>
      exact he.union (P.point v) (R.arc e).right_mem
        (R.start_mem_nonempty_carrier (.cons f W) (by simp [Walk.length_cons])) ih

omit R in
theorem walk_carrier_mem_support_edge {x y : V} (w : H.Walk x y) {p : E}
    (hp : p ∈ cover (P.walkPieces w)) :
    ∃ u v, H.Adj u v ∧ u ∈ w.support ∧ v ∈ w.support ∧ p ∈ cover (P.pieces u v) := by
  induction w with
  | nil => simp [PlanePolylineLabelling.walkPieces] at hp
  | @cons u v z e W ih =>
    rw [PlanePolylineLabelling.walkPieces,cover_append] at hp
    rcases hp with hp|hp
    · exact ⟨u,v,e,List.mem_cons_self,List.mem_cons_of_mem _ W.start_mem_support,hp⟩
    · obtain ⟨i,j,a,hi,hj,hm⟩ := ih hp
      exact ⟨i,j,a,List.mem_cons_of_mem _ hi,List.mem_cons_of_mem _ hj,hm⟩

/-- Disjoint actual vertex supports of walks in the hybrid graph imply
disjoint complete geometric curves, including at every bend. -/
theorem disjoint_walk_carriers {u v x y : V} (w : H.Walk u v) (q : H.Walk x y)
    (hv : Disjoint {v | v ∈ w.support} {v | v ∈ q.support}) :
    Disjoint (cover (P.walkPieces w)) (cover (P.walkPieces q)) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,b,e,ha,hb,he⟩ := walk_carrier_mem_support_edge w hp
  obtain ⟨c,d,f,hc,hd,hf⟩ := walk_carrier_mem_support_edge q hq
  have dis {x : V} (hx : x ∈ w.support) (hy : x ∈ q.support) : False :=
    disjoint_left.mp hv hx hy
  have ne : s(a,b) ≠ s(c,d) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact dis ha hc
    · exact dis ha hd
  rcases R.overlap e f ne he hf with eq|eq
  · rcases R.vertexOnly f (eq ▸ hf) with rfl|rfl
    · exact dis ha hc
    · exact dis ha hd
  · rcases R.vertexOnly f (eq ▸ hf) with rfl|rfl
    · exact dis hb hc
    · exact dis hb hd

/-- A nonempty walk starting in the gap and avoiding the vertex supports
of the two bounding actual seams stays inside the entire open annulus.
Thus a whole induced ball avoiding both cut supports does not leak out
of its band through piece interiors. -/
theorem walk_stays_in_gap {x y e f : V}
    (w : H.Walk x y) (p : H.Walk e e) (q : H.Walk f f) (hn : 0 < w.length)
    (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q))
    (lo : Disjoint {v | v ∈ w.support} {v | v ∈ p.support})
    (hi : Disjoint {v | v ∈ w.support} {v | v ∈ q.support})
    (start : eucl (P.point x) ∈ openAnnulus B D) :
    eucl '' cover (P.walkPieces w) ⊆ openAnnulus B D := by
  let T := eucl '' cover (P.walkPieces w)
  have hT : IsPreconnected T := (R.isPreconnected_walk_carrier w).image _
    Q23.External.planeHomeomorph.continuous.continuousOn
  have hit : eucl (P.point x) ∈ T := ⟨_,R.start_mem_nonempty_carrier w hn,rfl⟩
  have dLo : Disjoint T D.boundary := by
    rw [hD]
    exact (R.disjoint_walk_carriers w p lo).image Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
  have dHi : Disjoint T B.boundary := by
    rw [hB]
    exact (R.disjoint_walk_carriers w q hi).image Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
  have ext : T ⊆ D.closedDiskᶜ := D.connected_avoids_boundary_outside T hT dLo
    ⟨_,hit,start.2⟩
  have int : T ⊆ B.openDisk := by
    rw [← B.connectedComponentIn_boundary_compl_of_openDisk start.1]
    exact hT.subset_connectedComponentIn hit (Set.disjoint_left.mp dHi)
  exact fun x hx => ⟨int hx,ext hx⟩

end PolylineEmbedded
end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.walk_stays_in_gap
