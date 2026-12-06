import RepairCombingCutNativeFarGapCycles

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

private theorem arc_preconnected_without_right {K : Set E} {x y : E}
    (h : IsArcBetween K x y) : IsPreconnected (K \ {y}) := by
  obtain ⟨f,hc,hi,im,_,last⟩ := h
  have eq : K \ {y} = f '' Ico (0:ℝ) 1 := by
    ext p
    constructor
    · rintro ⟨hp,hn⟩
      obtain ⟨t,ht,rfl⟩ := im.symm ▸ hp
      have tne : t ≠ 1 := by
        intro e
        exact hn (Set.mem_singleton_iff.mpr (e ▸ last))
      exact ⟨t,⟨ht.1,lt_of_le_of_ne ht.2 tne⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
      refine ⟨im ▸ ⟨t,ht',rfl⟩,?_⟩
      intro h
      exact ht.2.ne (hi ht' one_mem_I ((Set.mem_singleton_iff.mp h).trans last.symm))
  rw [eq]
  exact isPreconnected_Ico.image f (hc.mono fun _ z => ⟨z.1,z.2.le⟩)

namespace PlanePolylineLabelling
variable {V : Type*} {H : SimpleGraph V} (P : PlanePolylineLabelling H)

/-- Keep an edge only if its entire actual carrier is in the closed band.
Endpoint-only clipping does not define the band graph. -/
def closedBandGraph (B D : JordanDisk) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ eucl '' cover (P.pieces u v) ⊆ closedAnnulus B D
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm,((P.reversal _ _).cover_eq).symm ▸ h.2⟩
  loopless.irrefl := fun _ h => H.loopless.irrefl _ h.1

end PlanePolylineLabelling

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H} (R : PolylineEmbedded P)
include R

private theorem point_not_on_seam {x u : V} (w : H.Walk u u)
    (hx : x ∉ w.support) :
    P.point x ∉ cover (P.walkPieces w) := by
  intro h
  obtain ⟨i,j,adj,hi,hj,hm⟩ := PolylineEmbedded.walk_carrier_mem_support_edge w h
  exact (R.vertexOnly adj hm).elim (fun e => hx (e.symm ▸ hi)) (fun e => hx (e.symm ▸ hj))

private theorem edge_seam_inter_at_last {x y u : V} (adj : H.Adj x y) (w : H.Walk u u)
    (off : x ∉ w.support) :
    Disjoint (cover (P.pieces x y) \ {P.point y}) (cover (P.walkPieces w)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨hp,hn⟩ hw
  obtain ⟨i,j,a,hi,hj,hp'⟩ := PolylineEmbedded.walk_carrier_mem_support_edge w hw
  have ne : s(x,y) ≠ s(i,j) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact off (h.1.symm ▸ hi)
    · exact off (h.1.symm ▸ hj)
  rcases R.overlap adj a ne hp hp' with e|e
  · exact R.point_not_on_seam w off (e ▸ hw)
  · exact hn (Set.mem_singleton_iff.mpr e)

/-- An edge leaving a strict gap vertex stays in the open gap right up
to its last endpoint when that endpoint might hit either actual seam. -/
theorem edge_without_last_in_gap {x y u v : V} (adj : H.Adj x y)
    (p : H.Walk u u) (q : H.Walk v v) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q))
    (offD : x ∉ p.support) (offB : x ∉ q.support)
    (start : eucl (P.point x) ∈ openAnnulus B D) :
    eucl '' (cover (P.pieces x y) \ {P.point y}) ⊆ openAnnulus B D := by
  let T := eucl '' (cover (P.pieces x y) \ {P.point y})
  have hT : IsPreconnected T := (arc_preconnected_without_right (R.arc adj)).image _
    Q23.External.planeHomeomorph.continuous.continuousOn
  have hx : eucl (P.point x) ∈ T :=
    ⟨_,⟨(R.arc adj).left_mem,fun he =>
      H.loopless.irrefl x (R.inj (Set.mem_singleton_iff.mp he) ▸ adj)⟩,rfl⟩
  have dD : Disjoint T D.boundary := by
    rw [hD]
    exact (R.edge_seam_inter_at_last adj p offD).image
      Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
  have dB : Disjoint T B.boundary := by
    rw [hB]
    exact (R.edge_seam_inter_at_last adj q offB).image
      Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
  have out := D.connected_avoids_boundary_outside T hT dD ⟨_,hx,start.2⟩
  have inn : T ⊆ B.openDisk := by
    rw [← B.connectedComponentIn_boundary_compl_of_openDisk start.1]
    exact hT.subset_connectedComponentIn hx (Set.disjoint_left.mp dB)
  exact fun z hz => ⟨inn hz,out hz⟩

private theorem edge_to_off_seam_in_gap {x y u v : V} (adj : H.Adj x y)
    (p : H.Walk u u) (q : H.Walk v v) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q))
    (xD : x ∉ p.support) (xB : x ∉ q.support) (yD : y ∉ p.support) (yB : y ∉ q.support)
    (start : eucl (P.point x) ∈ openAnnulus B D) :
    eucl '' cover (P.pieces x y) ⊆ openAnnulus B D := by
  have dis (w : H.Walk u u) (a : x ∉ w.support) (b : y ∉ w.support) :
      Disjoint {t | t ∈ adj.toWalk.support} {t | t ∈ w.support} := by
    apply Set.disjoint_left.mpr
    intro z hz h
    have eq : z = x ∨ z = y := by simpa [Walk.support,Adj.toWalk] using hz
    rcases eq with rfl|rfl
    · exact a h
    · exact b h
  have disQ : Disjoint {t | t ∈ adj.toWalk.support} {t | t ∈ q.support} := by
    apply Set.disjoint_left.mpr
    intro z hz h
    have eq : z = x ∨ z = y := by simpa [Walk.support,Adj.toWalk] using hz
    rcases eq with rfl|rfl
    · exact xB h
    · exact yB h
  have h := R.walk_stays_in_gap adj.toWalk p q (by simp [Adj.toWalk])
    D B hD hB (dis p xD yD) disQ start
  simpa [PlanePolylineLabelling.walkPieces,Adj.toWalk] using h

omit R in
private theorem closedBoundary_mem_closedGap {D B : JordanDisk} (ne : D.closedDisk ⊆ B.openDisk) :
    D.boundary ∪ B.boundary ⊆ closedAnnulus B D := by
  intro z h
  have oo : B.openDisk ⊆ B.closedDisk := by rw [← B.closure_openDisk]; exact subset_closure
  rcases h with hD|hB
  · rw [D.boundary_eq_closed_sdiff_open] at hD
    exact ⟨oo (ne hD.1),hD.2⟩
  · rw [B.boundary_eq_closed_sdiff_open] at hB
    exact ⟨hB.1,fun h => hB.2 (ne (by rw [← D.closure_openDisk]; exact subset_closure h))⟩

/-- A short route in the full hybrid graph to either bounding seam can
be clipped at its very first seam hit while staying in the true closed
band. This is the radius of the pre-cap graph, not merely ambient graph
distance with a possible excursion outside the band. -/
theorem exists_short_first_hit_walk_in_closedBand
    {x y u v : V} (w : H.Walk x y) (p : H.Walk u u) (q : H.Walk v v)
    (pc : p.IsCycle) (qc : q.IsCycle) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q))
    (nest : D.closedDisk ⊆ B.openDisk)
    (start : eucl (P.point x) ∈ openAnnulus B D)
    (finish : y ∈ p.support ∨ y ∈ q.support) :
    ∃ z, (z ∈ p.support ∨ z ∈ q.support) ∧
      ∃ w' : (P.closedBandGraph B D).Walk x z, w'.length ≤ w.length := by
  classical
  have bound {z : V} (h : z ∈ p.support ∨ z ∈ q.support) :
      eucl (P.point z) ∈ D.boundary ∪ B.boundary := by
    rcases h with h|h
    · left
      rw [hD]
      exact ⟨_,R.point_in_walk_carrier_of_support p (Walk.not_nil_iff_lt_length.mp pc.not_nil) h,rfl⟩
    · right
      rw [hB]
      exact ⟨_,R.point_in_walk_carrier_of_support q (Walk.not_nil_iff_lt_length.mp qc.not_nil) h,rfl⟩
  have off {z : V} (h : eucl (P.point z) ∈ openAnnulus B D) :
      z ∉ p.support ∧ z ∉ q.support := by
    constructor
    · intro hz
      have hh : eucl (P.point z) ∈ D.boundary := by
        rw [hD]
        exact ⟨_,R.point_in_walk_carrier_of_support p (Walk.not_nil_iff_lt_length.mp pc.not_nil) hz,rfl⟩
      rw [D.boundary_eq_closed_sdiff_open] at hh
      exact h.2 hh.1
    · intro hz
      have hh : eucl (P.point z) ∈ B.boundary := by
        rw [hB]
        exact ⟨_,R.point_in_walk_carrier_of_support q (Walk.not_nil_iff_lt_length.mp qc.not_nil) hz,rfl⟩
      rw [B.boundary_eq_closed_sdiff_open] at hh
      exact hh.2 h.1
  have oSub : openAnnulus B D ⊆ closedAnnulus B D := by
    intro z hz
    change z ∈ B.closedDisk ∧ z ∉ D.openDisk
    rw [← B.closure_openDisk]
    exact ⟨subset_closure hz.1,fun h => hz.2 (D.closure_openDisk ▸ subset_closure h)⟩
  induction w with
  | nil => exact ⟨_,finish,Walk.nil,by simp⟩
  | @cons a b c edge w ih =>
    obtain ⟨aLo,aHi⟩ := off start
    by_cases hit : b ∈ p.support ∨ b ∈ q.support
    · have only := R.edge_without_last_in_gap edge p q D B hD hB aLo aHi start
      have step : (P.closedBandGraph B D).Adj a b := by
        refine ⟨edge,?_⟩
        rintro z ⟨t,ht,rfl⟩
        by_cases e : t = P.point b
        · exact e.symm ▸ closedBoundary_mem_closedGap nest (bound hit)
        · exact oSub (only ⟨t,⟨ht,fun hn => e (Set.mem_singleton_iff.mp hn)⟩,rfl⟩)
      exact ⟨b,hit,step.toWalk,by simp⟩
    · have hEdge := R.edge_to_off_seam_in_gap edge p q D B hD hB aLo aHi
        (fun h => hit (Or.inl h)) (fun h => hit (Or.inr h)) start
      have bIn := hEdge ⟨_,(R.arc edge).right_mem,rfl⟩
      obtain ⟨z,hz,tail,hTail⟩ := ih bIn finish
      let step : (P.closedBandGraph B D).Adj a b := ⟨edge,hEdge.trans oSub⟩
      exact ⟨z,hz,Walk.cons step tail,by simpa using hTail⟩

end PolylineEmbedded
end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.exists_short_first_hit_walk_in_closedBand

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph
namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H} (R : PolylineEmbedded P)
include R

/-- Move a radius bound one genuine edge farther toward the original
vertices. If the neighbor already lies on a seam, the single edge is
clipped there; otherwise the whole edge and its endpoint remain in the
band. -/
theorem closedBand_radius_extend_one
    {x y u v : V} (adj : H.Adj x y) (p : H.Walk u u) (q : H.Walk v v)
    (pc : p.IsCycle) (qc : q.IsCycle) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (P.walkPieces p))
    (hB : B.boundary = eucl '' cover (P.walkPieces q))
    (nest : D.closedDisk ⊆ B.openDisk)
    (start : eucl (P.point x) ∈ openAnnulus B D) (n : ℕ)
    (bound : eucl (P.point y) ∈ openAnnulus B D →
      ∃ z, (z ∈ p.support ∨ z ∈ q.support) ∧
        ∃ w : (P.closedBandGraph B D).Walk y z, w.length ≤ n) :
    ∃ z, (z ∈ p.support ∨ z ∈ q.support) ∧
      ∃ w : (P.closedBandGraph B D).Walk x z, w.length ≤ n+1 := by
  classical
  by_cases hit : y ∈ p.support ∨ y ∈ q.support
  · obtain ⟨z,hz,w,hw⟩ := R.exists_short_first_hit_walk_in_closedBand adj.toWalk p q pc qc
      D B hD hB nest start hit
    exact ⟨z,hz,w,hw.trans (by simp)⟩
  have off {z : V} {a : V} (w : H.Walk a a) (hw : w.IsCycle) (T : JordanDisk)
      (hT : T.boundary = eucl '' cover (P.walkPieces w)) (hn : eucl (P.point z) ∉ T.boundary) :
      z ∉ w.support := by
    intro h
    apply hn
    rw [hT]
    exact ⟨_,R.point_in_walk_carrier_of_support w (Walk.not_nil_iff_lt_length.mp hw.not_nil) h,rfl⟩
  have xD : x ∉ p.support := off p pc D hD (by
    intro h
    rw [D.boundary_eq_closed_sdiff_open] at h
    exact start.2 h.1)
  have xB : x ∉ q.support := off q qc B hB (by
    intro h
    rw [B.boundary_eq_closed_sdiff_open] at h
    exact h.2 start.1)
  have edge := R.edge_to_off_seam_in_gap adj p q D B hD hB xD xB
    (fun h => hit (Or.inl h)) (fun h => hit (Or.inr h)) start
  have yIn := edge ⟨_,(R.arc adj).right_mem,rfl⟩
  obtain ⟨z,hz,w,hw⟩ := bound yIn
  have close : openAnnulus B D ⊆ closedAnnulus B D := by
    intro q h
    change q ∈ B.closedDisk ∧ q ∉ D.openDisk
    rw [← B.closure_openDisk]
    exact ⟨subset_closure h.1,fun hj => h.2 (D.closure_openDisk ▸ subset_closure hj)⟩
  let clipped : (P.closedBandGraph B D).Adj x y := ⟨adj,edge.trans close⟩
  exact ⟨z,hz,w.cons clipped,by simpa using hw⟩

end PolylineEmbedded
end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.closedBand_radius_extend_one
