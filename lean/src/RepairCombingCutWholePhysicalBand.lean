import RepairCombingCutPhysicalBandMinor
import RepairCombingCutHybridMidpointSaturation

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

theorem JordanDisk.boundary_mem_closedAnnulus {B D : JordanDisk}
    (nest : D.closedDisk ⊆ B.openDisk) :
    D.boundary ∪ B.boundary ⊆ closedAnnulus B D := by
  intro z h
  have hc : B.openDisk ⊆ B.closedDisk := by rw [← B.closure_openDisk]; exact subset_closure
  rcases h with h|h
  · rw [D.boundary_eq_closed_sdiff_open] at h
    exact ⟨hc (nest h.1),h.2⟩
  · rw [B.boundary_eq_closed_sdiff_open] at h
    exact ⟨h.1,fun hp => h.2 (nest (D.closure_openDisk ▸ subset_closure hp))⟩

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable (R : PolylineEmbedded P) {x y s t : V}
variable (p : H.Walk s s) (q : H.Walk t t)
variable (pc : p.IsCycle) (qc : q.IsCycle) {D B : JordanDisk}
variable (hD : D.boundary = eucl '' cover (P.walkPieces p))
variable (hB : B.boundary = eucl '' cover (P.walkPieces q))
variable (nest : D.closedDisk ⊆ B.openDisk)
include R pc qc hD hB nest

theorem closedBand_edge_of_strict_origin (adj : H.Adj x y)
    (start : eucl (P.point x) ∈ openAnnulus B D) :
    (P.closedBandGraph B D).Adj x y := by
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
  have offD : x ∉ p.support := by
    intro hx
    have hh : eucl (P.point x) ∈ D.boundary := by
      rw [hD]
      exact ⟨_,R.point_in_walk_carrier_of_support p (Walk.not_nil_iff_lt_length.mp pc.not_nil) hx,rfl⟩
    rw [D.boundary_eq_closed_sdiff_open] at hh
    exact start.2 hh.1
  have offB : x ∉ q.support := by
    intro hx
    have hh : eucl (P.point x) ∈ B.boundary := by
      rw [hB]
      exact ⟨_,R.point_in_walk_carrier_of_support q (Walk.not_nil_iff_lt_length.mp qc.not_nil) hx,rfl⟩
    rw [B.boundary_eq_closed_sdiff_open] at hh
    exact hh.2 start.1
  have oSub : openAnnulus B D ⊆ closedAnnulus B D := by
    intro z hz
    exact ⟨B.closure_openDisk ▸ subset_closure hz.1,
      fun h => hz.2 (D.closure_openDisk ▸ subset_closure h)⟩
  by_cases hit : y ∈ p.support ∨ y ∈ q.support
  · have only := R.edge_without_last_in_gap adj p q D B hD hB offD offB start
    refine ⟨adj,?_⟩
    rintro z ⟨v,hv,rfl⟩
    by_cases e : v = P.point y
    · exact e.symm ▸ JordanDisk.boundary_mem_closedAnnulus nest (bound hit)
    · exact oSub (only ⟨v,⟨hv,fun hn => e (Set.mem_singleton_iff.mp hn)⟩,rfl⟩)
  · have dis {u : V} (w : H.Walk u u) (a : x ∉ w.support) (b : y ∉ w.support) :
        Disjoint {t | t ∈ adj.toWalk.support} {t | t ∈ w.support} := by
      apply Set.disjoint_left.mpr
      intro z hz h
      have eq : z = x ∨ z = y := by simpa [Walk.support,Adj.toWalk] using hz
      rcases eq with rfl|rfl
      · exact a h
      · exact b h
    have hh := R.walk_stays_in_gap adj.toWalk p q (by simp [Adj.toWalk])
      D B hD hB (dis p offD (fun h => hit (Or.inl h))) (dis q offB (fun h => hit (Or.inr h))) start
    exact ⟨adj,(by simpa [PlanePolylineLabelling.walkPieces,Adj.toWalk] using hh.trans oSub)⟩

end PolylineEmbedded

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {F : Type*} {d : LocalDrawing G}
variable {a : G.Edge → ℝ → E} {z : F → E} {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
variable (R : ActualHybridLabels d S b) (emb : PolylineEmbedded R.label)

theorem physical_edge_iff_whole_carrier {B D : JordanDisk} (e : G.Edge) :
    e ∈ R.label.physicalBandEdges B D ↔
      eucl '' Graph.edgeArc b (.inl e) ⊆ closedAnnulus B D := by
  rw [← R.oldCarrier,← R.oldHalves,cover_append,Set.image_union,Set.union_subset_iff]
  exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h => ⟨⟨Or.inl rfl,h.1⟩,⟨Or.inr rfl,h.2⟩⟩⟩

theorem whole_old_arc_of_midpoint_on_cycle
    {x : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (w : (hybridRadialGraph (nativeFaceIncidence d a z)).Walk x x) (hw : w.IsCycle)
    (e : G.Edge) (on : Sum.inl (.inr e) ∈ w.support) :
    Graph.edgeArc b (.inl e) ⊆ cover (R.label.walkPieces w) := by
  classical
  let v : ((F ⊕ G.Edge) ⊕ G.Vertex) := Sum.inl (.inr e)
  let c := w.rotate v on
  have hc : c.IsCycle := hw.rotate on
  have he : s(v,c.snd) ∈ w.edges :=
    ((w.rotate_edges v on).perm.mem_iff).mp (c.mk_start_snd_mem_edges hc.not_nil)
  have h := c.adj_snd hc.not_nil
  have link : w.toSubgraph.Adj v c.snd :=
    (SimpleGraph.Subgraph.mem_edgeSet).mp (w.mem_edges_toSubgraph.mpr he)
  apply R.whole_old_arc_of_used_half w hw e
  generalize hEq : c.snd = k at h link
  rcases k with (f|j)|u
  · exact h.elim
  · exact h.elim
  · change G.IncidentAt e u at h
    rcases h with eq|eq
    · exact Or.inl (eq ▸ link)
    · exact Or.inr (eq ▸ link)

include emb in
theorem whole_edge_of_midpoint_in_closed_band
    {s t : ((F ⊕ G.Edge) ⊕ G.Vertex)}
    (p : (hybridRadialGraph (nativeFaceIncidence d a z)).Walk s s)
    (q : (hybridRadialGraph (nativeFaceIncidence d a z)).Walk t t)
    (pc : p.IsCycle) (qc : q.IsCycle) (D B : JordanDisk)
    (hD : D.boundary = eucl '' cover (R.label.walkPieces p))
    (hB : B.boundary = eucl '' cover (R.label.walkPieces q))
    (nest : D.closedDisk ⊆ B.openDisk) (e : G.Edge)
    (inBand : eucl (R.label.point (.inl (.inr e))) ∈ closedAnnulus B D) :
    e ∈ R.label.physicalBandEdges B D := by
  by_cases hi : eucl (R.label.point (.inl (.inr e))) ∈ openAnnulus B D
  · refine ⟨?_,?_⟩
    · apply SimpleGraph.Adj.symm
      exact emb.closedBand_edge_of_strict_origin p q pc qc hD hB nest (Or.inl rfl) hi
    · exact emb.closedBand_edge_of_strict_origin p q pc qc hD hB nest (Or.inr rfl) hi
  · rcases emb.on_bounding_support_of_closed_not_open p q B D hD hB inBand hi with h|h
    · apply (R.physical_edge_iff_whole_carrier e).mpr
      exact (Set.image_mono (R.whole_old_arc_of_midpoint_on_cycle p pc e h)).trans
        (hD ▸ subset_union_left.trans (JordanDisk.boundary_mem_closedAnnulus nest))
    · apply (R.physical_edge_iff_whole_carrier e).mpr
      exact (Set.image_mono (R.whole_old_arc_of_midpoint_on_cycle q qc e h)).trans
        (hB ▸ subset_union_right.trans (JordanDisk.boundary_mem_closedAnnulus nest))

end ActualHybridLabels
end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.whole_edge_of_midpoint_in_closed_band
