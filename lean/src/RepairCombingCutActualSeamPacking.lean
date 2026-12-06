import RepairCombingCutInducedGap
import RepairCombingCutNoosePacking
import RepairCombingCutMarkedParitySides

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph

variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}

/-- Eligible support of a genuine short Jordan seam in the full hybrid graph. -/
structure ActualShortSeam (P : PlanePolylineLabelling H) (charge : V → Bool)
    (budget : ℕ) (m o : Q23.Repair.Plane) (s : Finset V) where
  root : V
  walk : H.Walk root root
  cycle : walk.IsCycle
  support_eq : ∀ v : V, v ∈ s ↔ v ∈ walk.support
  charged : (walk.darts.countP fun d => charge d.fst) ≤ budget
  disk : JordanDisk
  boundary_eq : disk.boundary = eucl '' cover (P.walkPieces walk)
  inside : m ∈ disk.openDisk
  outside : o ∉ disk.closedDisk

/-- A finite packing in the actual drawing has genuine nested disks, and
every other eligible seam must intersect one of its full hybrid supports. -/
theorem PolylineEmbedded.exists_maximal_actual_short_seams [Finite V]
    (R : PolylineEmbedded P) (charge : V → Bool) (budget : ℕ)
    (m o : Q23.Repair.Plane) :
    ∃ Q : Finset (Finset V),
      ∃ W : (s : Q) → ActualShortSeam P charge budget m o s.val,
        ((↑Q : Set (Finset V)).Pairwise Disjoint) ∧
        Pairwise (fun i j => Disjoint (W i).disk.boundary (W j).disk.boundary) ∧
        (∀ s : Finset V, ActualShortSeam P charge budget m o s →
          ∃ t ∈ Q, ¬ Disjoint s t) := by
  classical
  let eligible (s : Finset V) := Nonempty (ActualShortSeam P charge budget m o s)
  obtain ⟨Q, hQ, dp, maximal⟩ := exists_maximal_disjoint_noose_supports eligible
  let W : (s : Q) → ActualShortSeam P charge budget m o s.val :=
    fun s => Classical.choice (hQ _ s.property)
  refine ⟨Q,W,dp,?_,?_⟩
  · intro i j ne
    have ds := dp i.property j.property (fun h => ne (Subtype.ext h))
    have dis : Disjoint {v | v ∈ (W i).walk.support} {v | v ∈ (W j).walk.support} := by
      exact Set.disjoint_left.mpr fun v a b =>
        Finset.disjoint_left.mp ds (((W i).support_eq v).2 a) (((W j).support_eq v).2 b)
    rw [(W i).boundary_eq,(W j).boundary_eq]
    exact (R.disjoint_walk_carriers (W i).walk (W j).walk dis).image
      Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
  · intro s A
    by_cases hs : s ∈ Q
    · exact ⟨s,hs,fun h => Finset.disjoint_left.mp h
        ((A.support_eq _).2 A.walk.start_mem_support)
        ((A.support_eq _).2 A.walk.start_mem_support)⟩
    · exact maximal s ⟨A⟩ hs

end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.exists_maximal_actual_short_seams

open Set Schoenflies SimpleGraph
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}

private def seamInclusion (H : SimpleGraph V) (U : Set V) : H.induce U →g H where
  toFun := Subtype.val
  map_rel' := fun h => h

private theorem seam_pieces_eq {U : Set V} {x y : U} (w : (H.induce U).Walk x y) :
    P.walkPieces (w.map (seamInclusion H U)) = (P.inducedLabel U).walkPieces w := by
  induction w with
  | nil => rfl
  | cons e w ih => simp only [Walk.map,PlanePolylineLabelling.walkPieces,ih]; rfl

/-- Actually lift the induced cycle into the full hybrid graph without
changing either its charged size or its geometric boundary. -/
theorem induced_actual_short_seam {U : Set V} {x : U} (w : (H.induce U).Walk x x)
    (hcycle : w.IsCycle) (charge : V → Bool) (budget : ℕ)
    (hb : (w.darts.countP fun d => charge d.fst.val) ≤ budget)
    (D : JordanDisk) (hD : D.boundary = eucl '' cover ((P.inducedLabel U).walkPieces w))
    (m o : Q23.Repair.Plane) (hm : m ∈ D.openDisk) (ho : o ∉ D.closedDisk) :
    ∃ s : Finset V, (↑s : Set V) ⊆ U ∧ Nonempty (ActualShortSeam P charge budget m o s) := by
  classical
  let f := seamInclusion H U
  let w' := w.map f
  refine ⟨w'.support.toFinset,?_,⟨⟨x.val,w',hcycle.map Subtype.val_injective,?_,?_,D,?_,hm,ho⟩⟩⟩
  · intro v hv
    change v ∈ w'.support.toFinset at hv
    simp only [List.mem_toFinset,w',Walk.support_map] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property
  · intro v
    exact List.mem_toFinset
  · change (List.countP (fun d => charge d.fst) ((w.map f).darts)) ≤ budget
    rw [Walk.darts_map,List.countP_map]
    exact hb
  · change D.boundary = eucl '' cover (P.walkPieces (w.map (seamInclusion H U)))
    rw [seam_pieces_eq]
    exact hD

/-- No short marked seam can be wholly contained in a set disjoint from
the full hybrid supports of the chosen packing. -/
theorem no_induced_short_seam_disjoint_packing (charge : V → Bool) (budget : ℕ)
    (m o : Q23.Repair.Plane) (Q : Finset (Finset V))
    (hit : ∀ s : Finset V, ActualShortSeam P charge budget m o s →
      ∃ t ∈ Q, ¬ Disjoint s t)
    {U : Set V} (avoid : ∀ t ∈ Q, Disjoint U (↑t : Set V))
    {x : U} (w : (H.induce U).Walk x x)
    (hcycle : w.IsCycle)
    (hb : (w.darts.countP fun d => charge d.fst.val) ≤ budget)
    (D : JordanDisk) (hD : D.boundary = eucl '' cover ((P.inducedLabel U).walkPieces w))
    (hm : m ∈ D.openDisk) (ho : o ∉ D.closedDisk) : False := by
  obtain ⟨s,sub,⟨A⟩⟩ := induced_actual_short_seam w hcycle charge budget hb D hD m o hm ho
  obtain ⟨t,ht,contra⟩ := hit s A
  exact contra (Finset.disjoint_left.mpr fun v hs hv =>
    Set.disjoint_left.mp (avoid t ht) (sub hs) hv)

end Q23.Repair
#print axioms Q23.Repair.induced_actual_short_seam
#print axioms Q23.Repair.no_induced_short_seam_disjoint_packing

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- A genuine separating seam puts its first off-boundary mark in the
interior when the second mark is known to be outside its closed disk. -/
theorem JordanDisk.inside_of_separates_from_exterior (D : JordanDisk)
    (T : Set E) (boundary : D.boundary = eucl '' T) (m o : E)
    (hm : m ∉ T) (ho : eucl o ∉ D.closedDisk)
    (sep : ∀ A : Set E, IsPreconnected A → A ⊆ Tᶜ → m ∈ A → o ∉ A) :
    eucl m ∈ D.openDisk := by
  by_contra hi
  have hm' : eucl m ∉ D.closedDisk := by
    intro hc
    have hp : eucl m ∈ D.boundary := by
      rw [D.boundary_eq_closed_sdiff_open]
      exact ⟨hc,hi⟩
    rw [boundary] at hp
    obtain ⟨x,hx,h⟩ := hp
    exact hm (Q23.External.planeHomeomorph.injective h ▸ hx)
  have conn : IsPreconnected (eucl ⁻¹' D.closedDiskᶜ) := by
    rw [← D.schoenflies_outside_eq]
    exact (Schoenflies.jordan_curve_theorem D.boundary_isJordanCurve).isConnected_outside.isPreconnected
  have clear : eucl ⁻¹' D.closedDiskᶜ ⊆ Tᶜ := by
    intro x h hx
    have hp : eucl x ∈ D.boundary := by rw [boundary]; exact ⟨x,hx,rfl⟩
    rw [D.boundary_eq_closed_sdiff_open] at hp
    exact h hp.1
  exact sep _ conn clear hm' ho

end Q23.Repair
#print axioms Q23.Repair.JordanDisk.inside_of_separates_from_exterior

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {d : LocalDrawing G} {F : Type*}
variable {a : G.Edge → ℝ → E} {z : F → E}
variable {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}
local notation "I" => nativeFaceIncidence d a z
local notation "H" => hybridRadialGraph I
local notation "HV" => ((F ⊕ G.Edge) ⊕ G.Vertex)

/-- This is the actual essential-frontier obstruction needed by the
band-radius argument: an off-hole ball missed by the maximal packing
cannot contain an odd frontier cycle of the original labelled graph. -/
theorem no_essential_frontier_in_avoiding_ball (R : ActualHybridLabels d S b)
    (hd : Graph.IsDrawing S.augmentedGraph b) (full : d.localEdges = univ)
    (left right : G.Edge → F) (root : F) (k budget : ℕ) (C : GraphCycle G)
    (reach : ∀ f, (faceContactGraph I).Reachable root f)
    (incident : ∀ e v, G.IncidentAt e v → v ∈ I (left e) ∧ v ∈ I (right e))
    (front : C.edgeSet ⊆ radialLayerFrontier left right ((faceContactGraph I).dist root) k)
    (ray o : E) (hole : HV) (hRay : Schoenflies.Plane.IsDirection ray)
    (gen : ∀ ⦃u v : HV⦄, (H).Adj u v → ∀ p ∈ R.label.pieces u v, hgt ray p.1 ≠ hgt ray p.2)
    (Q : Finset (Finset HV))
    (hit : ∀ s : Finset HV, ActualShortSeam R.label (hybridOriginalColor I) budget
       (eucl (R.label.point hole)) (eucl o) s → ∃ t ∈ Q, ¬ Disjoint s t)
    (kBudget : 2*k ≤ budget)
    (hHole : hole ∉ frontierBall H (Sum.inl (Sum.inl root)) (2*k))
    (avoid : ∀ t ∈ Q, Disjoint (frontierBall H (Sum.inl (Sum.inl root)) (2*k)) (↑t : Set HV))
    (ext : let U := frontierBall H (Sum.inl (Sum.inl root)) (2*k)
           ∀ {x : U} (w : ((H).induce U).Walk x x) (D : JordanDisk),
             D.boundary = eucl '' cover ((R.label.inducedLabel U).walkPieces w) →
             eucl o ∉ D.closedDisk) :
    (∑ e ∈ C.edgeFinset, (parity ray (R.oldPiece e) (R.label.point hole) +
      parity ray (R.oldPiece e) o)) = 0 := by
  by_contra odd
  obtain ⟨x,w,D,hc,count,hD,sep⟩ := R.exists_short_actual_jordan_seam hd full
    left right root k C reach incident front ray (R.label.point hole) o hRay gen odd
  have ho := ext w D hD
  have hm := (R.polylineEmbedded hd full).induced_walk_avoids_outside_vertex _ hHole w
  have hi := D.inside_of_separates_from_exterior _ hD _ _ hm ho sep
  exact no_induced_short_seam_disjoint_packing _ budget _ _ Q hit avoid w hc (count.trans kBudget)
    D hD hi ho

end ActualHybridLabels
end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.no_essential_frontier_in_avoiding_ball
