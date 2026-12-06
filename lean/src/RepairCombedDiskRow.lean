import RepairCombedDiskSpec
import RepairUniformSupplyExactCircle
import RepairEndpointOO

open Set
noncomputable section
namespace Q23.Repair

theorem PhysicalBand.edge_injective {a q : ℕ} (B : PhysicalBand a q) :
    Function.Injective B.edge := by
  intro e f h
  by_contra hne
  have hseg : B.annulus.drawing.edgeImage e = B.annulus.drawing.edgeImage f := by
    have hh := congrArg Subtype.val h
    change s(B.vertex (B.graph.src e), B.vertex (B.graph.dst e)) =
      s(B.vertex (B.graph.src f), B.vertex (B.graph.dst f)) at hh
    rw [B.edgeImage_eq,B.edgeImage_eq]
    rcases Sym2.eq_iff.mp hh with ⟨hc,hd⟩|⟨hc,hd⟩ <;> simp [hc,hd,segment_symm]
  let d := B.annulus.drawing
  have he : e ∈ d.localEdges := by change e ∈ B.annulus.drawing.localEdges; rw [B.all_edges_drawn]; trivial
  let t : UnitInterval := ⟨1/2, by norm_num⟩
  have ht₀ : t ≠ intervalZero := by
    intro h'; have hh := congrArg Subtype.val h'; norm_num [t, intervalZero] at hh
  have ht₁ : t ≠ intervalOne := by
    intro h'; have hh := congrArg Subtype.val h'; norm_num [t, intervalOne] at hh
  have hp : d.edgeArc e he t ∈ d.edgeImage e := mem_iUnion.mpr ⟨he,t,rfl⟩
  have hp' : d.edgeArc e he t ∈ d.edgeImage f := hseg ▸ hp
  obtain ⟨hf,u,hu⟩ := mem_iUnion.mp hp'
  rcases (d.arcs_intersect_at_ends e f he hf hne t u hu.symm).1 with h₀|h₁
  · exact ht₀ h₀
  · exact ht₁ h₁

def PhysicalBand.asLatticeGraph {a q : ℕ} (B : PhysicalBand a q) :
    UniformSupplyLatticeGraph where
  graph := B.graph
  vertex := B.vertex
  vertex_injective := B.vertex_injective
  adjacent := B.adjacent
  edge_injective := B.edge_injective

def PhysicalBand.endpointCircle {a q : ℕ} (B : PhysicalBand a q) (i : Fin a) :
    EndpointLatticeCircle where
  disk := (B.railData.circle i).disk
  length := (B.railData.circle i).cycle.length
  length_ge_four := B.asLatticeGraph.cycle_length_ge_four (B.railData.circle i).cycle
  vertex := B.vertex ∘ (B.railData.circle i).cycle.vertex
  vertex_injective := B.vertex_injective.comp (B.railData.circle i).cycle.vertex_injective
  adjacent := B.asLatticeGraph.cycle_adjacent (B.railData.circle i).cycle
  trace_eq_boundary := by
    let C := B.railData.circle i
    change _ = C.disk.boundary
    rw [← C.image_eq_boundary]
    ext p
    constructor
    · rintro ⟨j,hj⟩
      apply Or.inr
      refine mem_iUnion₂.mpr ⟨C.cycle.edge j,⟨j,rfl⟩,?_⟩
      rw [B.edgeImage_eq]
      rcases C.cycle.incidence j with ⟨hs,ht⟩|⟨hs,ht⟩
      · rwa [hs,ht]
      · rwa [hs,ht,segment_symm]
    · intro hp
      change p ∈ B.annulus.drawing.vertexPoint '' C.cycle.vertexSet ∪
        ⋃ e ∈ C.cycle.edgeSet, B.annulus.drawing.edgeImage e at hp
      rcases hp with ⟨_,⟨j,rfl⟩,rfl⟩ | hp
      · refine ⟨j,?_⟩
        rw [B.vertexPoint_eq]
        exact left_mem_segment _ _ _
      · obtain ⟨e,⟨j,rfl⟩,hj⟩ := mem_iUnion₂.mp hp
        rw [B.edgeImage_eq] at hj
        refine ⟨j,?_⟩
        rcases C.cycle.incidence j with ⟨hs,ht⟩|⟨hs,ht⟩
        · rwa [hs,ht] at hj
        · rwa [hs,ht,segment_symm] at hj

theorem PhysicalBand.endpointCircle_open {a q : ℕ} (B : PhysicalBand a q) (i : Fin a)
    {ω : Environment} (h : B.isOpen ω) : (B.endpointCircle i).isOpen ω := by
  intro j
  let C := (B.railData.circle i).cycle
  have he : B.edge (C.edge j) = edgeOfAdjacent
      ((B.endpointCircle i).vertex j)
      ((B.endpointCircle i).vertex (cycleNext C.length (by have := C.length_ge_two; omega) j))
      ((B.endpointCircle i).adjacent j) := by
    apply Subtype.ext
    change s(B.vertex (B.graph.src (C.edge j)), B.vertex (B.graph.dst (C.edge j))) =
      s(B.vertex (C.vertex j), B.vertex (C.vertex (cycleNext C.length (by have := C.length_ge_two; omega) j)))
    rcases C.incidence j with ⟨hs,ht⟩|⟨hs,ht⟩
    · rw [hs,ht]
    · rw [hs,ht,Sym2.eq_swap]
  exact Eq.trans (congrArg ω he.symm) (h (C.edge j))

end Q23.Repair

#print axioms Q23.Repair.PhysicalBand.endpointCircle_open

namespace Q23.Repair

private theorem boundary_subset_closed_row (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
  rintro z ⟨u, _hu, rfl⟩
  exact ⟨u, rfl⟩

private theorem boundary_disjoint_open_row (D : JordanDisk) :
    Disjoint D.boundary D.openDisk := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have h : v = u := D.injective hvu
  subst v
  change u.val.1 ^ 2 + u.val.2 ^ 2 = 1 at hu
  change u.val.1 ^ 2 + u.val.2 ^ 2 < 1 at hv
  linarith

theorem PhysicalBand.row_boundary_in_trim {a q : ℕ} (B : PhysicalBand a q)
    (b : ℕ) (hfit : 2 * b + 2 ≤ a) (i : Fin a) (hi₁ : b < i.val)
    (hi₂ : i.val < a - 1 - b) :
    (B.endpointCircle i).disk.boundary ⊆ B.railData.toWeakRailedAnnulus.trimOpen b hfit := by
  let R := B.railData.toWeakRailedAnnulus
  intro p hp
  change p ∈ (R.circle i).disk.boundary at hp
  refine ⟨?_,?_⟩
  · exact R.nested (R.trimOuterIndex b hfit) i hi₁ (boundary_subset_closed_row _ hp)
  · intro hi
    exact Set.disjoint_left.mp (boundary_disjoint_open_row _) hp
      (R.nested i (R.trimInnerIndex b hfit) hi₂ hi)

/-- All central-row obligations except the ordered crossing transfer, with
the actual same row, graph cycle, and points (not an existential proxy). -/
theorem combed_row_geometry {ω : Environment} {A : ℝ} {n : ℕ}
    {v : Vertex} {P : RepairWalk v} {e : Edge}
    (C : CombedBandChoice ω A n v P e) (Q : RepairWalk v)
    (hf : Q.2.vertices (Fin.last Q.1) = P.2.vertices (Fin.last P.1))
    (b : ℕ) (hfit : 2 * b + 2 ≤ bandCircleCount n)
    (i : Fin (bandCircleCount n)) (hi₁ : b < i.val)
    (hi₂ : i.val < bandCircleCount n - 1 - b) :
    let D := C.B.endpointCircle i
    D.isOpen ω ∧
    endpointVertexPoint (Q.2.vertices 0) ∉ D.disk.boundary ∧
    endpointVertexPoint (Q.2.vertices (Fin.last Q.1)) ∉ D.disk.boundary ∧
    D.disk.closedDisk ⊆ geometricBox (endpointVertexPoint (edgeAnchor e)) (repairRadius A n : ℝ) ∧
    endpointEdgeTrace e ⊆ D.disk.closedDisk ∧
    D.disk.boundary ⊆ C.B.railData.toWeakRailedAnnulus.trimOpen b hfit := by
  let B := C.B
  let R := B.railData.toWeakRailedAnnulus
  let a := bandCircleCount n
  have ha : 2 ≤ a := R.circles_at_least_two
  let inner : Fin a := ⟨a-1,by omega⟩
  let outer : Fin a := ⟨0,by omega⟩
  have hi0 : outer.val < i.val := by change 0 < i.val; omega
  have hil : i.val < inner.val := by change i.val < a-1; change i.val < a-1-b at hi₂; omega
  have ho : (R.circle outer).disk.closedDisk = B.annulus.outer.closedDisk := R.outer_boundary outer rfl
  have hi : (R.circle inner).disk.closedDisk = B.annulus.inner.closedDisk :=
    R.inner_boundary inner (by change a-1+1 = a; omega)
  have hb : (B.endpointCircle i).disk.boundary ⊆ B.annulus.closedRegion := by
    change (R.circle i).disk.boundary ⊆ _
    rw [← (R.circle i).image_eq_boundary]
    exact R.circles_in_annulus i
  refine ⟨B.endpointCircle_open i C.openBand,?_,?_,?_,?_,B.row_boundary_in_trim b hfit i hi₁ hi₂⟩
  · intro hp
    apply C.startOutside
    have hstart : P.2.vertices 0 = Q.2.vertices 0 := P.2.start.trans Q.2.start.symm
    simp only [hstart]
    exact hb hp
  · intro hp
    apply C.finishOutside
    rw [← hf]
    exact hb hp
  · intro p hp
    have hc : p ∈ (R.circle outer).disk.closedDisk :=
      combing_openDisk_subset_closedDisk _ (R.nested outer i hi0 hp)
    obtain ⟨h₁,h₂⟩ := C.outerBox (ho ▸ hc)
    exact ⟨le_trans h₁ (by linarith), le_trans h₂ (by linarith)⟩
  · intro p hp
    have hh := combing_openDisk_subset_closedDisk _ (C.targetInside hp)
    exact combing_openDisk_subset_closedDisk _ (R.nested i inner hil (hi.symm ▸ hh))

end Q23.Repair

#print axioms Q23.Repair.combed_row_geometry

namespace Q23.Repair

/-- In a wholly interior physical row the complete contact set, including
any positive-length overlap, is exactly the union of the selected rails'
connected row contacts. This does not assert that finite connected
contacts have already been transferred to the true-crossing predicate. -/
theorem combed_row_exact_contacts {ω : Environment} {A : ℝ} {n : ℕ}
    {v : Vertex} {P : RepairWalk v} {e : Edge}
    (C : CombedBandChoice ω A n v P e) (Q : RepairWalk v)
    (b : ℕ) (hfit : 2 * b + 2 ≤ bandCircleCount n)
    (i : Fin (bandCircleCount n)) (hi₁ : b < i.val)
    (hi₂ : i.val < bandCircleCount n - 1 - b)
    (S : Finset (Fin (bandRailCount n)))
    (htrace : endpointWalkTrace Q.2 ∩ C.B.railData.toWeakRailedAnnulus.trimOpen b hfit =
      (⋃ j ∈ S, C.B.annulus.drawing.pathImage (C.B.railData.rail j)) ∩
        C.B.railData.toWeakRailedAnnulus.trimOpen b hfit) :
    let D := C.B.endpointCircle i
    let L := fun j => D.disk.boundary ∩ C.B.annulus.drawing.pathImage (C.B.railData.rail j)
    D.disk.boundary ∩ endpointWalkTrace Q.2 = (⋃ j ∈ S, L j) ∧
    ∀ j : Fin (bandRailCount n), IsConnected (L j) := by
  let B := C.B
  let R := B.railData.toWeakRailedAnnulus
  let D := B.endpointCircle i
  let L := fun j => D.disk.boundary ∩ B.annulus.drawing.pathImage (R.rail j)
  have hb := B.row_boundary_in_trim b hfit i hi₁ hi₂
  have ht := fun {p : Plane} (hp : p ∈ D.disk.boundary) => hb hp
  change _ = (⋃ j ∈ S, L j) ∧ ∀ j, IsConnected (L j)
  constructor
  · ext p
    constructor
    · rintro ⟨hp,hq⟩
      have hh := (Set.ext_iff.mp htrace p).mp ⟨hq,ht hp⟩
      obtain ⟨j,hj,hp'⟩ := mem_iUnion₂.mp hh.1
      exact mem_iUnion₂.mpr ⟨j,hj,hp,hp'⟩
    · intro hp
      obtain ⟨j,hj,hp,hp'⟩ := mem_iUnion₂.mp hp
      have hh := (Set.ext_iff.mp htrace p).mpr ⟨mem_iUnion₂.mpr ⟨j,hj,hp'⟩,ht hp⟩
      exact ⟨hp,hh.1⟩
  · intro j
    change IsConnected ((R.circle i).disk.boundary ∩ B.annulus.drawing.pathImage (R.rail j))
    rw [← (R.circle i).image_eq_boundary]
    exact R.circle_rail_connected i j

end Q23.Repair
#print axioms Q23.Repair.combed_row_exact_contacts

namespace Q23.Repair

/-- Remaining row obligation: at the fixed strict middle row, transfer
the whole selected-rail contact sections to the actual walk's index order.
In particular one must prove opposite sides of the two adjacent vertices,
not just count connected components. -/
def CombedIndexedRowCrossings : Prop :=
  ∀ {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
    {P : RepairWalk v} {e : Edge} (C : CombedBandChoice ω A n v P e) (Q : RepairWalk v)
    (S : Finset (Fin (bandRailCount n))) (b : ℕ) (hfit : 2*b+2 ≤ bandCircleCount n)
    (i : Fin (bandCircleCount n)),
    i.val = b + 2 → i.val + 2 < bandCircleCount n - 1 - b →
    S.card ≤ 2 →
    endpointVertexPoint (Q.2.vertices 0) ∉ (C.B.endpointCircle i).disk.boundary →
    endpointVertexPoint (Q.2.vertices (Fin.last Q.1)) ∉ (C.B.endpointCircle i).disk.boundary →
    endpointWalkTrace Q.2 ∩ C.B.railData.toWeakRailedAnnulus.trimOpen b hfit =
      (⋃ j ∈ S, C.B.annulus.drawing.pathImage (C.B.railData.rail j)) ∩
        C.B.railData.toWeakRailedAnnulus.trimOpen b hfit →
    endpointAtMostTwoCrossings (C.B.endpointCircle i).disk Q.2

theorem combed_central_circle_of_indexed_crossings
    (hcrossings : CombedIndexedRowCrossings) : CombedCentralCircle := by
  intro ω A n v P e C Q hfinish S hfit hcard hroom htrace
  let b := trimDepth (n^3)
  let a := bandCircleCount n
  change 10 ≤ a - 2*b at hroom
  let i : Fin a := ⟨b+2, by omega⟩
  have h₀ : i.val = b+2 := rfl
  have h₁ : b < i.val := by omega
  have h₂ : i.val + 2 < a-1-b := by omega
  obtain ⟨hopen, hstart, hend, hbox, hedge, _⟩ :=
    combed_row_geometry C Q hfinish b hfit i h₁ (by omega)
  refine ⟨C.B.endpointCircle i,hopen,hstart,hend,?_,hbox,hedge⟩
  exact hcrossings C Q S b hfit i h₀ h₂ hcard hstart hend htrace

end Q23.Repair
#print axioms Q23.Repair.combed_central_circle_of_indexed_crossings

namespace Q23.Repair

private theorem reverse_latticeAdj_row {u v : Vertex} (h : latticeAdj u v) :
    latticeAdj v u := by
  simpa only [latticeAdj, ← neg_sub u.1 v.1, ← neg_sub u.2 v.2, Int.natAbs_neg] using h

private theorem outside_segment_row (C : EndpointLatticeCircle) (u v : Vertex)
    (h : latticeAdj u v)
    (hu : endpointVertexPoint u ∉ C.disk.closedDisk)
    (hv : endpointVertexPoint v ∉ C.disk.closedDisk) :
    segment ℝ (endpointVertexPoint u) (endpointVertexPoint v) ⊆ C.disk.closedDiskᶜ := by
  apply C.disk.connected_avoids_boundary_outside _
    (convex_segment _ _).isPreconnected _ ⟨_,left_mem_segment _ _ _,hu⟩
  apply disjoint_left.mpr
  intro p hp hb
  rcases segment_circle_hit_endpoint C u v h p hp hb with H|H
  · exact hu (boundary_subset_closed_row _ H)
  · exact hv (boundary_subset_closed_row _ H)

/-- Keeping one intervening physical row on either side makes the *whole*
first/last unit bond off a central contact visible in the strict trim.
Neither local walk germs nor artificial endpoints are substituted. -/
theorem PhysicalBand.row_step_in_trim {a q : ℕ} (B : PhysicalBand a q)
    (b : ℕ) (hfit : 2*b+2 ≤ a) (i : Fin a)
    (hi₁ : b+1 < i.val) (hi₂ : i.val+1 < a-1-b)
    (u v : Vertex) (hstep : latticeAdj u v)
    (hu : endpointVertexPoint u ∈ (B.endpointCircle i).disk.boundary) :
    segment ℝ (endpointVertexPoint u) (endpointVertexPoint v) ⊆
      B.railData.toWeakRailedAnnulus.trimOpen b hfit := by
  let R := B.railData.toWeakRailedAnnulus
  let O := R.trimOuterIndex b hfit
  let I := R.trimInnerIndex b hfit
  let L : Fin a := ⟨b+1,by omega⟩
  let H : Fin a := ⟨i.val+1,by omega⟩
  have hOL : O.val < L.val := by change b < b+1; omega
  have hLi : L.val < i.val := hi₁
  have hiH : i.val < H.val := by change i.val < i.val+1; omega
  have hHI : H.val < I.val := hi₂
  have huL : endpointVertexPoint u ∈ (B.endpointCircle L).disk.openDisk :=
    R.nested L i hLi (boundary_subset_closed_row _ hu)
  have huH : endpointVertexPoint u ∉ (B.endpointCircle H).disk.closedDisk := by
    intro huh
    exact disjoint_left.mp (boundary_disjoint_open_row _) hu (R.nested i H hiH huh)
  have hvO : endpointVertexPoint v ∈ (B.endpointCircle O).disk.openDisk := by
    by_contra hn
    have hvL : endpointVertexPoint v ∉ (B.endpointCircle L).disk.closedDisk :=
      fun hv => hn (R.nested O L hOL hv)
    have huL' : endpointVertexPoint u ∉ (B.endpointCircle L).disk.boundary :=
      fun hp => disjoint_left.mp (boundary_disjoint_open_row _) hp huL
    exact endpoint_outside_step (B.endpointCircle L) v u (reverse_latticeAdj_row hstep) hvL huL'
      (combing_openDisk_subset_closedDisk _ huL)
  have hvI : endpointVertexPoint v ∉ (B.endpointCircle I).disk.closedDisk := by
    intro hv
    have hvH := R.nested H I hHI hv
    have hvH' : endpointVertexPoint v ∉ (B.endpointCircle H).disk.boundary :=
      fun hp => disjoint_left.mp (boundary_disjoint_open_row _) hp hvH
    exact endpoint_outside_step (B.endpointCircle H) u v hstep huH hvH'
      (combing_openDisk_subset_closedDisk _ hvH)
  have hOu : endpointVertexPoint u ∈ (B.endpointCircle O).disk.openDisk :=
    R.nested O L hOL (combing_openDisk_subset_closedDisk _ huL)
  have hIu : endpointVertexPoint u ∉ (B.endpointCircle I).disk.closedDisk :=
    fun h => huH (combing_openDisk_subset_closedDisk _ (R.nested H I hHI h))
  have hvO' : endpointVertexPoint v ∉ (B.endpointCircle O).disk.boundary :=
    fun hp => disjoint_left.mp (boundary_disjoint_open_row _) hp hvO
  intro p hp
  exact ⟨endpoint_inside_segment (B.endpointCircle O) u v hstep hOu hvO' hp,
    outside_segment_row (B.endpointCircle I) u v hstep hIu hvI hp⟩

end Q23.Repair
#print axioms Q23.Repair.PhysicalBand.row_step_in_trim
