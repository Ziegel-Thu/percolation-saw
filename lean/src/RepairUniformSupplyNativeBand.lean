import RepairUniformSupplyCommonBandGraph
import RepairUniformSupplyBandPackage
import RepairUniformSupplyRoutePieces
import RepairCircleArc

open Set
noncomputable section
namespace Q23.Repair

/-- The native-lattice certificate from the actual coarse construction.
The final graph and its incidences are constructed after these geometric
facts, not assumed in the certificate. -/
structure UniformSupplyNativeBand (ω : Environment) (m q : ℕ) where
  m_ge_two : 2 ≤ m
  C : Fin m → EndpointLatticeCircle
  s : Fin q → Vertex
  n : Fin q → ℕ
  W : ∀ j, SAW (s j) (n j)
  outer : JordanDisk
  inner : JordanDisk
  outer_eq : ∀ i, i.val = 0 → (C i).disk = outer
  inner_eq : ∀ i, i.val + 1 = m → (C i).disk = inner
  inner_inside : inner.closedDisk ⊆ outer.openDisk
  circle_open : ∀ i, (C i).isOpen ω
  rail_open : ∀ j, isOpenWalk ω (W j)
  nested : ∀ i j, i.val < j.val → (C j).disk.closedDisk ⊆ (C i).disk.openDisk
  circle_inside : ∀ i, (C i).disk.boundary ⊆ closedAnnulus outer inner
  rail_inside : ∀ j, endpointWalkTrace (W j) ⊆ closedAnnulus outer inner
  rail_positive : ∀ j, 0 < n j
  rail_disjoint : ∀ i j, i ≠ j → Disjoint (endpointWalkTrace (W i)) (endpointWalkTrace (W j))
  start_outer : ∀ j, endpointVertexPoint (s j) ∈ outer.boundary
  finish_inner : ∀ j, endpointVertexPoint ((W j).vertices (Fin.last (n j))) ∈ inner.boundary
  contact_connected : ∀ i j, IsConnected ((C i).disk.boundary ∩ endpointWalkTrace (W j))
  contact_order : ∀ j, ∃ p : Fin m → Fin (n j+1),
    (∀ i, endpointVertexPoint ((W j).vertices (p i)) ∈ (C i).disk.boundary) ∧
    ∀ i k, i.val < k.val → (p i).val < (p k).val
  outer_contact : ∀ j, outer.boundary ∩ endpointWalkTrace (W j) = {endpointVertexPoint (s j)}
  inner_contact : ∀ j, inner.boundary ∩ endpointWalkTrace (W j) =
    {endpointVertexPoint ((W j).vertices (Fin.last (n j)))}

/-- Assemble all native geometry into exactly the original physical band.
One common vertex/edge index realizes both the circle and rail incidence. -/
theorem UniformSupplyNativeBand.exists_physical_band {ω : Environment} {m q : ℕ}
    (B : UniformSupplyNativeBand ω m q) :
    ∃ Q : PhysicalBand m q, Q.isOpen ω ∧ Q.annulus.outer = B.outer ∧ Q.annulus.inner = B.inner := by
  classical
  obtain ⟨P,hOpen,hEdge,hCircle,hRail⟩ :=
    uniformSupply_common_band_graph B.C B.s B.n B.W B.circle_open B.rail_open
  choose C hDisk hCV hCE using fun i => P.embed_latticeCircle (B.C i) (hCircle i).1 (hCircle i).2
  choose W hLen hIdx hWV hWE hStart hFinish hTrace using
    fun j => P.graphPath_of_saw_indexed (B.W j) (hRail j).1 (hRail j).2
  have hCircTrace (i : Fin m) : P.drawing.cycleImage (C i).cycle = (B.C i).disk.boundary := by
    rw [(C i).image_eq_boundary,hDisk]
  have hSource (j : Fin q) : P.drawing.vertexPoint (W j).start = endpointVertexPoint (B.s j) := by
    change latticePoint (P.vertex (W j).start) = _
    rw [hStart]
    rfl
  have hTarget (j : Fin q) : P.drawing.vertexPoint (W j).finish =
      endpointVertexPoint ((B.W j).vertices (Fin.last (B.n j))) := by
    change latticePoint (P.vertex (W j).finish) = _
    rw [hFinish]
    rfl
  have allAnn (e : P.graph.Edge) : P.drawing.edgeImage e ⊆ closedAnnulus B.outer B.inner := by
    rw [P.bond_trace]
    intro p hp
    rcases hEdge e with hi|hj
    · obtain ⟨i,⟨k,hk⟩⟩ := mem_iUnion.mp hi
      apply B.circle_inside i
      rw [← hk] at hp
      exact (B.C i).edgeTrace_boundary k hp
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      apply B.rail_inside j
      rw [uniformSupply_trace_eq_physical_support]
      exact Or.inr (mem_iUnion₂.mpr ⟨P.bond e,hj,hp⟩)
  let A : LocalAnnulusEmbedding P.graph :=
    { outer := B.outer, inner := B.inner, inner_inside := B.inner_inside,
      drawing := P.drawing, edges_in_annulus := fun e _ => allAnn e,
      interior_complete := fun _ _ _ _ => trivial }
  have bcDisj {i j : Fin m} (h : i.val < j.val) :
      Disjoint (B.C i).disk.boundary (B.C j).disk.boundary := by
    apply disjoint_left.mpr
    intro p hi hj
    rw [JordanDisk.boundary_eq_closed_sdiff_open] at hi hj
    exact hi.2 (B.nested i j h hj.1)
  have cDisj (i j : Fin m) (h : i ≠ j) : Disjoint (B.C i).disk.boundary (B.C j).disk.boundary := by
    have hh := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h)
    exact hh.elim (fun h => bcDisj h) (fun h => (bcDisj h).symm)
  let R : RailedAnnulus A m q :=
    { circles_at_least_two := B.m_ge_two
      circle := C
      outer_boundary := fun i hi => by
        change (C i).disk.closedDisk = B.outer.closedDisk
        rw [hDisk,B.outer_eq i hi]
      inner_boundary := fun i hi => by
        change (C i).disk.closedDisk = B.inner.closedDisk
        rw [hDisk,B.inner_eq i hi]
      nested := fun i j h => by rw [hDisk,hDisk]; exact B.nested i j h
      circle_vertices_disjoint := by
        intro i j hij
        apply disjoint_left.mpr
        intro v hvi hvj
        have ha : P.drawing.vertexPoint v ∈ (B.C i).disk.boundary := by
          rw [← hCircTrace i]; exact Or.inl ⟨v,hvi,rfl⟩
        have hb : P.drawing.vertexPoint v ∈ (B.C j).disk.boundary := by
          rw [← hCircTrace j]; exact Or.inl ⟨v,hvj,rfl⟩
        exact disjoint_left.mp (cDisj i j hij) ha hb
      circles_in_annulus := fun i => by
        change P.drawing.cycleImage (C i).cycle ⊆ closedAnnulus B.outer B.inner
        rw [hCircTrace]; exact B.circle_inside i
      rail := W
      rail_nontrivial := fun j => by rw [hLen]; exact B.rail_positive j
      rail_edges_local := fun j v _ => trivial
      rail_in_annulus := fun j => by
        change P.drawing.pathImage (W j) ⊆ closedAnnulus B.outer B.inner
        rw [hTrace]; exact B.rail_inside j
      rails_disjoint := by
        intro i j hij
        apply disjoint_left.mpr
        intro v hi hj
        have ha : P.drawing.vertexPoint v ∈ endpointWalkTrace (B.W i) := by
          rw [← hTrace i]; exact Or.inl ⟨v,hi,rfl⟩
        have hb : P.drawing.vertexPoint v ∈ endpointWalkTrace (B.W j) := by
          rw [← hTrace j]; exact Or.inl ⟨v,hj,rfl⟩
        exact disjoint_left.mp (B.rail_disjoint i j hij) ha hb
      start_on_outer := fun j => by
        change P.drawing.vertexPoint (W j).start ∈ B.outer.boundary
        rw [hSource]; exact B.start_outer j
      finish_on_inner := fun j => by
        change P.drawing.vertexPoint (W j).finish ∈ B.inner.boundary
        rw [hTarget]; exact B.finish_inner j
      circle_rail_connected := fun i j => by
        change IsConnected (P.drawing.cycleImage (C i).cycle ∩ P.drawing.pathImage (W j))
        rw [hTrace,hCircTrace]; exact B.contact_connected i j
      circles_met_in_order := by
        intro j
        obtain ⟨pos,hMem,hOrder⟩ := B.contact_order j
        let p (i : Fin m) : Fin ((W j).length+1) := Fin.cast (by rw [hLen j]) (pos i)
        refine ⟨p,?_,hOrder⟩
        intro i
        have ha := (B.C i).lattice_boundary_vertex _ (hMem i)
        have hx : P.vertex ((W j).vertex (p i)) ∈ range (B.C i).vertex := by
          have hi : P.vertex ((W j).vertex (p i)) = (B.W j).vertices (pos i) := hIdx j (pos i)
          rw [hi]
          exact ha
        rw [← hCV i] at hx
        obtain ⟨u,hu,he⟩ := hx
        have h := P.vertex_injective he
        exact h ▸ hu
      outer_contact_endpoint := by
        intro i j hi
        change (P.drawing.cycleImage (C i).cycle ∩ P.drawing.pathImage (W j)) =
          {P.drawing.vertexPoint (W j).start}
        rw [hCircTrace,hTrace,hSource,B.outer_eq i hi]
        exact B.outer_contact j
      inner_contact_endpoint := by
        intro i j hi
        change (P.drawing.cycleImage (C i).cycle ∩ P.drawing.pathImage (W j)) =
          {P.drawing.vertexPoint (W j).finish}
        rw [hCircTrace,hTrace,hTarget,B.inner_eq i hi]
        exact B.inner_contact j }
  let L : UniformSupplyLiftedBand P m q hOpen :=
    ⟨B.outer,B.inner,B.inner_inside,allAnn,R⟩
  exact ⟨L.physicalBand,L.physicalBand_open,rfl,rfl⟩

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyNativeBand.exists_physical_band
