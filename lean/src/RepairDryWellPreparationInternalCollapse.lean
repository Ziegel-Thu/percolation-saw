import RepairZeroReductionStrictInside
import RepairNormalizationCharge
import RepairNormalizationLift
import RepairNormalizationLiftSupport

open Set
namespace Q23.Repair
namespace Normalization
noncomputable section

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private theorem contact_trace_strict (P : PhysicalPiecePartition C S)
    (hstrict : ∀ i, (C.circle i).disk.closedDisk ⊆ D.disk.openDisk)
    (j : P.quotientGraph.Vertex) (hj : 0 < (P.branch j).length) :
    P.physicalBranchImage j ⊆ D.disk.openDisk := by
  obtain ⟨i,hv,he⟩ := P.nontrivial_branch_in_one_circle j hj
  have hb : P.physicalBranchImage j ⊆ (C.circle i).disk.boundary := by
    change D.drawing.pathImage (P.branch j) ⊆ _
    rw [← (C.circle i).image_eq_boundary]
    rintro z (⟨v,hv',rfl⟩|hz)
    · exact Or.inl ⟨v,hv hv',rfl⟩
    · obtain ⟨e,he'⟩ := mem_iUnion.mp hz
      obtain ⟨hee,hz⟩ := mem_iUnion.mp he'
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he hee,hz⟩⟩)
  exact hb.trans (fun z hz => hstrict i (by
    rw [(C.circle i).disk.boundary_eq_closed_sdiff_open] at hz
    exact hz.1))

/-- Exact interior contact suppression, without a fictitious graph vertex
inside the innermost disk. The cycle orders and physical partition are
explicit inputs; the collapse, actual drawn disks, and global uniqueness
are all outputs of this step. -/
structure InternalContactCollapse (P : PhysicalPiecePartition C S) (T : Set G.Vertex)
    (hT : TerminalCycle G T S) (A : SpanningSeams P)
    (K : ∀ i : Fin r, CircleOrderCertificate P i) where
  collapse : BranchFiberCollapse P
  proper : IsProperMap collapse.map
  surjective : Function.Surjective collapse.map
  fixed_outside_open : ∀ z ∉ D.disk.openDisk, collapse.map z = z
  preserves_open : ∀ z, collapse.map z ∈ D.disk.openDisk ↔ z ∈ D.disk.openDisk
  preserves_closed : MapsTo collapse.map D.disk.closedDisk D.disk.closedDisk
  circleDisk : Fin r → JordanDisk
  circleClosed : ∀ i, (circleDisk i).closedDisk = collapse.map '' (C.circle i).disk.closedDisk
  circleOpen : ∀ i, (circleDisk i).openDisk = collapse.map '' (C.circle i).disk.openDisk
  circleBoundary : ∀ i, (circleDisk i).boundary = collapse.map '' (C.circle i).disk.boundary
  unique : UniqueSpanningCycle P.quotientGraph (BranchFiberCollapse.quotientTerminals (P:=P) T hT)
    A.toCycleOrder.toGraphCycle
  vertex_count : P.quotientGraph.vertexCount ≤ G.vertexCount
  terminals_outside : ∀ t ∈ BranchFiberCollapse.quotientTerminals (P:=P) T hT,
    collapse.vertexPosition t ∉ D.disk.closedDisk

noncomputable def InternalContactCollapse.disk
    {P : PhysicalPiecePartition C S} {T : Set G.Vertex} {hT : TerminalCycle G T S}
    {A : SpanningSeams P} {K : ∀ i, CircleOrderCertificate P i}
    (X : InternalContactCollapse P T hT A K) : LocalDiskEmbedding P.quotientGraph :=
  X.collapse.localDiskEmbedding X.preserves_closed (fun p => (X.preserves_open p).mp)

noncomputable def InternalContactCollapse.circles
    {P : PhysicalPiecePartition C S} {T : Set G.Vertex} {hT : TerminalCycle G T S}
    {A : SpanningSeams P} {K : ∀ i, CircleOrderCertificate P i}
    (X : InternalContactCollapse P T hT A K) : NestedJordanCycles X.disk r :=
  X.collapse.nestedCircleImages X.preserves_closed (fun p => (X.preserves_open p).mp)
    A K X.circleDisk X.circleClosed X.circleOpen X.circleBoundary

theorem exists_internalContactCollapse (P : PhysicalPiecePartition C S)
    (A : SpanningSeams P) (K : ∀ i, CircleOrderCertificate P i)
    (T : Set G.Vertex) (hS : UniqueSpanningCycle G T S)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hstrict : ∀ i, (C.circle i).disk.closedDisk ⊆ D.disk.openDisk) :
    Nonempty (InternalContactCollapse P T hS.1 A K) := by
  classical
  obtain ⟨f,hf,hprop,hsur,hfix,hfib⟩ :=
    P.physicalBranchCollapse_exists D.disk.openDisk ∅ D.disk.openDisk_isOpen isClosed_empty
      (fun j hj _ hz => ⟨contact_trace_strict P hstrict j hj hz,notMem_empty _⟩)
  let F : BranchFiberCollapse P := ⟨f,hf,hfib⟩
  have hFfix (z : Plane) (hz : z ∉ D.disk.openDisk) : F.map z = z :=
    hfix z (Or.inl hz)
  have hFo (z : Plane) : F.map z ∈ D.disk.openDisk ↔ z ∈ D.disk.openDisk := by
    constructor
    · intro hz
      by_contra hn
      exact hn (hFfix z hn ▸ hz)
    · intro hz
      by_contra hn
      have hh : F.map (F.map z) = F.map z := hFfix _ hn
      rcases (F.fiber _ _).mp hh with he|⟨j,hFz,hz'⟩
      · exact hn (he.symm ▸ hz)
      · by_cases hp : 0 < (P.branch j).length
        · exact hn (contact_trace_strict P hstrict j hp hFz)
        · have heq : P.physicalBranchImage j = {D.drawing.vertexPoint (P.branch j).start} :=
            D.drawing.pathImage_eq_singleton_of_length_zero (P.branch j) (by omega)
          change F.map z ∈ P.physicalBranchImage j at hFz
          change z ∈ P.physicalBranchImage j at hz'
          rw [heq,mem_singleton_iff] at hFz hz'
          exact hn ((hFz.trans hz'.symm).symm ▸ hz)
  have hClosed : MapsTo F.map D.disk.closedDisk D.disk.closedDisk := by
    intro z hz
    by_cases ho : z ∈ D.disk.openDisk
    · rw [← D.disk.closure_openDisk]
      exact subset_closure ((hFo z).mpr ho)
    · rwa [hFfix z ho]
  choose E hEb using F.exists_circle_image_disk A K
  have hImages (i : Fin r) :
      F.map '' (C.circle i).disk.openDisk = (E i).openDisk ∧
      F.map '' (C.circle i).disk.closedDisk = (E i).closedDisk :=
    (C.circle i).disk.image_regions_of_saturated_boundary (E i)
      hprop hsur (hEb i).symm (F.circle_regions_saturated i).1 (F.circle_regions_saturated i).2
  let D' := F.localDiskEmbedding hClosed (fun p => (hFo p).mp)
  let C' := F.nestedCircleImages hClosed (fun p => (hFo p).mp) A K E
    (fun i => (hImages i).2.symm) (fun i => (hImages i).1.symm) hEb
  let S0 := A.toCycleOrder.toGraphCycle
  let T' := BranchFiberCollapse.quotientTerminals (P:=P) T hS.1
  have hTerm : TerminalCycle P.quotientGraph T' S0 := by
    intro x _
    rw [A.toCycleOrder_spans]
    exact mem_univ x
  have hActual : ActualCircleImages C S S0 D' C' P.quotientModel :=
    verified_imageChecks_of_cycleOrders A K
  obtain ⟨Pos⟩ := positive_origins_of_images C S S0 D' C' P.quotientModel hActual
  have hmin (Q : GraphCycle G) (hQ : TerminalCycle G T Q) :
      cycleOffCircleCost C S ≤ cycleOffCircleCost C Q := by
    have he := hS.2.2 Q hQ
    unfold cycleOffCircleCost
    rw [he]
  have hlift (Q : GraphCycle P.quotientGraph) (hQ : TerminalCycle P.quotientGraph T' Q) :
      ∃ L : GraphCycle G, TerminalCycle G T L ∧
        {e | e ∈ L.edgeSet ∧ e ∉ circleEdges C} ⊆
         Pos.origin '' {e : {e : P.quotientGraph.Edge // e ∈ S0.edgeSet} | e.val ∈ Q.edgeSet} := by
    obtain ⟨L,_,hAccount,hMeet⟩ := simple_cycle_lift C S P.quotientModel Q
    refine ⟨L,?_,positive_support_of_route_branch_accounting C S S0 Q L P.quotientModel Pos hAccount⟩
    intro t ht
    let y := P.branchAt t (hS.1 ht)
    have hy : y ∈ T' := ⟨t,ht,rfl⟩
    have hts := P.branchAt_exterior_singleton t (hS.1 ht) (hTout t ht)
    obtain ⟨w,hw,hwL⟩ := nonempty_iff_ne_empty.mpr (hMeet y (hQ hy))
    change w ∈ (P.branch y).vertexSet at hw
    rw [hts,mem_singleton_iff] at hw
    exact hw ▸ hwL
  have hu : UniqueSpanningCycle P.quotientGraph T' S0 :=
    unique_spanning_from_physical_lifts C T T' S S0 P.quotientModel Pos hmin hTerm
      A.toCycleOrder_spans hlift
  have hSize : P.quotientGraph.vertexCount ≤ G.vertexCount := by
    letI : Fintype P.quotientGraph.Vertex := inferInstanceAs (Fintype (Fin P.quotientGraph.vertexCount))
    letI : Fintype G.Vertex := inferInstanceAs (Fintype (Fin G.vertexCount))
    let g : P.quotientGraph.Vertex → G.Vertex := fun x => (P.branch x).start
    have hg : Function.Injective g := by
      intro x y hxy
      by_contra hn
      exact disjoint_left.mp (P.branch_disjoint x y hn) (show g x ∈ (P.branch x).vertexSet from ⟨0,rfl⟩)
        (hxy.symm ▸ (show g y ∈ (P.branch y).vertexSet from ⟨0,rfl⟩))
    have he := Fintype.card_le_of_injective g hg
    change Fintype.card (Fin P.quotientGraph.vertexCount) ≤ Fintype.card (Fin G.vertexCount) at he
    simpa only [Fintype.card_fin] using he
  refine ⟨⟨F,hprop,hsur,hFfix,hFo,hClosed,E,(fun i => (hImages i).2.symm),
    (fun i => (hImages i).1.symm),hEb,hu,hSize,?_⟩⟩
  rintro t ⟨u,hu,rfl⟩
  have hg := P.branchAt_mem u (hS.1 hu)
  have hn : D.drawing.vertexPoint u ∉ D.disk.openDisk := by
    intro h
    apply hTout u hu
    rw [← D.disk.closure_openDisk]
    exact subset_closure h
  have he := F.vertexPoint_at_branch_vertex _ hg
  change F.vertexPosition _ = F.map _ at he
  rw [he,hFfix _ hn]
  exact hTout u hu

#print axioms exists_internalContactCollapse
end
end Normalization
end Q23.Repair
