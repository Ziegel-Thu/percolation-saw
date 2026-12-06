import RepairCombingCutAnnularNormalizationAugmentedAmbient
import RepairCombingCutIsolatedMarker

open Set
namespace Q23.Repair
noncomputable section

namespace EmbeddedJordanCycle
variable {H : FiniteMultigraph} {d : LocalDrawing H}

def intoAnnularSection (C : EmbeddedJordanCycle d) (E : Set H.Edge)
    (hE : E ⊆ d.localEdges) (hC : C.cycle.edgeSet ⊆ E) :
    EmbeddedJordanCycle (d.realizedAnnularSection E hE) := by
  let Q := C.cycle.inAnnularSection hC
  have hBack : Q.fromAnnularSection.edgeSet = C.cycle.edgeSet := by
    have he (i : Fin C.cycle.length) : Q.fromAnnularSection.edge i = C.cycle.edge i :=
      congrArg Subtype.val ((H.annularSectionEdge E).apply_symm_apply _)
    ext e
    exact ⟨fun ⟨i,h⟩ => ⟨i,(he i).symm.trans h⟩,fun ⟨i,h⟩ => ⟨i,(he i).trans h⟩⟩
  refine ⟨Q,C.disk,(fun _ _ => mem_univ _),?_⟩
  rw [d.annularSection_cycleImage]
  exact (show d.cycleImage Q.fromAnnularSection = d.cycleImage C.cycle by
    unfold LocalDrawing.cycleImage
    rw [hBack]; rfl).trans C.image_eq_boundary

@[simp] theorem intoAnnularSection_disk (C : EmbeddedJordanCycle d) (E : Set H.Edge)
    (hE : E ⊆ d.localEdges) (hC : C.cycle.edgeSet ⊆ E) :
    (C.intoAnnularSection E hE hC).disk = C.disk := rfl

@[simp] theorem intoAnnularSection_vertices (C : EmbeddedJordanCycle d) (E : Set H.Edge)
    (hE : E ⊆ d.localEdges) (hC : C.cycle.edgeSet ⊆ E) :
    (C.intoAnnularSection E hE hC).cycle.vertexSet = C.cycle.vertexSet := rfl
end EmbeddedJordanCycle

namespace AnnularContactFiber
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}
  {B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S}
  (X : AnnularContactFiber B)

private theorem augmented_vertex_count_le : B.augGraph.vertexCount ≤ G.vertexCount := by
  letI : Fintype G.Vertex := inferInstanceAs (Fintype (Fin G.vertexCount))
  letI : Fintype B.augGraph.Vertex := inferInstanceAs (Fintype (Fin B.augGraph.vertexCount))
  have he := Fintype.card_le_of_surjective B.augVertex B.augVertex_surjective
  change Fintype.card (Fin B.augGraph.vertexCount) ≤ Fintype.card (Fin G.vertexCount) at he
  simpa only [Fintype.card_fin] using he

/-- Each nested contractible family would make an original terminal source
reducible. The first, innermost extracted boundary supplies a verified
source marker; no spanning hypothesis is used. -/
theorem augmented_marked_nested_contradiction (hdisk : LocalDiskIrrelevance)
    (O : PendantGraphInput.SpliceOrder B) (T : Set G.Vertex)
    (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (N : ℕ) (hGN : G.vertexCount ≤ N) (u : Plane) (hu : u ∈ A.inner.openDisk)
    (F : AnnularMarkedNestedFamily X.augLocalRetainedDrawing (diskDepth N) u) : False := by
  let r := diskDepth N
  let A' := X.augAnnulus
  let T' : Set (B.augGraph.annularSection (augRetained B)).Vertex :=
    {x | ∃ t ∈ T, B.augVertex t = x}
  obtain ⟨hsub,hTerm,hUnique⟩ := augmented_retained_unique_source (B := B) O T hST hout hmin
  let Q := (B.augSource O).inAnnularSection hsub
  have hT' : T'.Nonempty := by obtain ⟨t,ht⟩ := hT; exact ⟨_,t,ht,rfl⟩
  have hTout' : ∀ t ∈ T', A'.drawing.vertexPoint t ∉ A'.closedRegion := by
    rintro _ ⟨t,ht,rfl⟩
    change X.augPoint (B.augVertex t) ∉ A.closedRegion
    rw [X.augPoint_old]
    exact fun h => hout t ht ((X.preserves_closedRegion _).mp h)
  have hZero : u ∉ (F.circle 0).disk.closedDisk := by
    intro h
    apply F.excludes_marker
    have hr : 0 < r := by dsimp [r,diskDepth]; omega
    exact combing_openDisk_subset_closedDisk _ (F.nested 0 (Fin.last r) hr h)
  obtain ⟨v,hv0,hvSource⟩ := X.augmented_contractible_cycle_meets_source O (F.circle 0) hu hZero
  choose C hCD hCV using fun i => X.augLocal_cycle_into_annulus (F.circle i)
  let J := C (Fin.last r)
  have hJ : J.disk.boundary ⊆ A'.closedRegion := by
    rw [← J.image_eq_boundary]
    rintro x (⟨v,⟨i,rfl⟩,rfl⟩|hx)
    · have he := J.edges_local ⟨i,rfl⟩
      exact A'.edges_in_annulus _ he
        (mem_iUnion.mpr ⟨he,(A'.drawing.incident_ends_in_edge_range he (J.cycle.incidence i)).1⟩)
    · obtain ⟨e,h⟩ := mem_iUnion.mp hx
      obtain ⟨he,hx⟩ := mem_iUnion.mp h
      exact A'.edges_in_annulus e (J.edges_local he) hx
  have hJL : J.disk.closedDisk ⊆ A'.closedRegion := J.disk.closedDisk_subset_annulus_of_hole_marker
    A' hJ hu (by change u ∉ (C (Fin.last r)).disk.closedDisk; rw [hCD]; exact F.excludes_marker)
  let D := A'.restrictToDrawnDisk J hJL
  have hCb (i : Fin r) : (C i.succ).disk.closedDisk ⊆ J.disk.closedDisk := by
    by_cases h : i.succ = Fin.last r
    · exact h ▸ Subset.rfl
    · have hlt : i.succ.val < (Fin.last r).val :=
        lt_of_le_of_ne (Nat.le_of_lt_succ i.succ.isLt) (fun he => h (Fin.ext he))
      change (C i.succ).disk.closedDisk ⊆ (C (Fin.last r)).disk.closedDisk
      rw [hCD,hCD]
      exact (F.nested i.succ (Fin.last r) hlt).trans (combing_openDisk_subset_closedDisk _)
  let L : NestedJordanCycles D r :=
    ⟨fun i => (C i.succ).restrictToClosedDisk J.disk (hCb i),hCb,
      fun i j hij => by
        change (C i.succ).disk.closedDisk ⊆ (C j.succ).disk.openDisk
        rw [hCD,hCD]
        exact F.nested i.succ j.succ (by simpa only [Fin.val_succ] using Nat.succ_lt_succ hij),
      fun i j hij => by
        change Disjoint (C i.succ).cycle.vertexSet (C j.succ).cycle.vertexSet
        rw [hCV,hCV]
        exact F.disjoint i.succ j.succ (fun h => hij (Fin.succ_injective _ h))⟩
  have hv : A'.drawing.vertexPoint v ∈ (C 0).disk.closedDisk := by
    have hb := ((C 0).mem_boundary_iff_vertex v).mpr ((hCV 0).symm ▸ hv0)
    rw [(C 0).disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.1
  have hr : r > 7 * Nat.log 3 (B.augGraph.annularSection (augRetained B)).vertexCount + 8 := by
    have hsize : (B.augGraph.annularSection (augRetained B)).vertexCount ≤ N :=
      (augmented_vertex_count_le (B := B)).trans hGN
    have hlog := Nat.log_mono_right (b := 3) hsize
    dsimp [r,diskDepth]
    omega
  obtain ⟨Q',hQ',hvQ'⟩ := hdisk _ D T' r L v hT'
    (fun t ht hc => hTout' t ht (hJL hc)) hr
    (fun i _ => by
      change A'.drawing.vertexPoint v ∈ (C i.succ).disk.openDisk
      rw [hCD]
      rw [hCD] at hv
      exact F.nested 0 i.succ (by simp) hv) ⟨Q,hTerm⟩
  have hEq := hUnique Q' hQ'
  have hvQ : v ∈ Q.vertexSet := hvSource
  exact hvQ' ((cycle_vertex_eq_of_edge_eq hEq).symm ▸ hvQ)

end AnnularContactFiber
end
end Q23.Repair
#print axioms Q23.Repair.AnnularContactFiber.augmented_marked_nested_contradiction
