import RepairZeroBranchCollapse
import RepairZeroReductionDrawnTransport
import RepairSaturatedJordanImage

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

private theorem branchSingleton_of_zero (x : P.quotientGraph.Vertex) (h : (P.branch x).length = 0) :
    (P.physicalBranchImage x).Subsingleton := by
  change (D.drawing.pathImage (P.branch x)).Subsingleton
  rw [D.drawing.pathImage_eq_singleton_of_length_zero _ h]
  exact subsingleton_singleton

private theorem subset_jordan_boundary_of_support (J : EmbeddedJordanCycle D.drawing)
    (p : GraphPath G) (hv : p.vertexSet ⊆ J.cycle.vertexSet) (he : p.edgeSet ⊆ J.cycle.edgeSet) :
    D.drawing.pathImage p ⊆ J.disk.boundary := by
  rw [← J.image_eq_boundary]
  rintro x (⟨v,hv',rfl⟩|hh)
  · exact Or.inl ⟨v,hv hv',rfl⟩
  · obtain ⟨e,h'⟩ := mem_iUnion.mp hh
    obtain ⟨hee,hh⟩ := mem_iUnion.mp h'
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he hee,hh⟩⟩)

/-- Both sides of each real input Jordan disk are saturated under the exact
physical branch fibers. Branches on a different circle are wholly on
the same (strict) side by nesting; zero-length branches add no fibers. -/
theorem BranchFiberCollapse.circle_regions_saturated (F : BranchFiberCollapse P) (i : Fin r) :
    (∀ x y, F.map x = F.map y →
      (x ∈ (C.circle i).disk.openDisk ↔ y ∈ (C.circle i).disk.openDisk)) ∧
    (∀ x y, F.map x = F.map y →
      (x ∈ (C.circle i).disk.closedDisk ↔ y ∈ (C.circle i).disk.closedDisk)) := by
  have same (x y : Plane) (hxy : F.map x = F.map y) :
      (x ∈ (C.circle i).disk.openDisk ↔ y ∈ (C.circle i).disk.openDisk) ∧
      (x ∈ (C.circle i).disk.closedDisk ↔ y ∈ (C.circle i).disk.closedDisk) := by
    rcases (F.fiber x y).mp hxy with rfl|⟨a,hx,hy⟩
    · exact ⟨Iff.rfl,Iff.rfl⟩
    by_cases ha : 0 < (P.branch a).length
    swap
    · have hEq := branchSingleton_of_zero (P := P) a (by omega) hx hy
      subst y
      exact ⟨Iff.rfl,Iff.rfl⟩
    obtain ⟨j,hv,he⟩ := P.nontrivial_branch_in_one_circle a ha
    have hb := subset_jordan_boundary_of_support (C.circle j) (P.branch a) hv he
    have hxB := hb hx
    have hyB := hb hy
    rw [(C.circle j).disk.boundary_eq_closed_sdiff_open] at hxB hyB
    rcases lt_trichotomy j.val i.val with h|h|h
    · have hxo := C.nesting j i h hxB.1
      have hyo := C.nesting j i h hyB.1
      have into (z : Plane) (hz : z ∈ (C.circle i).disk.openDisk) :
          z ∈ (C.circle i).disk.closedDisk := by
        obtain ⟨q,_,rfl⟩ := hz; exact ⟨q,rfl⟩
      exact ⟨iff_of_true hxo hyo,iff_of_true (into _ hxo) (into _ hyo)⟩
    · have he : j = i := Fin.ext h
      subst j
      exact ⟨iff_of_false hxB.2 hyB.2,iff_of_true hxB.1 hyB.1⟩
    · have hxc : x ∉ (C.circle i).disk.closedDisk := fun h' => hxB.2 (C.nesting i j h h')
      have hyc : y ∉ (C.circle i).disk.closedDisk := fun h' => hyB.2 (C.nesting i j h h')
      have out {z : Plane} (hz : z ∉ (C.circle i).disk.closedDisk) :
          z ∉ (C.circle i).disk.openDisk := by
        rintro ⟨q,_,rfl⟩; exact hz ⟨q,rfl⟩
      exact ⟨iff_of_false (out hxc) (out hyc),iff_of_false hxc hyc⟩
  exact ⟨fun x y h => (same x y h).1,fun x y h => (same x y h).2⟩

/-- Actual original reduction when all its nontrivial physical branches
are strictly inside the ambient disk. This verifies the complete
geometric construction in the interior case; boundary-touching branches
are not covered by this sufficient condition. -/
theorem local_zero_cost_reduction_of_internal_physical_branches
    (P : PhysicalPiecePartition C S) (A : SpanningSeams P)
    (K : ∀ i : Fin r, CircleOrderCertificate P i)
    (T : Set G.Vertex) (v : G.Vertex) (hT : TerminalCycle G T S)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r) (hvinside : ∀ i : Fin r, i.val = 0 →
      D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hvS : v ∈ S.vertexSet)
    (hin : ∀ x, 0 < (P.branch x).length → P.physicalBranchImage x ⊆ D.disk.openDisk) :
    Nonempty (LocalZeroCostReduction D T r C S v) := by
  have hCenter : ∀ x, 0 < (P.branch x).length →
      D.drawing.vertexPoint v ∉ P.physicalBranchImage x := by
    intro x hx h
    have hvr := (D.drawing.vertex_mem_pathImage_iff (P.branch x) v).mp h
    let y := P.branchAt v hvS
    have hY : (P.branch y).vertexSet = {v} := P.branchAt_innermost_singleton v hvS hr hvinside
    have hy : v ∈ (P.branch y).vertexSet := by rw [hY]; exact mem_singleton _
    have he : x = y := by
      by_contra hn; exact disjoint_left.mp (P.branch_disjoint _ _ hn) hvr hy
    have hsingle : (P.branch x).vertexSet = {v} := he.symm ▸ hY
    have hst : (P.branch x).start = v := mem_singleton_iff.mp
      (hsingle ▸ (show (P.branch x).start ∈ (P.branch x).vertexSet from ⟨0,rfl⟩))
    have hfn : (P.branch x).finish = v := mem_singleton_iff.mp
      (hsingle ▸ (show (P.branch x).finish ∈ (P.branch x).vertexSet from ⟨Fin.last _,rfl⟩))
    have h01 := congrArg Fin.val ((P.branch x).vertex_injective (hst.trans hfn.symm))
    change 0 = (P.branch x).length at h01
    omega
  obtain ⟨f,hcont,hprop,hsur,hfix,hfib⟩ :=
    P.physicalBranchCollapse_exists D.disk.openDisk {D.drawing.vertexPoint v}
      D.disk.openDisk_isOpen isClosed_singleton
      (fun x hx _ h => ⟨hin x hx h,fun hp => hCenter x hx ((mem_singleton_iff.mp hp) ▸ h)⟩)
  let F : BranchFiberCollapse P := ⟨f,hcont,hfib⟩
  have hOpen : ∀ p, F.map p ∈ D.disk.openDisk → p ∈ D.disk.openDisk := by
    intro p h
    by_contra hn
    have hh := hfix p (Or.inl hn)
    exact hn (hh ▸ h)
  have hClosed : MapsTo F.map D.disk.closedDisk D.disk.closedDisk := by
    intro p hp
    by_contra hn
    change f p ∉ D.disk.closedDisk at hn
    have hout : f p ∉ D.disk.openDisk := by
      rintro ⟨q,_,hq⟩; exact hn ⟨q,hq⟩
    have h := hfix (f p) (Or.inl hout)
    rcases (hfib (f p) p).mp h with he|⟨x,hx,hy⟩
    · exact hn (by rwa [he])
    · by_cases hp' : 0 < (P.branch x).length
      · obtain ⟨q,_,hq⟩ := hin x hp' hx
        exact hn ⟨q,hq⟩
      · have h' := branchSingleton_of_zero (P := P) x (by omega) hx hy
        exact hn (by rwa [h'])
  choose E hEb using F.exists_circle_image_disk A K
  have hE (i : Fin r) :
      F.map '' (C.circle i).disk.openDisk = (E i).openDisk ∧
      F.map '' (C.circle i).disk.closedDisk = (E i).closedDisk :=
    (C.circle i).disk.image_regions_of_saturated_boundary (E i)
      hprop hsur (hEb i).symm (F.circle_regions_saturated i).1 (F.circle_regions_saturated i).2
  have fix_outside (u : G.Vertex) (_ : u ∈ S.vertexSet)
      (h : D.drawing.vertexPoint u ∉ D.disk.closedDisk) :
      F.map (D.drawing.vertexPoint u) = D.drawing.vertexPoint u :=
    hfix _ (Or.inl (by rintro ⟨q,_,hq⟩; exact h ⟨q,hq⟩))
  have fix_v : F.map (D.drawing.vertexPoint v) = D.drawing.vertexPoint v :=
    hfix _ (Or.inr (mem_singleton _))
  exact ⟨F.toLocalZeroCostReduction hClosed hOpen A K E
    (fun i => (hE i).2.symm) (fun i => (hE i).1.symm) hEb T v hT hTout hr hvinside hvS
    fix_outside fix_v⟩

/-- Direct version at the original input level when the actual nested
closed disks (e.g. a strictly interior outermost disk) are contained in
the ambient open disk. No branch or cycle order is supplied separately. -/
theorem local_zero_cost_reduction_of_strictly_internal_circles
    (D : LocalDiskEmbedding G) (T : Set G.Vertex) (r : ℕ) (C : NestedJordanCycles D r)
    (S : GraphCycle G) (v : G.Vertex)
    (hT : T.Nonempty) (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r) (hvinside : ∀ i : Fin r, i.val = 0 →
      D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet)
    (hstrict : ∀ i, (C.circle i).disk.closedDisk ⊆ D.disk.openDisk) :
    Nonempty (LocalZeroCostReduction D T r C S v) := by
  obtain ⟨P⟩ := physical_piece_partition_of_reduction_inputs T v hT hTout hr hvinside hS hvS
  obtain ⟨A⟩ := spanning_seams_of_reduction_inputs (P := P) T v hT hTout hr hvinside hS hvS
  let K (i : Fin r) := Classical.choice
    (circle_orders_of_reduction_inputs P T v hT hTout hr hvinside hS hvS i)
  refine local_zero_cost_reduction_of_internal_physical_branches P A K T v hS.1
    hTout hr hvinside hvS ?_
  intro x hx
  obtain ⟨i,hiV,hiE⟩ := P.nontrivial_branch_in_one_circle x hx
  have hb : (C.circle i).disk.boundary ⊆ (C.circle i).disk.closedDisk := by
    rw [(C.circle i).disk.boundary_eq_closed_sdiff_open]
    exact sdiff_subset
  exact (subset_jordan_boundary_of_support (C.circle i) (P.branch x) hiV hiE).trans
    (hb.trans (hstrict i))

#print axioms local_zero_cost_reduction_of_strictly_internal_circles
#print axioms BranchFiberCollapse.circle_regions_saturated
#print axioms local_zero_cost_reduction_of_internal_physical_branches
end Q23.Repair.Normalization
