import RepairDryWellPreparationOldLegFamily
import RepairDryWellPreparationQuotientLeg
import RepairDryWellPreparationLegCount

open Set
namespace Q23.Repair
open Normalization PendantGraphInput

noncomputable section
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private theorem pathImage_eq_closure_pathInterior (d : LocalDrawing G)
    (p : GraphPath G) (hp : 0 < p.length) (hl : p.edgeSet ⊆ d.localEdges) :
    d.pathImage p = closure (d.pathInterior p) := by
  let f := Q23.External.planeHomeomorph
  let E := (f ⁻¹' d.pathImage p) \ {f.symm (d.vertexPoint p.start),f.symm (d.vertexPoint p.finish)}
  have hE : f '' E = d.pathInterior p := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hx.1,?_⟩
      rintro (h|h)
      · exact hx.2 (Or.inl (f.injective ((show f x = d.vertexPoint p.start from h).trans
          (f.apply_symm_apply _).symm)))
      · exact hx.2 (Or.inr (f.injective ((show f x = d.vertexPoint p.finish from h).trans
          (f.apply_symm_apply _).symm)))
    · intro hz
      refine ⟨f.symm z,⟨?_,?_⟩,f.apply_symm_apply z⟩
      · change f (f.symm z) ∈ d.pathImage p
        rw [f.apply_symm_apply]
        exact hz.1
      · rintro (h|h)
        · exact hz.2 (Or.inl (f.symm.injective h))
        · exact hz.2 (Or.inr (f.symm.injective h))
  have hArc := d.drawn_path_schoenflies_arc p hp hl
  have hstart : d.vertexPoint p.start ∈ closure (d.pathInterior p) := by
    rw [← hE,← f.apply_symm_apply (d.vertexPoint p.start)]
    exact image_closure_subset_closure_image f.continuous
      ⟨f.symm (d.vertexPoint p.start),hArc.left_mem_closure_diff,rfl⟩
  have hfinish : d.vertexPoint p.finish ∈ closure (d.pathInterior p) := by
    rw [← hE,← f.apply_symm_apply (d.vertexPoint p.finish)]
    exact image_closure_subset_closure_image f.continuous
      ⟨f.symm (d.vertexPoint p.finish),hArc.right_mem_closure_diff,rfl⟩
  refine Subset.antisymm ?_ (closure_minimal sdiff_subset (d.pathImage_isClosed p hl))
  intro x hx
  by_cases h : x ∈ ({d.vertexPoint p.start,d.vertexPoint p.finish} : Set Plane)
  · rcases h with h|h
    · exact (show x = d.vertexPoint p.start from h).symm ▸ hstart
    · exact (show x = d.vertexPoint p.finish from h).symm ▸ hfinish
  · exact subset_closure (show x ∈ d.pathInterior p from ⟨hx,h⟩)

/-- The actual dry well after convexity, in the original target shape.
All quotient legs are real original-seam quotient paths. Finite counting
uses actual contact sets and the retained first/higher interval geometry. -/
theorem dryWell_of_actual_cropped_convex
    (Y : ActualConvexInputs C S) (o z : Fin r) (ho : o.val+1 = r) (hz : z.val = 0)
    (hop : 0 < o.val) (hO : (C.circle o).disk = D.disk)
    (hc : ConvexLinkage Y.cycles Y.linkage)
    (T : Set G.Vertex) (hS : UniqueSpanningCycle G T S) (hT : T.Nonempty)
    (hout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hSimple : SimpleFiniteGraph G) :
    ∃ (H : FiniteMultigraph) (D' : LocalDiskEmbedding H) (T' : Set H.Vertex)
      (W : DryWell D' T' o.val), H.vertexCount ≤ G.vertexCount := by
  classical
  let F := retainedPrefix C o
  let up (k : Fin o.val) : Fin r := k.castLE (Nat.le_of_lt o.isLt)
  have hStrict (k : Fin o.val) : (F.circle k).disk.closedDisk ⊆ D.disk.openDisk :=
    retainedPrefix_strict C o hO k
  obtain ⟨P,SE,K,⟨X⟩⟩ := exists_actualInternalContactCollapse Y F T hS hT hout hSimple hStrict
  let E := Y.EnteringBranches
  letI : Fintype E := Fintype.ofFinite E
  let B : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let L (i : E) := Classical.choice (Y.exists_oldPreparedLegData o z ho hz hop hO hc i)
  have hPath (i : E) := X.exists_quotient_preparedLeg Y i.val (L i).leg (X.quotient_has_exterior hT)
  choose Q hQpos hQE hQstart hQfinish hQs hQf hQimg hQint using hPath
  let D' := X.disk
  let S' := SE.toCycleOrder.toGraphCycle
  let T' := BranchFiberCollapse.quotientTerminals (P:=P) T hS.1
  let level := fun (i : E) => (L i).level
  let q (i : E) (k : Fin o.val) := pathCycleVertices (Q i) (X.circles.circle k).cycle
  let Geo (i : E) (k : Fin o.val) :=
    (X.collapse.map '' D.drawing.pathImage (L i).leg.path) ∩ (X.circleDisk k).boundary
  have hSat (i : E) := Y.preparedLeg_saturated i.val (L i).leg P hStrict X.collapse
  have hContact (i : E) (k : Fin o.val) : D'.drawing.vertexPoint '' q i k = Geo i k := by
    calc
      _ = X.collapse.map '' (D.drawing.pathImage (L i).leg.path ∩ (F.circle k).disk.boundary) :=
        X.quotient_leg_contact_vertices_image (L i).leg.path (Q i)
          ((hQE i).trans inter_subset_left) (hQimg i) (hSat i) k
      _ = _ := Y.preparedLeg_contact_image_eq i.val (L i).leg X hStrict k
  have hCard (i : E) (k : Fin o.val) : (q i k).ncard = (Geo i k).ncard := by
    rw [← hContact]
    exact (ncard_image_of_injective _ D'.drawing.vertex_injective).symm
  have hTop (i : E) : ∃ x, Geo i (level i) = {x} := by
    apply Y.collapsed_firstContact_geometry i.val (L i).leg o z (up (level i)) ho hz hO
      (level i).isLt hc (L i).hits_level ?_ (level i) rfl X hS.2.1 hStrict
    intro t ht
    let k : Fin o.val := ⟨t.val,ht.trans (level i).isLt⟩
    exact (L i).misses_lower k ht
  have hMiss (i : E) (k : Fin o.val) (hk : k.val < (level i).val) : q i k = ∅ := by
    have hB : (F.circle k).disk.boundary ⊆ D.disk.openDisk := by
      rw [(F.circle k).disk.boundary_eq_closed_sdiff_open]
      exact sdiff_subset.trans (hStrict k)
    have hMiss := (L i).misses_lower k hk
    have he : D'.drawing.vertexPoint '' q i k = ∅ := by
      rw [X.quotient_leg_contact_vertices_image (L i).leg.path (Q i)
        ((hQE i).trans inter_subset_left) (hQimg i) (hSat i) k]
      rw [(L i).leg.contact_trace_eq_on_inside Y i.val hB,hMiss,image_empty]
    exact image_eq_empty.mp he
  have hOuter (i : E) (k : Fin o.val) (hk : (level i).val < k.val) : (q i k).ncard = 2 := by
    rw [hCard]
    obtain ⟨a,b,hab,he⟩ := Y.collapsed_higherContact_geometry i.val (L i).leg o z (up k)
      ho hz hO (by have := hk; change 0 < k.val; omega) k.isLt hc
      ((L i).higher_open_visit k hk) k rfl X hS.2.1 hStrict
    change Geo i k = {a,b} at he
    rw [he,ncard_pair hab]
  have hCover (k : Fin o.val) (x : P.quotientGraph.Vertex)
      (hx : x ∈ (X.circles.circle k).cycle.vertexSet) : ∃ i : E, x ∈ (Q i).vertexSet := by
    have hu : (P.branch x).start ∈ (P.branch x).vertexSet := ⟨0,rfl⟩
    have hvC : (P.branch x).start ∈ (F.circle k).cycle.vertexSet := (K k).image_vertices_forward x hx hu
    have hB := ((F.circle k).mem_boundary_iff_vertex _).mpr hvC
    rw [(F.circle k).disk.boundary_eq_closed_sdiff_open] at hB
    have hvO := hStrict k hB.1
    obtain ⟨i,hi⟩ := (Y.branch_cover_iff _).mpr ⟨P.branch_in_S x hu,(F.disks_in_disk k) hB.1⟩
    have hvW := (D.drawing.vertex_mem_pathImage_iff _ _).mpr hi
    let j : E := ⟨i,⟨_,hvW,hvO⟩⟩
    refine ⟨j,(D'.drawing.vertex_mem_pathImage_iff (Q j) x).mp ?_⟩
    have hvL : D.drawing.vertexPoint (P.branch x).start ∈ D.drawing.pathInterior (L j).leg.path :=
      (L j).leg.interior_exact.symm ▸ ⟨hvW,hvO⟩
    have hpos := X.collapse.map_of_branch_mem x (Or.inl ⟨(P.branch x).start,hu,rfl⟩)
    rw [hQimg]
    exact ⟨_,hvL.1,hpos⟩
  have hDisj (i j : E) (h : i ≠ j) :
      Disjoint (D'.drawing.pathInterior (Q i)) (D'.drawing.pathInterior (Q j)) := by
    apply disjoint_left.mpr
    intro x hx hy
    rw [hQint] at hx hy
    obtain ⟨a,ha,rfl⟩ := hx
    have ha' : a ∈ X.collapse.map ⁻¹' (X.collapse.map '' D.drawing.pathImage (L j).leg.path) :=
      (image_mono sdiff_subset) hy
    have hb := hSat j ▸ ha'
    exact disjoint_left.mp (Y.branches.pathImage_disjoint D.drawing
      (fun h => ‹i ≠ j› (Subtype.ext h))) ((L i).leg.image_subset ha.1) ((L j).leg.image_subset hb)
  have hTopCard (i : E) : (q i (level i)).ncard = 1 := by
    rw [hCard]
    obtain ⟨x,hx⟩ := hTop i
    rw [hx,ncard_singleton]
  have hTwo : 2 ≤ Fintype.card E := by
    apply dryWell_preparation_at_least_two_legs hop X.circles _ (fun i => Q (B i))
      (fun i => level (B i))
    · intro k v hv
      obtain ⟨i,hi⟩ := hCover k v hv
      exact ⟨B.symm i,by rwa [B.apply_symm_apply]⟩
    · exact fun i k hk => hMiss (B i) k hk
    · exact fun i => hTopCard (B i)
  have hSuccessor (i : E) (hi : (level i).val+1 < o.val) :
      ∃ j : E, j ≠ i ∧ D'.drawing.pathImage (Q j) ⊆
        awaySide D'.disk.closedDisk (D'.drawing.pathImage (Q i))
          (X.circles.circle ⟨0,hop⟩).disk.openDisk ∧
        ∃ k : Fin o.val, k.val = (level i).val+1 ∧ (q j k).Nonempty := by
    have hMiss' : ∀ t : Fin r, t.val < (up (level i)).val →
        D.drawing.pathImage (Y.branches.path i.val) ∩ (C.circle t).disk.boundary = ∅ := by
      intro t ht
      let k : Fin o.val := ⟨t.val,ht.trans (level i).isLt⟩
      exact (L i).misses_lower k ht
    obtain ⟨j,M,n,hji,hn,hAway,⟨p,hp,hnp⟩⟩ := Y.preparedLeg_successor o z ho hz hop hO hc i.val
      (L i).leg (up (level i)) hi (L i).hits_level hMiss'
    change n.val = (level i).val + 1 at hn
    let k : Fin o.val := ⟨n.val,by omega⟩
    have hB : p ∈ (F.circle k).disk.boundary := hnp
    have hpO : p ∈ D.disk.openDisk := hStrict k (by
      rw [(F.circle k).disk.boundary_eq_closed_sdiff_open] at hB
      exact hB.1)
    have hOld : p ∈ D.drawing.pathImage (Y.branches.path j) := M.image_subset hp
    let j' : E := ⟨j,⟨p,hOld,hpO⟩⟩
    have hL : D.drawing.pathImage (L j').leg.path = D.drawing.pathImage M.path := by
      rw [pathImage_eq_closure_pathInterior D.drawing (L j').leg.path (L j').leg.positive (L j').leg.edges_local,
        pathImage_eq_closure_pathInterior D.drawing M.path M.positive M.edges_local,
        (L j').leg.interior_exact,M.interior_exact]
    have hZero : (F.circle ⟨0,hop⟩).disk.openDisk = (C.circle z).disk.openDisk := by
      change (C.circle (up ⟨0,hop⟩)).disk.openDisk = _
      rw [show up ⟨0,hop⟩ = z from Fin.ext hz.symm]
    refine ⟨j',fun h => hji (congrArg Subtype.val h),?_,k,hn,?_⟩
    · rw [hQimg,hQimg]
      change X.collapse.map '' D.drawing.pathImage (L j').leg.path ⊆
        awaySide D.disk.closedDisk (X.collapse.map '' D.drawing.pathImage (L i).leg.path)
          (X.circleDisk ⟨0,hop⟩).openDisk
      rw [← Y.preparedLeg_awaySide_image_eq i.val (L i).leg X hStrict ⟨0,hop⟩,hZero,hL]
      exact image_mono hAway
    · have hk' : X.collapse.map p ∈ D'.drawing.vertexPoint '' q j' k := by
        rw [X.quotient_leg_contact_vertices_image (L j').leg.path (Q j')
          ((hQE j').trans inter_subset_left) (hQimg j') (hSat j') k,hL]
        exact ⟨p,⟨hp,hB⟩,rfl⟩
      obtain ⟨v,hv,_⟩ := hk'
      exact ⟨v,hv⟩
  refine ⟨P.quotientGraph,D',T',?_,X.vertex_count⟩
  refine {
    w_positive := hop
    spanning := S'
    unique_spanning := X.unique
    terminals_nonempty := ?_
    terminals_outside := X.terminals_outside
    cycles := X.circles
    cycles_strictly_inside := ?_
    legCount := Fintype.card E
    at_least_two_legs := hTwo
    leg := fun i => Q (B i)
    level := fun i => level (B i)
    leg_nontrivial := fun i => hQpos (B i)
    leg_edges_in_spanning := fun i => (hQE (B i)).trans inter_subset_left
    leg_edges_local := fun i => (hQE (B i)).trans inter_subset_right
    leg_start_on_boundary := ?_
    leg_finish_on_boundary := ?_
    leg_interior_inside := ?_
    legs_internally_disjoint := fun i j h => hDisj (B i) (B j) (fun he => h (B.injective he))
    circle_vertices_covered := ?_
    circle_edges_unused := fun k => (X.spanning_circle_edges_disjoint k).symm
    no_inner_contact := fun i k hk => hMiss (B i) k hk
    top_contact := ?_
    outer_contacts := fun i k hk => hOuter (B i) k hk
    successor := ?_ }
  · obtain ⟨t,ht⟩ := hT
    exact ⟨P.branchAt t (hS.1 ht),t,ht,rfl⟩
  · intro k p hp
    change p ∈ (X.circleDisk k).closedDisk at hp
    rw [X.circleClosed] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    exact (X.preserves_open x).mpr (hStrict k hx)
  · intro i
    change X.disk.drawing.vertexPoint (Q (B i)).start ∈ D.disk.boundary
    rw [hQs]
    exact (L (B i)).leg.start_boundary
  · intro i
    change X.disk.drawing.vertexPoint (Q (B i)).finish ∈ D.disk.boundary
    rw [hQf]
    exact (L (B i)).leg.finish_boundary
  · intro i p hp
    change p ∈ X.disk.drawing.pathInterior (Q (B i)) at hp
    rw [hQint] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    rw [(L (B i)).leg.interior_exact] at hx
    exact (X.preserves_open x).mpr hx.2
  · intro k v hv
    obtain ⟨i,hi⟩ := hCover k v hv
    exact ⟨B.symm i,by rwa [B.apply_symm_apply]⟩
  · intro i
    change (q (B i) (level (B i))).ncard = 1
    rw [hCard]
    obtain ⟨x,hx⟩ := hTop (B i)
    rw [hx,ncard_singleton]
  · intro i hi
    obtain ⟨j,hneq,hSide,k,hk,hHit⟩ := hSuccessor (B i) hi
    refine ⟨B.symm j,fun he => hneq (by rw [← he,B.apply_symm_apply]),?_,k,hk,?_⟩
    · rwa [B.apply_symm_apply]
    · simpa only [B.apply_symm_apply,q] using hHit

#print axioms dryWell_of_actual_cropped_convex
end
end Q23.Repair
