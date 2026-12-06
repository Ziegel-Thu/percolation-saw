import RepairCombedDiskRow
import RepairRailOrderedContacts
import RepairPositiveRiverStrictRouting

open Set
namespace Q23.Repair

/-- A native rail crossing including exactly one step on either side of its
entire closed contact interval. The first and last vertices are off the row. -/
structure CombedNativeRailContact {a q : ℕ} (B : PhysicalBand a q) (i : Fin a) (j : Fin q) where
  m : ℕ
  two_le : 2 ≤ m
  vertex : Fin (m+1) → Vertex
  vertex_injective : Function.Injective vertex
  adjacent : ∀ k : Fin m, latticeAdj (vertex k.castSucc) (vertex k.succ)
  bonds : ∀ k : Fin m, ∃ f ∈ (B.railData.rail j).edgeSet,
    B.edge f = edgeOfAdjacent (vertex k.castSucc) (vertex k.succ) (adjacent k)
  middle_on : ∀ k, 0 < k.val → k.val < m →
    endpointVertexPoint (vertex k) ∈ (B.endpointCircle i).disk.boundary
  opposite : endpointOppositeSides (B.endpointCircle i).disk
    (endpointVertexPoint (vertex 0)) (endpointVertexPoint (vertex (Fin.last m)))
  whole : {p | (∃ k : Fin (m+1), 0 < k.val ∧ k.val < m ∧ p = endpointVertexPoint (vertex k)) ∨
      (∃ k : Fin m, 0 < k.val ∧ k.val+1 < m ∧ p ∈
        segment ℝ (endpointVertexPoint (vertex k.castSucc)) (endpointVertexPoint (vertex k.succ)))} =
      (B.endpointCircle i).disk.boundary ∩ B.annulus.drawing.pathImage (B.railData.rail j)

end Q23.Repair

namespace Q23.Repair

private theorem native_rail_step {a q : ℕ} (B : PhysicalBand a q) (j : Fin q)
    (k : Fin (B.railData.rail j).length) :
    latticeAdj (B.vertex ((B.railData.rail j).vertex k.castSucc))
      (B.vertex ((B.railData.rail j).vertex k.succ)) := by
  rcases (B.railData.rail j).incidence k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [← h₁,← h₂]
    exact B.adjacent _
  · rw [← h₁,← h₂]
    have h := B.adjacent ((B.railData.rail j).edge k)
    let u := B.vertex (B.graph.src ((B.railData.rail j).edge k))
    let v := B.vertex (B.graph.dst ((B.railData.rail j).edge k))
    change latticeAdj v u
    change latticeAdj u v at h
    unfold latticeAdj at h ⊢
    rw [← Int.natAbs_neg (v.1-u.1),← Int.natAbs_neg (v.2-u.2),neg_sub,neg_sub]
    exact h

private theorem native_rail_bond {a q : ℕ} (B : PhysicalBand a q) (j : Fin q)
    (k : Fin (B.railData.rail j).length) :
    B.edge ((B.railData.rail j).edge k) =
      edgeOfAdjacent _ _ (native_rail_step B j k) := by
  apply Subtype.ext
  change s(B.vertex (B.graph.src _),B.vertex (B.graph.dst _)) = s(_, _)
  rcases (B.railData.rail j).incidence k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂, Sym2.eq_swap]

private theorem native_rail_segment {a q : ℕ} (B : PhysicalBand a q) (j : Fin q)
    (k : Fin (B.railData.rail j).length) :
    B.annulus.drawing.edgeImage ((B.railData.rail j).edge k) =
      segment ℝ (endpointVertexPoint (B.vertex ((B.railData.rail j).vertex k.castSucc)))
        (endpointVertexPoint (B.vertex ((B.railData.rail j).vertex k.succ))) := by
  rw [B.edgeImage_eq]
  rcases (B.railData.rail j).incidence k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]; rfl
  · rw [h₁,h₂,segment_symm]; rfl

/-- Exact whole contact with a native row, expressed by the smallest and
largest indices of vertex contact. In particular this includes every
segment of a nontrivial connected overlap. -/
def CombedNativeSectionLaw : Prop :=
  ∀ {a q : ℕ} (B : PhysicalBand a q) (i : Fin a) (j : Fin q)
    (l r : Fin ((B.railData.rail j).length+1)),
    (∀ k, (B.railData.rail j).vertex k ∈ (B.railData.circle i).cycle.vertexSet ↔
      l.val ≤ k.val ∧ k.val ≤ r.val) →
    {p | (∃ k : Fin ((B.railData.rail j).length+1), l.val ≤ k.val ∧ k.val ≤ r.val ∧
        p = B.annulus.drawing.vertexPoint ((B.railData.rail j).vertex k)) ∨
      (∃ k : Fin (B.railData.rail j).length, l.val ≤ k.val ∧ k.val < r.val ∧
        p ∈ B.annulus.drawing.edgeImage ((B.railData.rail j).edge k))} =
      (B.endpointCircle i).disk.boundary ∩ B.annulus.drawing.pathImage (B.railData.rail j)

theorem native_row_contact_of_section (sectionLaw : CombedNativeSectionLaw)
    {a q : ℕ} (B : PhysicalBand a q) (i : Fin a) (hiO : 0 < i.val) (hiI : i.val+1 < a)
    (j : Fin q) : Nonempty (CombedNativeRailContact B i j) := by
  classical
  let R := B.railData.toWeakRailedAnnulus
  let J := R.circle i
  let P := R.rail j
  let d := B.annulus.drawing
  let C := Finset.univ.filter (fun k : Fin (P.length+1) => P.vertex k ∈ J.cycle.vertexSet)
  obtain ⟨positions,hpos,hs⟩ := R.circles_met_in_order j
  have hC : C.Nonempty := ⟨positions i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos i⟩⟩
  let l := C.min' hC
  let r := C.max' hC
  have hl : P.vertex l ∈ J.cycle.vertexSet := (Finset.mem_filter.mp (C.min'_mem hC)).2
  have hr : P.vertex r ∈ J.cycle.vertexSet := (Finset.mem_filter.mp (C.max'_mem hC)).2
  have hlr : l.val ≤ r.val := C.min'_le r (C.max'_mem hC)
  have hiff (k : Fin (P.length+1)) :
      P.vertex k ∈ J.cycle.vertexSet ↔ l.val ≤ k.val ∧ k.val ≤ r.val := by
    constructor
    · intro hk
      have hk' : k ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      exact ⟨C.min'_le k hk', C.le_max' k hk'⟩
    · rintro ⟨hk,hk'⟩
      exact R.contact_indices_convex i j l r k hk hk' hl hr
  let O : Fin a := ⟨0,by omega⟩
  let I : Fin a := ⟨a-1,by omega⟩
  have hiOl : O.val < i.val := hiO
  have hiIr : i.val < I.val := by change i.val < a-1; omega
  have hl0 := R.contact_indices_lt O i hiOl j (positions O) l (hpos O) hl
  have hrl := R.contact_indices_lt i I hiIr j r (positions I) hr (hpos I)
  have hL : 0 < l.val := by omega
  have hR : r.val < P.length := by have h : (positions I).val < P.length + 1 := (positions I).isLt; omega
  let lo := l.val-1
  let m := r.val+1-lo
  have hm : 2 ≤ m := by dsimp [m,lo]; omega
  let f (k : Fin (m+1)) : Fin (P.length+1) :=
    ⟨lo+k.val,by have := k.isLt; dsimp [m] at *; omega⟩
  let g (k : Fin m) : Fin P.length :=
    ⟨lo+k.val,by have := k.isLt; dsimp [m] at *; omega⟩
  let f' (k : Fin (m+1)) := B.vertex (P.vertex (f k))
  have hgeo (k : Fin (P.length+1)) : d.vertexPoint (P.vertex k) =
      endpointVertexPoint (B.vertex (P.vertex k)) := B.vertexPoint_eq _
  have hep : d.vertexPoint (P.vertex (f 0)) ∉ J.disk.closedDisk := by
    have hp : (positions O).val ≤ (f 0).val := by change (positions O).val ≤ lo+0; dsimp [lo]; omega
    have hx : ∀ k : Fin (P.length+1), (positions O).val ≤ k.val → k.val ≤ (f 0).val →
        P.vertex k ∉ J.cycle.vertexSet := by
      intro k _ hk hv
      have hh := (hiff k).mp hv
      change k.val ≤ lo+0 at hk
      dsimp [lo] at hk
      omega
    have hOut := (R.prefix_before_circle O i hiOl j (positions O) (hpos O)).1 (positions O) le_rfl
    rcases J.path_interval_one_side P (positions O) (f 0) hx
        (fun k _ _ => R.rail_edges_local j ⟨k,rfl⟩) with ha|ha
    · exact (hOut (combing_openDisk_subset_closedDisk _ (ha.1 _ le_rfl hp))).elim
    · exact ha.1 _ hp le_rfl
  have hei : d.vertexPoint (P.vertex (f (Fin.last m))) ∈ J.disk.openDisk := by
    have hfm : (f (Fin.last m)).val = r.val+1 := by change lo+m = r.val+1; dsimp [m]; omega
    have hp : (f (Fin.last m)).val ≤ (positions I).val := by omega
    have hx : ∀ k : Fin (P.length+1), (f (Fin.last m)).val ≤ k.val → k.val ≤ (positions I).val →
        P.vertex k ∉ J.cycle.vertexSet := by
      intro k hk _ hv
      have hh := (hiff k).mp hv
      omega
    have hIn := (R.suffix_after_circle i I hiIr j (positions I) (hpos I)).1 (positions I) le_rfl
    rcases J.path_interval_one_side P (f (Fin.last m)) (positions I) hx
        (fun k _ _ => R.rail_edges_local j ⟨k,rfl⟩) with ha|ha
    · exact ha.1 _ le_rfl hp
    · exact (ha.1 _ hp le_rfl (combing_openDisk_subset_closedDisk _ hIn)).elim
  refine ⟨{
    m := m
    two_le := hm
    vertex := f'
    vertex_injective := ?_
    adjacent := fun k => native_rail_step B j (g k)
    bonds := ?_
    middle_on := ?_
    opposite := ?_
    whole := ?_ }⟩
  · intro k t ht
    exact Fin.ext (by have he := congrArg Fin.val (P.vertex_injective (B.vertex_injective ht))
                      change lo+k.val = lo+t.val at he
                      omega)
  · intro k
    exact ⟨P.edge (g k),⟨g k,rfl⟩,native_rail_bond B j (g k)⟩
  · intro k hk ht
    change endpointVertexPoint (B.vertex (P.vertex (f k))) ∈ J.disk.boundary
    rw [← hgeo]
    apply (J.mem_boundary_iff_vertex _).mpr
    apply (hiff (f k)).mpr
    change l.val ≤ lo+k.val ∧ lo+k.val ≤ r.val
    dsimp [m,lo] at *
    omega
  · change endpointOppositeSides J.disk _ _
    exact Or.inr ⟨(hgeo _ ▸ hei), (hgeo _ ▸ hep)⟩
  · rw [← sectionLaw B i j l r hiff]
    ext p
    change ((∃ k : Fin (m+1), _ ∧ _ ∧ p = endpointVertexPoint (f' k)) ∨
      (∃ k : Fin m, _ ∧ _ ∧ p ∈ segment ℝ (endpointVertexPoint (f' k.castSucc))
        (endpointVertexPoint (f' k.succ)))) ↔ _
    constructor
    · rintro (⟨k,hk,ht,rfl⟩|⟨k,hk,ht,hs⟩)
      · exact Or.inl ⟨f k,by change l.val ≤ lo+k.val; dsimp [lo]; omega,
          by change lo+k.val ≤ r.val; dsimp [m,lo] at *; omega,(hgeo _).symm⟩
      · refine Or.inr ⟨g k,by change l.val ≤ lo+k.val; dsimp [lo]; omega,
          by change lo+k.val < r.val; dsimp [m,lo] at *; omega,?_⟩
        rwa [native_rail_segment]
    · rintro (⟨k,hk,ht,rfl⟩|⟨k,hk,ht,hs⟩)
      · let k' : Fin (m+1) := ⟨k.val-lo,by dsimp [m]; omega⟩
        have he : f k' = k := Fin.ext (by change lo+(k.val-lo) = k.val; dsimp [lo]; omega)
        exact Or.inl ⟨k',by change 0 < k.val-lo; dsimp [lo]; omega,
          by change k.val-lo < m; dsimp [m]; omega,by dsimp [f']; rw [he,← hgeo]⟩
      · let k' : Fin m := ⟨k.val-lo,by dsimp [m]; omega⟩
        have he : g k' = k := Fin.ext (by change lo+(k.val-lo) = k.val; dsimp [lo]; omega)
        refine Or.inr ⟨k',by change 0 < k.val-lo; dsimp [lo]; omega,
          by change k.val-lo+1 < m; dsimp [m]; omega,?_⟩
        rw [← he, native_rail_segment] at hs
        exact hs

end Q23.Repair
#print axioms Q23.Repair.native_row_contact_of_section

namespace Q23.Repair

theorem combed_native_section_law : CombedNativeSectionLaw := by
  intro a q B i j l r hiff
  let R := B.railData.toWeakRailedAnnulus
  let d := B.annulus.drawing
  let J := R.circle i
  let P := R.rail j
  ext p
  change _ ↔ p ∈ J.disk.boundary ∩ d.pathImage P
  constructor
  · rintro (⟨k,hkl,hkr,rfl⟩|⟨k,hkl,hkr,hp⟩)
    · exact ⟨(J.mem_boundary_iff_vertex _).mpr ((hiff k).mpr ⟨hkl,hkr⟩),
        Or.inl ⟨_,⟨k,rfl⟩,rfl⟩⟩
    · have hl := R.rail_edges_local j ⟨k,rfl⟩
      have he := positiveRiver_contact_edge J P k hl
        ((hiff k.castSucc).mpr ⟨hkl,hkr.le⟩)
        ((hiff k.succ).mpr ⟨by change l.val ≤ k.val+1; omega,by change k.val+1 ≤ r.val; omega⟩)
        (R.circle_rail_connected i j).isPreconnected
      refine ⟨?_,Or.inr (mem_iUnion₂.mpr ⟨_,⟨k,rfl⟩,hp⟩)⟩
      rw [← J.image_eq_boundary]
      exact Or.inr (mem_iUnion₂.mpr ⟨_,he,hp⟩)
  · rintro ⟨hbp, hy⟩
    have hver (k : Fin (P.length+1)) (h : d.vertexPoint (P.vertex k) = p) :
        (∃ k : Fin (P.length+1), l.val ≤ k.val ∧ k.val ≤ r.val ∧
          p = d.vertexPoint (P.vertex k)) := by
      have H := (hiff k).mp ((J.mem_boundary_iff_vertex _).mp (h.symm ▸ hbp))
      exact ⟨k,H.1,H.2,h.symm⟩
    rcases hy with ⟨v,⟨k,rfl⟩,hv⟩ | hy
    · exact Or.inl (hver k hv)
    · obtain ⟨e,⟨k,rfl⟩,hE⟩ := mem_iUnion₂.mp hy
      by_cases hJ : P.edge k ∈ J.cycle.edgeSet
      · have hEJ : d.edgeImage (P.edge k) ⊆ J.disk.boundary := by
          intro x hx
          rw [← J.image_eq_boundary]
          exact Or.inr (mem_iUnion₂.mpr ⟨_,hJ,hx⟩)
        have hks : d.vertexPoint (P.vertex k.castSucc) ∈ J.disk.boundary := by
          apply hEJ
          rw [native_rail_segment, B.vertexPoint_eq]
          exact left_mem_segment _ _ _
        have hkt : d.vertexPoint (P.vertex k.succ) ∈ J.disk.boundary := by
          apply hEJ
          rw [native_rail_segment, B.vertexPoint_eq]
          exact right_mem_segment _ _ _
        have hL := (hiff k.castSucc).mp ((J.mem_boundary_iff_vertex _).mp hks)
        have hR := (hiff k.succ).mp ((J.mem_boundary_iff_vertex _).mp hkt)
        exact Or.inr ⟨k,hL.1,by have hh := hR.2; change k.val+1 ≤ r.val at hh; omega,hE⟩
      · obtain ⟨hl,t,ht⟩ := mem_iUnion.mp hE
        have htime : t = intervalZero ∨ t = intervalOne := by
          by_contra hnone
          exact Set.disjoint_left.mp (J.edge_open_avoids_boundary _ hl hJ)
            ⟨t,⟨(not_or.mp hnone).1,(not_or.mp hnone).2⟩,ht⟩ hbp
        apply Or.inl
        rcases P.incidence k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases htime with t0|t1
        · apply hver k.castSucc; rwa [t0,d.arc_start,h₁] at ht
        · apply hver k.succ; rwa [t1,d.arc_end,h₂] at ht
        · apply hver k.succ; rwa [t0,d.arc_start,h₁] at ht
        · apply hver k.castSucc; rwa [t1,d.arc_end,h₂] at ht

theorem PhysicalBand.native_row_contact {a q : ℕ} (B : PhysicalBand a q)
    (i : Fin a) (hiO : 0 < i.val) (hiI : i.val+1 < a) (j : Fin q) :
    Nonempty (CombedNativeRailContact B i j) :=
  native_row_contact_of_section combed_native_section_law B i hiO hiI j

end Q23.Repair
#print axioms Q23.Repair.PhysicalBand.native_row_contact

#print axioms Q23.Repair.combed_native_section_law
