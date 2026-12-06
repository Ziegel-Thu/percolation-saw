import RepairAnnularWorkFrameOrderQuartet
import RepairAnnularReflection
import Mathlib.Data.Finset.Sort

open Set
namespace Q23.Repair.AnnularSlit
section
variable {G : FiniteMultigraph} {D : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus D a s)

noncomputable def workIndex (r : Fin a) (t : Fin s) : Fin (R.circle r).cycle.length :=
  Classical.choose (R.gridContact (r,t)).lo_row

private theorem workIndex_spec (r : Fin a) (t : Fin s) :
    (R.circle r).cycle.vertex (workIndex R r t) = (R.rail t).vertex (R.gridContact (r,t)).lo :=
  Classical.choose_spec (R.gridContact (r,t)).lo_row

theorem workIndex_injective (r : Fin a) : Function.Injective (workIndex R r) := by
  intro t u he
  by_contra hn
  have hpts := (workIndex_spec R r t).symm.trans
    ((congrArg (R.circle r).cycle.vertex he).trans (workIndex_spec R r u))
  exact Set.disjoint_left.mp (R.rails_disjoint t u hn) ⟨_,rfl⟩ ⟨_,hpts.symm⟩

private theorem workIndex_outer_spec (t : Fin s) :
    (R.circle R.workOuterRow).cycle.vertex (workIndex R R.workOuterRow t) = (R.rail t).start := by
  rw [workIndex_spec]
  let v := (R.rail t).vertex (R.gridContact (R.workOuterRow,t)).lo
  have hpt : D.drawing.vertexPoint v ∈ D.drawing.cycleImage (R.circle R.workOuterRow).cycle ∩
      D.drawing.pathImage (R.rail t) :=
    ⟨Or.inl ⟨v,(R.gridContact (R.workOuterRow,t)).lo_row,rfl⟩,Or.inl ⟨v,⟨_,rfl⟩,rfl⟩⟩
  rw [R.outer_contact_endpoint R.workOuterRow t rfl] at hpt
  exact D.drawing.vertex_injective hpt

local instance (r : Fin a) : NeZero (R.circle r).cycle.length :=
  ⟨by have := (R.circle r).cycle.length_ge_two; omega⟩

noncomputable def workChart (anchor : Fin s) (r : Fin a) : GraphCycle G :=
  rotateCircle (R.circle r).cycle (workIndex R r anchor)

noncomputable def workChartPos (anchor : Fin s) (r : Fin a) (t : Fin s) :
    Fin (workChart R anchor r).length :=
  workIndex R r t - workIndex R r anchor

local instance (anchor : Fin s) (r : Fin a) : NeZero (workChart R anchor r).length :=
  ⟨by have := (workChart R anchor r).length_ge_two; omega⟩

theorem workChartPos_spec (anchor : Fin s) (r : Fin a) (t : Fin s) :
    (workChart R anchor r).vertex (workChartPos R anchor r t) =
      (R.rail t).vertex (R.gridContact (r,t)).lo := by
  change (R.circle r).cycle.vertex
    (workIndex R r anchor+(workIndex R r t-workIndex R r anchor)) = _
  simpa using workIndex_spec R r t

theorem workChartPos_zero (anchor : Fin s) (r : Fin a) :
    workChartPos R anchor r anchor = 0 := by
  change workIndex R r anchor - workIndex R r anchor = (0 : Fin (R.circle r).cycle.length)
  simp

theorem workChartPos_inj (anchor : Fin s) (r : Fin a) :
    Function.Injective (workChartPos R anchor r) := by
  intro t u h
  exact workIndex_injective R r (sub_left_injective h)

theorem workChart_vertices (anchor : Fin s) (r : Fin a) :
    (workChart R anchor r).vertexSet = (R.circle r).cycle.vertexSet :=
  rotateCircle_vertexSet _ _

theorem workChart_edges (anchor : Fin s) (r : Fin a) :
    (workChart R anchor r).edgeSet = (R.circle r).cycle.edgeSet :=
  rotateCircle_edgeSet _ _

theorem workChartPos_positive (anchor : Fin s) (r : Fin a) {t : Fin s} (ht : t ≠ anchor) :
    0 < (workChartPos R anchor r t).val := by
  have h : workChartPos R anchor r t ≠ workChartPos R anchor r anchor :=
    fun e => ht (workChartPos_inj R anchor r e)
  rw [workChartPos_zero] at h
  exact Fin.pos_iff_ne_zero.mpr h

/-- Sort the actually used rails in the physical outer row, not by their
arbitrary Fin labels, and rotate that row at the first of this ordering. -/
theorem work_outer_sorted_used (S : Finset (Fin s)) (m : ℕ) (hm : S.card = m+1) :
    ∃ e : Fin (m+1) ≃ S,
      StrictMono (fun i => workChartPos R ((e 0).val) R.workOuterRow (e i).val) := by
  classical
  let f := workIndex R R.workOuterRow
  let Y := S.map ⟨f,workIndex_injective R R.workOuterRow⟩
  have hy : Y.card = m+1 := (Finset.card_map _).trans hm
  let F : S → Y := fun t => ⟨f t.val,Finset.mem_map.mpr ⟨t.val,t.property,rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      exact Subtype.ext (workIndex_injective R R.workOuterRow (congrArg Subtype.val h))
    · intro x
      obtain ⟨u,hu,hh⟩ := Finset.mem_map.mp x.property
      exact ⟨⟨u,hu⟩,Subtype.ext hh⟩
  let K := Equiv.ofBijective F hF
  let e := (Y.orderIsoOfFin hy).toEquiv.trans K.symm
  have he : StrictMono (fun i => f (e i).val) := by
    have eq (i : Fin (m+1)) : f (e i).val = Y.orderEmbOfFin hy i := by
      change (K (K.symm (Y.orderIsoOfFin hy i))).val = _
      rw [K.apply_symm_apply,Finset.coe_orderIsoOfFin_apply]
    intro i j hij
    change f (e i).val < f (e j).val
    rw [eq i,eq j]
    exact (Y.orderEmbOfFin hy).strictMono hij
  refine ⟨e,?_⟩
  intro i j hij
  have hi : f (e 0).val ≤ f (e i).val := he.monotone (Fin.zero_le i)
  have hj : f (e 0).val ≤ f (e j).val := he.monotone (Fin.zero_le j)
  change (f (e i).val-f (e 0).val).val < (f (e j).val-f (e 0).val).val
  rw [Fin.sub_val_of_le hi,Fin.sub_val_of_le hj]
  exact Nat.sub_lt_sub_right hi (he hij)

/-- The first-contact prefixes transport anchored quartet tests through
the actual planar annulus. The target row may be presented in either
orientation. There is no point-contact assumption on the full rails. -/
theorem work_inner_positive_order {m : ℕ} [NeZero m]
    (e : Fin (m+1) ↪ Fin s) (r : Fin a) (hr : 0 < r.val)
    (outer : StrictMono (fun i => workChartPos R (e 0) R.workOuterRow (e i))) :
    StrictMono (fun i : Fin m => workChartPos R (e 0) r (e i.succ)) ∨
      StrictAnti (fun i : Fin m => workChartPos R (e 0) r (e i.succ)) := by
  let f := fun i : Fin m => workChartPos R (e 0) R.workOuterRow (e i.succ)
  let g := fun i : Fin m => workChartPos R (e 0) r (e i.succ)
  have hf : StrictMono f := fun i j h => outer (Fin.succ_lt_succ_iff.mpr h)
  have hg : Function.Injective g :=
    (workChartPos_inj R (e 0) r).comp (e.injective.comp (Fin.succ_injective _))
  have np (i : Fin m) : e i.succ ≠ e 0 := fun h => Fin.succ_ne_zero i (e.injective h)
  have pos (u : Fin a) (i : Fin m) :
      workChartPos R (e 0) u (e 0) < workChartPos R (e 0) u (e i.succ) := by
    rw [workChartPos_zero]
    exact workChartPos_positive R (e 0) u (np i)
  have outerEnd (t : Fin s) :
      (workChart R (e 0) R.workOuterRow).vertex (workChartPos R (e 0) R.workOuterRow t) =
        (R.rail t).start :=
    (workChartPos_spec R (e 0) R.workOuterRow t).trans
      ((workIndex_spec R R.workOuterRow t).symm.trans (workIndex_outer_spec R t))
  have z (t : Fin s) :
      (workChart R (e 0) r).vertex (workChartPos R (e 0) r t) =
        (R.workFirstPrefix r t).path.finish :=
    (workChartPos_spec R (e 0) r t).trans (R.workFirstPrefix r t).finishes.symm
  have tests (i j k : Fin m) (hij : f i < f j) (hjk : f j < f k) :
      contactBetween (g i) (g j) (g k) := by
    have ijn : i ≠ j := fun h => hij.ne (congrArg f h)
    have jkn : j ≠ k := fun h => hjk.ne (congrArg f h)
    have ikn : i ≠ k := fun h => (hij.trans hjk).ne (congrArg f h)
    have diff {x y : Fin m} (hn : x ≠ y) : e x.succ ≠ e y.succ := fun he =>
      hn (Fin.succ_injective _ (e.injective he))
    exact work_anchored_quartet_order R r (e 0) (e j.succ) (e i.succ) (e k.succ)
      hr (np j).symm (diff ikn) (np i).symm (np k).symm (diff ijn.symm) (diff jkn)
      (workChart R (e 0) R.workOuterRow) (workChart R (e 0) r)
      (workChart_vertices R _ _) (workChart_edges R _ _)
      (workChart_vertices R _ _) (workChart_edges R _ _)
      (workChartPos R (e 0) R.workOuterRow (e 0)) (f j) (f i) (f k)
      (workChartPos R (e 0) r (e 0)) (g j) (g i) (g k)
      (congrArg Fin.val (workChartPos_zero R _ _)) (pos _ i) hij hjk
      (congrArg Fin.val (workChartPos_zero R _ _)) (pos r j) (pos r i) (pos r k)
      (hg.ne ijn.symm) (hg.ne jkn) (hg.ne ikn)
      (outerEnd (e 0)) (outerEnd (e j.succ)) (outerEnd (e i.succ)) (outerEnd (e k.succ))
      (z (e 0)) (z (e j.succ)) (z (e i.succ)) (z (e k.succ))
  exact contact_order_of_betweenness f g hf hg
    (fun x y z h => h.elim (fun h => tests x y z h.1 h.2)
      (fun h => Or.symm (tests z y x h.1 h.2)))

end
end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.work_outer_sorted_used
#print axioms Q23.Repair.AnnularSlit.work_inner_positive_order
