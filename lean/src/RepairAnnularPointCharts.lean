import RepairAnnularActualOrder
import Mathlib.Data.Finset.Sort

open Set
namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph} {n : ℕ} {D : LocalAnnulusEmbedding G}
variable {R : WeakRailedAnnulus D (2*n+2) (2*n+2)}
variable (H : AnnularPointContact R)

private noncomputable def rawIndex (r t : Fin (2*n+2)) : Fin (R.circle r).cycle.length :=
  Classical.choose (R.pointPositions_mem r t)

private theorem rawIndex_spec (r t : Fin (2*n+2)) :
    (R.circle r).cycle.vertex (rawIndex r t) = (R.rail t).vertex (R.pointPositions t r) :=
  Classical.choose_spec (R.pointPositions_mem r t)

private theorem rawIndex_inj (r : Fin (2*n+2)) : Function.Injective (rawIndex (R := R) r) := by
  intro t u h
  by_contra hne
  have he := (rawIndex_spec r t).symm.trans ((congrArg (R.circle r).cycle.vertex h).trans (rawIndex_spec r u))
  exact Set.disjoint_left.mp (R.rails_disjoint t u hne)
    (show (R.rail t).vertex (R.pointPositions t r) ∈ (R.rail t).vertexSet from ⟨_,rfl⟩)
    (show (R.rail t).vertex (R.pointPositions t r) ∈ (R.rail u).vertexSet from ⟨_,he.symm⟩)

local instance (r : Fin (2*n+2)) : NeZero (R.circle r).cycle.length :=
  ⟨by have := (R.circle r).cycle.length_ge_two; omega⟩

/-- Rotate each actual row to the selected rail without changing its
physical support, and retain the orientation of the original row. -/
noncomputable def pointChart (anchor r : Fin (2*n+2)) : GraphCycle G :=
  rotateCircle (R.circle r).cycle (rawIndex r anchor)

noncomputable def pointChartIndex (anchor r t : Fin (2*n+2)) : Fin (pointChart (R := R) anchor r).length :=
  rawIndex r t - rawIndex r anchor

local instance (anchor r : Fin (2*n+2)) : NeZero (pointChart (R := R) anchor r).length :=
  ⟨by have := (pointChart (R := R) anchor r).length_ge_two; omega⟩

theorem pointChart_index_spec (anchor r t : Fin (2*n+2)) :
    (pointChart (R := R) anchor r).vertex (pointChartIndex (R := R) anchor r t) = (R.rail t).vertex (R.pointPositions t r) := by
  change (R.circle r).cycle.vertex (rawIndex r anchor+(rawIndex r t-rawIndex r anchor)) = _
  simpa using rawIndex_spec (R := R) r t

theorem pointChart_index_zero (anchor r : Fin (2*n+2)) :
    pointChartIndex (R := R) anchor r anchor = 0 := by
  change rawIndex r anchor - rawIndex r anchor = (0 : Fin (R.circle r).cycle.length)
  simp

theorem pointChart_index_inj (anchor r : Fin (2*n+2)) :
    Function.Injective (pointChartIndex (R := R) anchor r) := by
  intro t u h
  exact rawIndex_inj r (sub_left_injective h)

include H in
/-- Arbitrarily label rails once in the actual increasing order on the
anchor-normalized outer row. Every nested row's actual cyclic indexing
then preserves this order or reverses it. The conclusion is by topology,
not an assumption on the other rows. -/
theorem actual_point_chart_order (e : Fin (2*n+2) ≃ Fin (2*n+2))
    (outer : StrictMono (pointChartIndex (R := R) (e 0) 0 ∘ e)) :
    ∀ r : Fin (2*n+2),
      StrictMono (pointChartIndex (R := R) (e 0) r ∘ e) ∨
        StrictAnti (fun i : Fin (2*n+1) => pointChartIndex (R := R) (e 0) r (e i.succ)) := by
  intro r
  by_cases hr : r = 0
  · exact Or.inl (hr.symm ▸ outer)
  let f := fun i : Fin (2*n+1) => pointChartIndex (R := R) (e 0) 0 (e i.succ)
  let g := fun i : Fin (2*n+1) => pointChartIndex (R := R) (e 0) r (e i.succ)
  have hf : StrictMono f := fun i j h => outer (Fin.succ_lt_succ_iff.mpr h)
  have hg : Function.Injective g := (pointChart_index_inj (e 0) r).comp (e.injective.comp (Fin.succ_injective _))
  have nzero (i : Fin (2*n+1)) : e i.succ ≠ e 0 := fun h =>
    Fin.succ_ne_zero i (e.injective h)
  have pos (s : Fin (2*n+2)) (i : Fin (2*n+1)) :
      pointChartIndex (R := R) (e 0) s (e 0) < pointChartIndex (R := R) (e 0) s (e i.succ) := by
    rw [pointChart_index_zero]
    exact Fin.pos_iff_ne_zero.mpr (fun h => nzero i
      (pointChart_index_inj _ _ (h.trans (pointChart_index_zero _ _).symm)))
  have actual (i j k : Fin (2*n+1)) (hij : f i < f j) (hjk : f j < f k) :
      contactBetween (g i) (g j) (g k) := by
    have ijn : i ≠ j := fun h => hij.ne (congrArg f h)
    have jkn : j ≠ k := fun h => hjk.ne (congrArg f h)
    have ikn : i ≠ k := fun h => (hij.trans hjk).ne (congrArg f h)
    have diff {a b : Fin (2*n+1)} (h : a ≠ b) : e a.succ ≠ e b.succ :=
      fun he => h (Fin.succ_injective _ (e.injective he))
    have s (t : Fin (2*n+2)) :
        (pointChart (R := R) (e 0) 0).vertex (pointChartIndex (e 0) 0 t) = (R.rail t).start := by
      rw [pointChart_index_spec]
      exact congrArg (R.rail t).vertex (AnnularPointContact.outer_position R H t)
    have t (u : Fin (2*n+2)) :
        (pointChart (R := R) (e 0) r).vertex (pointChartIndex (e 0) r u) = (H.prefix r u).path.finish :=
      (pointChart_index_spec _ _ _).trans (H.prefix r u).finishes.symm
    exact actual_anchored_quartet_order H r (e 0) (e j.succ) (e i.succ) (e k.succ)
      (Fin.pos_iff_ne_zero.mpr hr) (nzero j).symm (diff ikn) (nzero i).symm (nzero k).symm
      (diff ijn.symm) (diff jkn)
      (pointChart (e 0) 0) (pointChart (e 0) r)
      (rotateCircle_vertexSet _ _) (rotateCircle_edgeSet _ _)
      (rotateCircle_vertexSet _ _) (rotateCircle_edgeSet _ _)
      (pointChartIndex (e 0) 0 (e 0)) (f j) (f i) (f k)
      (pointChartIndex (e 0) r (e 0)) (g j) (g i) (g k)
      (congrArg Fin.val (pointChart_index_zero _ _)) (pos 0 i) hij hjk
      (congrArg Fin.val (pointChart_index_zero _ _)) (pos r j) (pos r i) (pos r k)
      (hg.ne ijn.symm) (hg.ne jkn) (hg.ne ikn)
      (s (e 0)) (s (e j.succ)) (s (e i.succ)) (s (e k.succ))
      (t (e 0)) (t (e j.succ)) (t (e i.succ)) (t (e k.succ))
  rcases contact_order_of_betweenness f g hf hg
      (fun x y z h => h.elim (fun h => actual x y z h.1 h.2)
        (fun h => Or.symm (actual z y x h.1 h.2))) with hm | ha
  · left
    intro i j hij
    refine Fin.cases ?_ (fun i' => ?_) i hij
    · intro hij
      refine Fin.cases ?_ (fun j' => ?_) j hij
      · exact fun h => (lt_irrefl _ h).elim
      · exact fun _ => pos r j'
    · intro hij
      refine Fin.cases ?_ (fun j' => ?_) j hij
      · exact fun h => (Fin.not_lt_zero _ h).elim
      · exact fun h => hm (Fin.succ_lt_succ_iff.mp h)
  · exact Or.inr ha

/-- Obtain the canonical outer rail order by sorting the actual vertex
indices, and normalize the anchor to its first label. -/
theorem exists_outer_sorted_rails :
    ∃ e : Fin (2*n+2) ≃ Fin (2*n+2),
      StrictMono (pointChartIndex (R := R) (e 0) 0 ∘ e) := by
  classical
  let f := rawIndex (R := R) 0
  let S := Finset.univ.image f
  have hc : S.card = 2*n+2 := by
    rw [show S = Finset.univ.image f from rfl,Finset.card_image_of_injective _ (rawIndex_inj _)]
    simp
  let F : Fin (2*n+2) → S := fun t => ⟨f t,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · exact fun _ _ h => rawIndex_inj _ (congrArg Subtype.val h)
    · intro x
      obtain ⟨t,_,ht⟩ := Finset.mem_image.mp x.property
      exact ⟨t,Subtype.ext ht⟩
  let E := Equiv.ofBijective F hF
  let e := (S.orderIsoOfFin hc).toEquiv.trans E.symm
  have he : StrictMono (f ∘ e) := by
    have eq (i : Fin (2*n+2)) : f (e i) = S.orderEmbOfFin hc i := by
      change (E (E.symm (S.orderIsoOfFin hc i))).val = _
      rw [E.apply_symm_apply,Finset.coe_orderIsoOfFin_apply]
    intro i j hij
    change f (e i) < f (e j)
    rw [eq i,eq j]
    exact (S.orderEmbOfFin hc).strictMono hij
  refine ⟨e,?_⟩
  intro i j hij
  have hi : f (e 0) ≤ f (e i) := he.monotone (Fin.zero_le i)
  have hj : f (e 0) ≤ f (e j) := he.monotone (Fin.zero_le j)
  change ((f (e i)-f (e 0)).val : ℕ) < (f (e j)-f (e 0)).val
  rw [Fin.sub_val_of_le hi,Fin.sub_val_of_le hj]
  exact Nat.sub_lt_sub_right hi (he hij)

#print axioms exists_outer_sorted_rails
#print axioms actual_point_chart_order
end Q23.Repair.AnnularSlit
