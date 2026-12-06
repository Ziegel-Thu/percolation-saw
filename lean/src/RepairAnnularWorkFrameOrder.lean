import RepairAnnularWorkFrameOrderCharts
import RepairAnnularWorkFrameHorizontalArcsSpec

open Set
namespace Q23.Repair.CombingSwitch
open AnnularSlit
section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s) (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)

private theorem mono_extend_succ {m : ℕ} {α : Type*} [Preorder α] (f : Fin (m+1) → α)
    (first : ∀ i : Fin m, f 0 < f i.succ)
    (tail : StrictMono (fun i : Fin m => f i.succ)) : StrictMono f := by
  intro i j h
  refine Fin.cases ?_ (fun i' => ?_) i h
  · intro h
    refine Fin.cases ?_ (fun j' => ?_) j h
    · exact fun h => (lt_irrefl _ h).elim
    · exact fun _ => first j'
  · intro h
    refine Fin.cases ?_ (fun j' => ?_) j h
    · exact fun h => (Fin.not_lt_zero _ h).elim
    · exact fun h => tail (Fin.succ_lt_succ_iff.mp h)

private structure OrientedWorkRow {m : ℕ} (e : Fin (m+1) ↪ Fin s) (j : Fin a) where
  row : GraphCycle G
  pos : Fin s → Fin row.length
  vertices : row.vertexSet = (R.circle j).cycle.vertexSet
  edges : row.edgeSet = (R.circle j).cycle.edgeSet
  points : ∀ t, row.vertex (pos t) = (R.rail t).vertex (R.gridContact (j,t)).lo
  mono : StrictMono (fun i => pos (e i))

private theorem oriented_work_row {m : ℕ} [NeZero m] (e : Fin (m+1) ↪ Fin s)
    (j : Fin a) (hj : 0 < j.val)
    (outer : StrictMono (fun i => workChartPos R (e 0) R.workOuterRow (e i))) :
    Nonempty (OrientedWorkRow R e j) := by
  let O := workChart R (e 0) j
  let pos := workChartPos R (e 0) j
  letI : NeZero O.length := ⟨by have := O.length_ge_two; omega⟩
  have ne0 (i : Fin m) : e i.succ ≠ e 0 := fun he => Fin.succ_ne_zero i (e.injective he)
  have ppos (i : Fin m) : 0 < (pos (e i.succ)).val :=
    workChartPos_positive _ _ _ (ne0 i)
  have p0 : pos (e 0) = 0 := workChartPos_zero _ _ _
  have first (i : Fin m) : pos (e 0) < pos (e i.succ) := by
    rw [p0]
    exact ppos i
  rcases work_inner_positive_order R e j hj outer with hm | ha
  · exact ⟨⟨O,pos,workChart_vertices R _ _,workChart_edges R _ _,workChartPos_spec R _ _,
      mono_extend_succ _ first hm⟩⟩
  · let p (t : Fin s) : Fin (reverseCircle O).length := reflectCol (pos t)
    have pfirst (i : Fin m) : p (e 0) < p (e i.succ) := by
      change reflectCol (pos (e 0)) < reflectCol (pos (e i.succ))
      rw [p0,reflectCol_zero]
      exact reflectCol_positive _ (ppos i)
    have ptail : StrictMono (fun i : Fin m => p (e i.succ)) := by
      intro i k hik
      exact reflectCol_antitone_positive (ppos k) (ha hik)
    refine ⟨⟨reverseCircle O,p,?_,?_,?_,mono_extend_succ _ pfirst ptail⟩⟩
    · exact (reverseCircle_vertexSet O).trans (workChart_vertices R _ _)
    · exact (reverseCircle_edgeSet O).trans (workChart_edges R _ _)
    · intro t
      change O.vertex (reflectCol (reflectCol (pos t))) = _
      rw [reflectCol_involutive]
      exact workChartPos_spec R _ _ _

/-- A single ordered triple of consecutive used rails works on all four
actual rows. Sorting refers to physical contact representatives. -/
theorem actual_work_horizontal_order (selected : Finset (Fin s)) (ht : 3 ≤ selected.card) :
    Nonempty (WorkHorizontalOrder R b hroom selected) := by
  classical
  let m := selected.card - 1
  have hm : selected.card = m+1 := by dsimp [m]; omega
  letI : NeZero m := ⟨by dsimp [m]; omega⟩
  obtain ⟨sort,hsort⟩ := work_outer_sorted_used R selected m hm
  let all : Fin (m+1) ↪ Fin s := sort.toEmbedding.trans (Function.Embedding.subtype _)
  let ix : Fin 3 ↪ Fin (m+1) := ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,
    fun i k h => Fin.ext (congrArg (fun x : Fin (m+1) => x.val) h)⟩
  let ch := ix.trans all
  have rowpos (r : Fin 4) : 0 < (rowIndex a b hroom r).val := by
    fin_cases r <;> simp [rowIndex] <;> omega
  let O (r : Fin 4) := Classical.choice
    (oriented_work_row R all (rowIndex a b hroom r) (rowpos r) hsort)
  refine ⟨{
    chosen := ch
    used := fun i => (sort (ix i)).property
    row := fun r => (O r).row
    row_v := fun r => (O r).vertices
    row_e := fun r => (O r).edges
    pos := fun r => (O r).pos
    pos_contact := ?_
    pos_forward := ?_
    pos_no_other := ?_ }⟩
  · intro r t
    rw [(O r).points t]
    let K := R.gridContact (rowIndex a b hroom r,t)
    change (R.rail t).vertex K.lo ∈ K.arc.path.vertexSet
    rw [← K.arc.starts]
    exact ⟨0,rfl⟩
  · intro r c
    exact (O r).mono (show ix c.castSucc < ix c.succ by
      change c.val < c.val+1
      omega)
  · intro r c t htsel h₀ h₁ h
    let j := sort.symm ⟨t,htsel⟩
    have eq : all j = t := congrArg Subtype.val (sort.apply_symm_apply ⟨t,htsel⟩)
    have hi : ix c.castSucc < j := by
      by_contra! hn
      have bad := (O r).mono.monotone hn
      change (O r).pos (all j) ≤ (O r).pos (ch c.castSucc) at bad
      rw [eq] at bad
      exact (not_lt_of_ge bad) h.1
    have hj : j < ix c.succ := by
      by_contra! hn
      have bad := (O r).mono.monotone hn
      change (O r).pos (ch c.succ) ≤ (O r).pos (all j) at bad
      rw [eq] at bad
      exact (not_lt_of_ge bad) h.2
    change c.val < j.val at hi
    change j.val < c.val+1 at hj
    omega

end
end Q23.Repair.CombingSwitch
#print axioms Q23.Repair.CombingSwitch.actual_work_horizontal_order
