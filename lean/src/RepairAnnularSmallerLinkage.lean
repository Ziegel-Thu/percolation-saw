import RepairAnnularContractedWitness
import Mathlib.Data.Finset.Sort

open Set
namespace Q23.Repair.AnnularSlit
noncomputable section
variable {G : FiniteMultigraph} {m n : ℕ} {A : AnnularPointGrid G n}

private theorem dist_formula (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b = if a.val ≤ b.val then b.val-a.val else b.val+L-a.val := by
  unfold cycleForwardDistance
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i h
    rw [show b.val+L-a.val = b.val-a.val+L by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

/-- An increasing subsequence of a cycle preserves its cyclic comparisons
even when the chosen anchor is not the first element of the subsequence. -/
theorem cyclic_distance_order_subsequence {k l : ℕ} (f : Fin k ↪o Fin l) (a b c : Fin k) :
    cycleForwardDistance k a b < cycleForwardDistance k a c ↔
    cycleForwardDistance l (f a) (f b) < cycleForwardDistance l (f a) (f c) := by
  simp only [dist_formula]
  have h (x y : Fin k) : (f x).val ≤ (f y).val ↔ x.val ≤ y.val := f.le_iff_le
  have h' (x y : Fin k) : (f x).val < (f y).val ↔ x.val < y.val := f.lt_iff_lt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hfa := (f a).isLt
  have hfb := (f b).isLt
  have hfc := (f c).isLt
  by_cases hab : a.val ≤ b.val <;> by_cases hac : a.val ≤ c.val
  · have hb' := (h a b).mpr hab
    have hc' := (h a c).mpr hac
    simp only [if_pos hab,if_pos hac,if_pos hb',if_pos hc']
    have he := h' b c
    omega
  · have hb' := (h a b).mpr hab
    have hc' : ¬ (f a).val ≤ (f c).val := fun h'' => hac ((h a c).mp h'')
    simp only [if_pos hab,if_neg hac,if_pos hb',if_neg hc']
    omega
  · have hb' : ¬ (f a).val ≤ (f b).val := fun h'' => hab ((h a b).mp h'')
    have hc' := (h a c).mpr hac
    simp only [if_neg hab,if_pos hac,if_neg hb',if_pos hc']
    omega
  · have hb' : ¬ (f a).val ≤ (f b).val := fun h'' => hab ((h a b).mp h'')
    have hc' : ¬ (f a).val ≤ (f c).val := fun h'' => hac ((h a c).mp h'')
    simp only [if_neg hab,if_neg hac,if_neg hb',if_neg hc']
    have he := h' b c
    omega

private def rowSubsequence (hm : m ≤ n) (i : Fin (2*m+2)) : Fin (2*n+2) :=
  ⟨if i.val = 2*m+1 then 2*n+1 else i.val,by split_ifs <;> have := i.isLt <;> omega⟩

private theorem rowSubsequence_mono (hm : m ≤ n) : StrictMono (rowSubsequence hm) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hh : i.val < j.val := h
  change (if i.val = 2*m+1 then 2*n+1 else i.val) <
    (if j.val = 2*m+1 then 2*n+1 else j.val)
  split_ifs <;> omega

private theorem rowSubsequence_zero (hm : m ≤ n) : rowSubsequence hm 0 = 0 := by
  apply Fin.ext
  change (if 0 = 2*m+1 then 2*n+1 else 0) = 0
  rw [if_neg (by omega)]

private theorem rowSubsequence_last (hm : m ≤ n) :
    rowSubsequence hm (Fin.last (2*m+1)) = Fin.last (2*n+1) := by
  apply Fin.ext
  simp [rowSubsequence]

local instance (r : Fin (2*n+2)) : NeZero (A.row r).length :=
  ⟨by have := (A.row r).length_ge_two; omega⟩

private def subgrid (D : AnnularGridCoordinates A) (hm : m ≤ n)
    (f : Fin (2*m+2) ↪o Fin (2*n+2)) : AnnularPointGrid G m where
  row := fun r => rotateCircle (A.row (rowSubsequence hm r)) (D.rowIndex (rowSubsequence hm r) (f 0))
  rail := fun t => A.rail (f t)
  contact := fun r t => A.contact (rowSubsequence hm r) (f t)
  contact_exact := by
    intro r t
    rw [rotateCircle_vertexSet]
    exact A.contact_exact _ _
  contact_order := fun r q t h => A.contact_order _ _ _ (rowSubsequence_mono hm h)
  rows_disjoint := by
    intro r q h
    simp only [rotateCircle_vertexSet]
    exact A.rows_disjoint _ _ ((rowSubsequence_mono hm).injective.ne h)
  rails_disjoint := fun r q h => A.rails_disjoint _ _ (f.injective.ne h)

private def subgridCoords (D : AnnularGridCoordinates A) (hm : m ≤ n)
    (f : Fin (2*m+2) ↪o Fin (2*n+2)) : AnnularGridCoordinates (subgrid D hm f) where
  rowIndex := fun r t =>
    D.rowIndex (rowSubsequence hm r) (f t) - D.rowIndex (rowSubsequence hm r) (f 0)
  rowPoint := by
    intro r t
    change (A.row (rowSubsequence hm r)).vertex
      (D.rowIndex (rowSubsequence hm r) (f 0) +
        (D.rowIndex (rowSubsequence hm r) (f t)-D.rowIndex (rowSubsequence hm r) (f 0))) =
      A.point (rowSubsequence hm r) (f t)
    simpa using D.rowPoint (rowSubsequence hm r) (f t)
  rowZero := by
    intro r
    change (D.rowIndex (rowSubsequence hm r) (f 0) - D.rowIndex (rowSubsequence hm r) (f 0)).val = 0
    simp
  rowStrict := by
    intro r i j h
    let g := D.rowIndex (rowSubsequence hm r) ∘ f
    have hg : StrictMono g := (D.rowStrict _).comp f.strictMono
    change (g i-g 0).val < (g j-g 0).val
    have hi := hg.monotone (Fin.zero_le i)
    have hj := hg.monotone (Fin.zero_le j)
    rw [Fin.sub_val_of_le hi,Fin.sub_val_of_le hj]
    exact Nat.sub_lt_sub_right hi (hg h)
  railZero := by
    intro t
    change A.contact (rowSubsequence hm 0) (f t) = 0
    rw [rowSubsequence_zero]
    exact D.railZero _
  railLast := by
    intro t
    change A.contact (rowSubsequence hm (Fin.last (2*m+1))) (f t) = Fin.last (A.rail (f t)).length
    rw [rowSubsequence_last]
    exact D.railLast _

private theorem subgrid_support (D : AnnularGridCoordinates A) (hm : m ≤ n)
    (f : Fin (2*m+2) ↪o Fin (2*n+2)) : (subgrid D hm f).edgeSupport ⊆ A.edgeSupport := by
  intro e h
  rcases h with h | h
  · obtain ⟨r,hr⟩ := mem_iUnion.mp h
    exact Or.inl (mem_iUnion.mpr ⟨rowSubsequence hm r,by simpa [subgrid] using hr⟩)
  · obtain ⟨t,ht⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨f t,ht⟩)

/-- Any number of endpoints up to the grid capacity, without adding
dummy pairs: select subsets of rows and columns and keep physical edges. -/
theorem coherent_grid_smaller_prescribed_linkage (D : AnnularGridCoordinates A) (hm : m ≤ n)
    (x y : Fin (m+1) ↪ Fin (2*n+2))
    (hx : StrictMono (fun i : Fin m => cycleForwardDistance (2*n+2) (x 0) (x i.succ)))
    (hy : StrictMono (fun i : Fin m => cycleForwardDistance (2*n+2) (y 0) (y i.succ))) :
    ∃ P : Fin (m+1) → GraphPath G,
      (∀ i, (P i).start = (A.rail (x i)).start ∧ (P i).finish = (A.rail (y i)).finish ∧
        (P i).edgeSet ⊆ A.edgeSupport) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  classical
  let S := Finset.univ.map x ∪ Finset.univ.map y
  have hsize : S.card ≤ 2*m+2 := by
    have h := Finset.card_union_le (Finset.univ.map x) (Finset.univ.map y)
    simp at h
    exact h.trans (by omega)
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq
    (show S ⊆ Finset.univ from Finset.subset_univ _) hsize (by simp; omega)
  let e := T.orderIsoOfFin hT
  let f := T.orderEmbOfFin hT
  have hxt (i : Fin (m+1)) : x i ∈ T :=
    hST (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hyt (i : Fin (m+1)) : y i ∈ T :=
    hST (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  let x' : Fin (m+1) ↪ Fin (2*m+2) :=
    ⟨fun i => e.symm ⟨x i,hxt i⟩,fun i j h => x.injective (congrArg Subtype.val (e.symm.injective h))⟩
  let y' : Fin (m+1) ↪ Fin (2*m+2) :=
    ⟨fun i => e.symm ⟨y i,hyt i⟩,fun i j h => y.injective (congrArg Subtype.val (e.symm.injective h))⟩
  have hex (i : Fin (m+1)) : f (x' i) = x i := by
    change (e (e.symm (⟨x i,hxt i⟩ : T))).val = x i
    simp
  have hey (i : Fin (m+1)) : f (y' i) = y i := by
    change (e (e.symm (⟨y i,hyt i⟩ : T))).val = y i
    simp
  have hx' : StrictMono (fun i : Fin m => cycleForwardDistance (2*m+2) (x' 0) (x' i.succ)) := by
    intro i j h
    apply (cyclic_distance_order_subsequence f _ _ _).mpr
    simpa only [hex] using hx h
  have hy' : StrictMono (fun i : Fin m => cycleForwardDistance (2*m+2) (y' 0) (y' i.succ)) := by
    intro i j h
    apply (cyclic_distance_order_subsequence f _ _ _).mpr
    simpa only [hey] using hy h
  obtain ⟨P,hP,hd⟩ := coherent_grid_prescribed_linkage (subgridCoords D hm f) x' y' hx' hy'
  refine ⟨P,fun i => ⟨?_,?_,(hP i).2.2.trans (subgrid_support D hm f)⟩,hd⟩
  · change (P i).start = (A.rail (x i)).start
    rw [← hex]
    exact (hP i).1
  · change (P i).finish = (A.rail (y i)).finish
    rw [← hey]
    exact (hP i).2.1

#print axioms cyclic_distance_order_subsequence
#print axioms coherent_grid_smaller_prescribed_linkage
end
end Q23.Repair.AnnularSlit
