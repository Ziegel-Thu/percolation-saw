import RepairHarrisSurgeryDiamondParent

open Set
namespace Q23.RepairPercolation.Harris

private theorem surgery_lattice_symm {x y : Vertex} (h : latticeAdj x y) : latticeAdj y x := by
  unfold latticeAdj at h ⊢
  rw [← Int.natAbs_neg (y.1-x.1),neg_sub,← Int.natAbs_neg (y.2-x.2),neg_sub]
  exact h

noncomputable def surgeryBranchLabel (v : Vertex) (x : Vertex) : Option Vertex :=
  if diamondDepth v < diamondDepth x ∧ diamondAncestor x (diamondDepth v) = v then
    some (diamondAncestor x (diamondDepth v+1))
  else none

/-- A lattice parent edge can change the branch label only by meeting v. -/
theorem surgeryBranchLabel_parent (v x : Vertex) (hx : 0 < diamondDepth x)
    (hn : diamondParent x ≠ v) :
    surgeryBranchLabel v (diamondParent x) = surgeryBranchLabel v x := by
  classical
  have hstep := (diamondParent_step x hx).1
  by_cases hlow : diamondDepth x ≤ diamondDepth v
  · have hp : ¬ diamondDepth v < diamondDepth (diamondParent x) := by omega
    simp [surgeryBranchLabel, not_lt_of_ge hlow, hp]
  by_cases he : diamondDepth x = diamondDepth v+1
  · have hp : diamondDepth (diamondParent x) = diamondDepth v := by omega
    have ha : diamondAncestor x (diamondDepth v) = diamondParent x := by
      rw [← diamondAncestor_parent x _ (by omega), ← hp,diamondAncestor_top]
    simp [surgeryBranchLabel,hp,ha,hn]
  have hbig : diamondDepth v+1 < diamondDepth x := by omega
  have hp : diamondDepth v < diamondDepth (diamondParent x) := by omega
  simp [surgeryBranchLabel,hp,show diamondDepth v < diamondDepth x by omega,
    diamondAncestor_parent x _ (by omega : diamondDepth v < diamondDepth x),
    diamondAncestor_parent x _ hbig]

private theorem fin3_unique_outside_pair {b c i j : Fin 3}
    (bc : b ≠ c) (ib : i ≠ b) (ic : i ≠ c) (jb : j ≠ b) (jc : j ≠ c) : i = j := by
  apply Fin.ext
  have tbc : b.val ≠ c.val := fun h => bc (Fin.ext h)
  have tib : i.val ≠ b.val := fun h => ib (Fin.ext h)
  have tic : i.val ≠ c.val := fun h => ic (Fin.ext h)
  have tjb : j.val ≠ b.val := fun h => jb (Fin.ext h)
  have tjc : j.val ≠ c.val := fun h => jc (Fin.ext h)
  have hb := b.isLt
  have hc := c.isLt
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem actual_diamond_surgery_fan : DiamondSurgeryFanExists := by
  classical
  intro n hn a ain hb
  have dep (i : Fin 3) : diamondDepth (a i) = n := hb i
  let p (i : Fin 3) (t : ℕ) := diamondAncestor (a i) t
  have pdep (i : Fin 3) (t : ℕ) (ht : t ≤ n) : diamondDepth (p i t) = t :=
    diamondAncestor_depth _ _ (by rw [dep]; exact ht)
  have ptop (i : Fin 3) : p i n = a i := by
    show diamondAncestor (a i) n = a i
    rw [← dep i,diamondAncestor_top]
  have pzero (i : Fin 3) : p i 0 = (0,0) := diamondAncestor_zero _
  have pstep (i : Fin 3) (t : ℕ) (ht : t < n) : p i t = diamondParent (p i (t+1)) :=
    diamondAncestor_step _ _ (by rw [dep]; exact ht)
  let D := (Finset.range n).filter (fun t => ∃ i j, i ≠ j ∧ p i t = p j t)
  have d0 : 0 ∈ D := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr hn,0,1,by decide,(pzero 0).trans (pzero 1).symm⟩
  let d := D.max' ⟨0,d0⟩
  have dd : d ∈ D := Finset.max'_mem D _
  have dn : d < n := Finset.mem_range.mp (Finset.mem_filter.mp dd).1
  obtain ⟨b,c,bc,ebc⟩ := (Finset.mem_filter.mp dd).2
  let v := p b d
  have vd : diamondDepth v = d := pdep b d (by omega)
  have vb : p b d = v := rfl
  have vc : p c d = v := ebc.symm
  have sep_at : Function.Injective (fun i => p i (d+1)) := by
    intro i j h
    by_contra hne
    by_cases ht : d+1 < n
    · have ge : d+1 ≤ d := Finset.le_max' D _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ht,i,j,hne,h⟩)
      omega
    · have et : d+1 = n := by omega
      change p i (d+1) = p j (d+1) at h
      rw [et,ptop,ptop] at h
      exact hne (ain h)
  let R : Vertex → Vertex → Prop := fun x y => ∃ i t, t < n ∧
    (x = p i t ∧ y = p i (t+1) ∨ y = p i t ∧ x = p i (t+1))
  have rs : Symmetric R := by
    rintro x y ⟨i,t,ht,h⟩
    exact ⟨i,t,ht,h.symm⟩
  letI : Std.Symm R := ⟨fun _ _ h => rs h⟩
  have rootTo (i : Fin 3) (t : ℕ) (ht : t ≤ n) :
      Relation.ReflTransGen R (p i 0) (p i t) := by
    induction t with
    | zero => exact Relation.ReflTransGen.refl
    | succ t ih =>
      exact (ih (by omega)).tail ⟨i,t,by omega,Or.inl ⟨rfl,rfl⟩⟩
  have connect (i : Fin 3) : Relation.ReflTransGen R v (a i) := by
    have h₁ : Relation.ReflTransGen R (p b 0) v := rootTo b d (by omega)
    have h₂ := rootTo i n le_rfl
    rw [pzero b] at h₁
    rw [pzero i,ptop] at h₂
    exact (symm h₁).trans h₂
  have parentLabel (i : Fin 3) (t : ℕ) (ht : t < n) (hx : p i t ≠ v) :
      surgeryBranchLabel v (p i t) = surgeryBranchLabel v (p i (t+1)) := by
    rw [pstep i t ht] at hx ⊢
    exact surgeryBranchLabel_parent _ _ (by rw [pdep i _ (by omega)]; omega) hx
  have lab_end (i : Fin 3) : surgeryBranchLabel v (a i) =
      if p i d = v then some (p i (d+1)) else none := by
    unfold surgeryBranchLabel
    rw [vd,dep]
    simp only [dn,true_and]
    rfl
  have lab_inj : Function.Injective (fun i => surgeryBranchLabel v (a i)) := by
    intro i j h
    change surgeryBranchLabel v (a i) = surgeryBranchLabel v (a j) at h
    rw [lab_end,lab_end] at h
    by_cases hi : p i d = v <;> by_cases hj : p j d = v
    · exact sep_at (by simpa [hi,hj] using h)
    · simp [hi,hj] at h
    · simp [hi,hj] at h
    · exact fin3_unique_outside_pair bc
        (fun h => hi (h.symm ▸ vb)) (fun h => hi (h.symm ▸ vc))
        (fun h => hj (h.symm ▸ vb)) (fun h => hj (h.symm ▸ vc))
  have traverses {x y : Vertex}
      (h : Relation.ReflTransGen (fun x y => R x y ∧ x ≠ v ∧ y ≠ v) x y) :
      surgeryBranchLabel v x = surgeryBranchLabel v y := by
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨⟨i,t,ht,hxy⟩,hx,hy⟩ := h
      rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ih.trans (parentLabel i t ht hx)
      · exact ih.trans (parentLabel i t ht hy).symm
  refine ⟨⟨v,R,rs,?_,?_,?_,connect,?_⟩⟩
  · change diamondDepth v < n
    omega
  · rintro x y ⟨i,t,ht,h⟩
    have low : p i t ∈ diamond n := by
      change diamondDepth (p i t) ≤ n
      rw [pdep _ _ (by omega)]
      omega
    have high : p i (t+1) ∈ diamond n := by
      change diamondDepth (p i (t+1)) ≤ n
      rw [pdep _ _ (by omega)]
      omega
    have adj : latticeAdj (p i t) (p i (t+1)) := by
      rw [pstep _ _ ht]
      exact (diamondParent_step _ (by rw [pdep _ _ (by omega)]; omega)).2
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨adj,low,high⟩
    · exact ⟨surgery_lattice_symm adj,high,low⟩
  · rintro x y ⟨i,t,ht,h⟩ xb
    change diamondDepth x = n at xb
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [pdep _ _ (by omega)] at xb
      omega
    · rw [pdep _ _ (by omega)] at xb
      exact ⟨i,(ptop i).symm.trans (congrArg (p i) xb.symm)⟩
  · intro i j hn h
    exact hn (lab_inj (traverses h))

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_diamond_surgery_fan
