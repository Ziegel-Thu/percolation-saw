import RepairAnnularWorkFrameHorizontalArcsConnected

open Set
namespace Q23.Repair.CombingSwitch

section
variable {G : FiniteMultigraph}

private def cutIndex (C : GraphCycle G) (i j : Fin C.length)
    (k : Fin (j.val-i.val+1)) : Fin C.length :=
  ⟨i.val+k.val, by
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    omega⟩

private def horizontalSlice (C : GraphCycle G) (i j : Fin C.length) : GraphPath G where
  length := j.val-i.val
  vertex k := C.vertex (cutIndex C i j k)
  edge k := C.edge (cutIndex C i j k.castSucc)
  vertex_injective := by
    intro k q h
    have E := congrArg Fin.val (C.vertex_injective h)
    change i.val+k.val = i.val+q.val at E
    exact Fin.ext (by omega)
  incidence := by
    intro k
    have H := C.incidence (cutIndex C i j k.castSucc)
    have eq : cycleNext C.length (by have := C.length_ge_two; omega) (cutIndex C i j k.castSucc)
        = cutIndex C i j k.succ := by
      apply Fin.ext
      change (i.val+k.val+1)%C.length = i.val+(k.val+1)
      have H := (cutIndex C i j k.succ).isLt
      change i.val+(k.val+1) < C.length at H
      rw [Nat.mod_eq_of_lt (show i.val+k.val+1 < C.length by omega)]
      omega
    rwa [eq] at H

private theorem path_edge_clear_of_ends {P Q : GraphPath G}
    (h : ∀ v, frameInterior P v → v ∉ Q.vertexSet)
    (ends : P.start ∉ Q.vertexSet ∨ P.finish ∉ Q.vertexSet) :
    Disjoint P.edgeSet Q.edgeSet := by
  rw [Set.disjoint_left]
  rintro e ⟨i,hi⟩ ⟨j,hj⟩
  have H := P.incidence i
  have J := Q.incidence j
  rw [hi] at H
  rw [hj] at J
  have mem (v) (hv : G.src e = v ∨ G.dst e = v) : v ∈ Q.vertexSet := by
    rcases hv with hs|hd <;> rcases J with J|J
    · exact ⟨_, J.1.symm.trans hs⟩
    · exact ⟨_, J.1.symm.trans hs⟩
    · exact ⟨_, J.2.symm.trans hd⟩
    · exact ⟨_, J.2.symm.trans hd⟩
  have L : P.vertex i.castSucc ∈ Q.vertexSet := mem _ (by
    rcases H with H|H
    · exact Or.inl H.1
    · exact Or.inr H.2)
  have M : P.vertex i.succ ∈ Q.vertexSet := mem _ (by
    rcases H with H|H
    · exact Or.inr H.2
    · exact Or.inl H.1)
  have h0 : i.castSucc = 0 := by
    apply Fin.ext
    have hi := i.isLt
    by_contra hne
    have hpos : 0 < i.castSucc.val := by simp only [Fin.val_castSucc,Fin.val_zero] at hne ⊢; omega
    exact h _ ⟨i.castSucc,hpos,hi,rfl⟩ L
  have h1 : i.succ = Fin.last P.length := by
    apply Fin.ext
    have hi := i.isLt
    by_contra hne
    have hpos : 0 < i.succ.val := by simp
    have hlt : i.succ.val < P.length := by simp only [Fin.val_succ,Fin.val_last] at hne ⊢; omega
    exact h _ ⟨i.succ,hpos,hlt,rfl⟩ M
  rw [h0] at L
  rw [h1] at M
  exact ends.elim (fun H => H L) (fun H => H M)

end

section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {selected : Finset (Fin s)}

theorem actual_single_horizontal_gap (O : WorkHorizontalOrder R b hroom selected)
    (r : Fin 4) (c : Fin 2) : Nonempty (SingleHorizontalGap O r c) := by
  classical
  let C := O.row r
  let p := O.chosen c.castSucc
  let q := O.chosen c.succ
  let l := O.pos r p
  let h := O.pos r q
  let T (t : Fin s) := R.gridContact (rowIndex a b hroom r,t)
  have rep (t) : C.vertex (O.pos r t) ∈ (R.rail t).vertexSet := by
    have H := O.pos_contact r t
    rw [(T t).vertices] at H
    exact H.1
  have pq : p ≠ q := by
    apply O.chosen.injective.ne
    intro E
    have ee := congrArg Fin.val E
    simp only [Fin.val_castSucc, Fin.val_succ] at ee
    omega
  have lh : l < h := O.pos_forward r c
  have rail_ne {t u} (hne : t ≠ u) {v} (ht : v ∈ (R.rail t).vertexSet) :
      v ∉ (R.rail u).vertexSet :=
    Set.disjoint_left.mp (R.rails_disjoint _ _ hne) ht
  let left := (Finset.univ : Finset (Fin C.length)).filter
    (fun k => l ≤ k ∧ k ≤ h ∧ C.vertex k ∈ (R.rail p).vertexSet)
  have hlmem : l ∈ left := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,lh.le,rep p⟩
  have hlne : left.Nonempty := ⟨l,hlmem⟩
  let i := left.max' hlne
  have hi := (Finset.mem_filter.mp (left.max'_mem hlne)).2
  have hih : i < h := by
    apply lt_of_le_of_ne hi.2.1
    intro eq
    apply rail_ne pq hi.2.2
    rw [eq]
    exact rep q
  let right := (Finset.univ : Finset (Fin C.length)).filter
    (fun k => i < k ∧ k ≤ h ∧ C.vertex k ∈ (R.rail q).vertexSet)
  have hrmem : h ∈ right := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hih,le_rfl,rep q⟩
  have hrne : right.Nonempty := ⟨h,hrmem⟩
  let j := right.min' hrne
  have hj := (Finset.mem_filter.mp (right.min'_mem hrne)).2
  let P := horizontalSlice C i j
  have ij : i.val < j.val := hj.1
  have start : P.start = C.vertex i := by
    change C.vertex (cutIndex C i j 0) = C.vertex i
    congr 1
  have finish : P.finish = C.vertex j := by
    change C.vertex (cutIndex C i j (Fin.last _)) = C.vertex j
    congr 1
    apply Fin.ext
    change i.val+(j.val-i.val) = j.val
    omega
  have bounds (k : Fin (P.length+1)) : i ≤ cutIndex C i j k ∧ cutIndex C i j k ≤ j := by
    have hk := k.isLt
    change k.val < j.val-i.val+1 at hk
    change i.val ≤ i.val+k.val ∧ i.val+k.val ≤ j.val
    omega
  have ebounds (k : Fin P.length) : i ≤ cutIndex C i j k.castSucc ∧ cutIndex C i j k.castSucc < j := by
    have hk := k.isLt
    change k.val < j.val-i.val at hk
    change i.val ≤ i.val+k.val ∧ i.val+k.val < j.val
    omega
  have ibounds (k : Fin (P.length+1)) (hk0 : 0 < k.val) (hk1 : k.val < P.length) :
      i < cutIndex C i j k ∧ cutIndex C i j k < j := by
    change k.val < j.val-i.val at hk1
    change i.val < i.val+k.val ∧ i.val+k.val < j.val
    omega
  have whole_clear (k : Fin C.length) (hik : i < k) (hkj : k < j) (t : Fin s)
      (hst : t ∈ selected) : C.vertex k ∉ (R.rail t).vertexSet := by
    intro hm
    have hlk : l < k := hi.1.trans_lt hik
    have hkh : k < h := hkj.trans_le hj.2.1
    by_cases htp : t = p
    · subst t
      have H : k ∈ left := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlk.le,hkh.le,hm⟩
      exact (not_lt_of_ge (left.le_max' k H)) hik
    by_cases htq : t = q
    · subst t
      have H : k ∈ right := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik,hkh.le,hm⟩
      exact (not_lt_of_ge (right.min'_le k H)) hkj
    have edge_sub : (T t).arc.path.edgeSet ⊆ C.edgeSet := by
      rw [(T t).edges,O.row_e]
      exact inter_subset_right
    have lout : C.vertex l ∉ (T t).arc.path.vertexSet := by
      rw [(T t).vertices]
      exact fun H => rail_ne (Ne.symm htp) (rep p) H.1
    have hout : C.vertex h ∉ (T t).arc.path.vertexSet := by
      rw [(T t).vertices]
      exact fun H => rail_ne (Ne.symm htq) (rep q) H.1
    have HH := contact_path_avoids_forward_interval C (T t).arc.path l h (O.pos r t)
      edge_sub lout hout (O.pos_contact r t) (O.pos_no_other r c t hst htp htq)
    exact HH k hlk hkh ((T t).vertices.symm ▸ ⟨hm,O.row_v r ▸ ⟨k,rfl⟩⟩)
  have hclear (v) (hv : frameInterior P v) (t) (ht : t ∈ selected) :
      v ∉ (R.rail t).vertexSet := by
    obtain ⟨k,h0,h1,rfl⟩ := hv
    have H := ibounds k h0 h1
    exact whole_clear _ H.1 H.2 t ht
  refine ⟨{
    path := P
    positive := by change 0 < j.val-i.val; omega
    start := ?_
    finish := ?_
    vertices_idx := ?_
    interior_idx := ?_
    edges_idx := ?_
    clear := hclear
    edge_clear := ?_ }⟩
  · change P.start ∈ (T p).arc.path.vertexSet
    rw [start,(T p).vertices]
    exact ⟨hi.2.2,O.row_v r ▸ ⟨i,rfl⟩⟩
  · change P.finish ∈ (T q).arc.path.vertexSet
    rw [finish,(T q).vertices]
    exact ⟨hj.2.2,O.row_v r ▸ ⟨j,rfl⟩⟩
  · rintro _ ⟨k,rfl⟩
    have H := bounds k
    exact ⟨cutIndex C i j k,rfl,hi.1.trans H.1,H.2.trans hj.2.1⟩
  · rintro _ ⟨k,h0,h1,rfl⟩
    have H := ibounds k h0 h1
    exact ⟨cutIndex C i j k,rfl,hi.1.trans_lt H.1,H.2.trans_le hj.2.1⟩
  · rintro _ ⟨k,rfl⟩
    have H := ebounds k
    exact ⟨cutIndex C i j k.castSucc,rfl,hi.1.trans H.1,H.2.trans_le hj.2.1⟩
  · intro t ht
    apply path_edge_clear_of_ends (fun v hv => hclear v hv t ht)
    by_cases hn : p = t
    · exact Or.inr (finish ▸ rail_ne (fun e => pq (hn.trans e.symm)) hj.2.2)
    · exact Or.inl (start ▸ rail_ne hn hi.2.2)

theorem actual_work_horizontal_gaps (O : WorkHorizontalOrder R b hroom selected) :
    Nonempty (WorkHorizontalGaps R b hroom selected) :=
  horizontal_gaps_from_single O (fun r c => Classical.choice (actual_single_horizontal_gap O r c))

end
end Q23.Repair.CombingSwitch
#print axioms Q23.Repair.CombingSwitch.actual_single_horizontal_gap
#print axioms Q23.Repair.CombingSwitch.actual_work_horizontal_gaps
