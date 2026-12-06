import RepairAnnularGridExpansion

open Set
namespace Q23.Repair
variable {K : FiniteMultigraph} {m : ℕ}

private def zeroPath' (v : K.Vertex) : GraphPath K :=
  ⟨0,fun _ => v,Fin.elim0,fun i j _ => @Subsingleton.elim (Fin 1) inferInstance i j,fun i => i.elim0⟩

private def onePath' (e : K.Edge) {v w : K.Vertex} (h : v ≠ w) (he : K.Incident e v w) :
    GraphPath K where
  length := 1
  vertex i := if i.val = 0 then v else w
  edge _ := e
  vertex_injective := by
    intro i j h'
    have hi := i.isLt
    have hj := j.isLt
    by_cases h0 : i.val = 0 <;> by_cases h1 : j.val = 0 <;>
      simp only [h0,h1,if_true,if_false] at h'
    · apply Fin.ext; omega
    · exact (h h').elim
    · exact (h h'.symm).elim
    · apply Fin.ext; omega
  incidence := by intro i; simpa using he

private theorem onePath'_vertices (e : K.Edge) {v w : K.Vertex} (h : v ≠ w) (he : K.Incident e v w) :
    (onePath' e h he).vertexSet = {v,w} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i.val = 0
    · exact Or.inl (by simp [onePath',hi])
    · exact Or.inr (by simp [onePath',hi])
  · rintro (h | h)
    · exact ⟨0,by simp [onePath',h]⟩
    · exact ⟨1,by simpa [onePath'] using (Set.mem_singleton_iff.mp h).symm⟩

private theorem onePath'_edges (e : K.Edge) {v w : K.Vertex} (h : v ≠ w) (he : K.Incident e v w) :
    (onePath' e h he).edgeSet = {e} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact mem_singleton _
  · intro hx
    exact ⟨(0 : Fin 1),(Set.mem_singleton_iff.mp hx).symm⟩

/-- Compress a linearly enumerated quotient trace without changing the
kept edge identities. The only repeated values are consecutive blocks;
every change has a specified actual quotient edge. -/
theorem compress_linear_trace (q : Fin (m+1) → K.Vertex)
    (convex : ∀ i j k : Fin (m+1), i.val ≤ j.val → j.val ≤ k.val → q i = q k → q i = q j)
    (edge : (i : Fin m) → q i.castSucc ≠ q i.succ → K.Edge)
    (inc : ∀ i h, K.Incident (edge i h) (q i.castSucc) (q i.succ)) :
    ∃ P : GraphPath K, P.start = q 0 ∧ P.finish = q (Fin.last m) ∧
      P.vertexSet = range q ∧
      P.edgeSet = {e | ∃ i : Fin m, ∃ h : q i.castSucc ≠ q i.succ, edge i h = e} := by
  have aux (j : Fin (m+1)) :
      ∃ P : GraphPath K, P.start = q 0 ∧ P.finish = q j ∧
        P.vertexSet = {v | ∃ i : Fin (m+1), i.val ≤ j.val ∧ q i = v} ∧
        P.edgeSet = {e | ∃ i : Fin m, i.val < j.val ∧
          ∃ h : q i.castSucc ≠ q i.succ, edge i h = e} := by
    induction j using Fin.induction with
    | zero =>
      refine ⟨zeroPath' (q 0),rfl,rfl,?_,?_⟩
      · ext x
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨0,by simp,rfl⟩
        · rintro ⟨i,hi,rfl⟩
          have h : i = 0 := Fin.ext (by simpa using hi)
          subst i
          exact ⟨0,rfl⟩
      · ext e
        constructor
        · rintro ⟨i,_⟩
          exact i.elim0
        · rintro ⟨i,hi,_⟩
          have hh : i.val < 0 := hi
          omega
    | succ j ih =>
      obtain ⟨P,hps,hpt,hpv,hpe⟩ := ih
      by_cases h : q j.castSucc = q j.succ
      · refine ⟨P,hps,hpt.trans h,?_,?_⟩
        · rw [hpv]
          ext v
          constructor
          · rintro ⟨i,hi,rfl⟩
            exact ⟨i,by simp only [Fin.val_castSucc,Fin.val_succ] at *; omega,rfl⟩
          · rintro ⟨i,hi,hiv⟩
            by_cases h' : i.val ≤ j.val
            · exact ⟨i,h',hiv⟩
            · have hei : i = j.succ := Fin.ext (by simp only [Fin.val_succ] at *; omega)
              exact ⟨j.castSucc,le_rfl,h.trans (hei ▸ hiv)⟩
        · rw [hpe]
          ext e
          constructor
          · rintro ⟨i,hi,h'⟩
            exact ⟨i,by simp only [Fin.val_castSucc,Fin.val_succ] at *; omega,h'⟩
          · rintro ⟨i,hi,h0,he⟩
            by_cases h' : i.val < j.val
            · exact ⟨i,h',h0,he⟩
            · have hei : i = j := Fin.ext (by simp only [Fin.val_succ] at *; omega)
              exact (h0 (hei.symm ▸ h)).elim
      · let B := onePath' (edge j h) h (inc j h)
        have hBs : B.start = q j.castSucc := by simp [B,onePath',GraphPath.start]
        have hBt : B.finish = q j.succ := by simp [B,onePath',GraphPath.finish]
        have new : q j.succ ∉ P.vertexSet := by
          rw [hpv]
          rintro ⟨i,hi,he⟩
          exact h ((convex i j.castSucc j.succ hi (by simp) he).symm.trans he)
        have int : P.vertexSet ∩ B.vertexSet = {P.finish} := by
          rw [hpt,show B.vertexSet = {q j.castSucc,q j.succ} from onePath'_vertices _ _ _]
          ext v
          constructor
          · rintro ⟨hv,h' | h'⟩
            · exact h'
            · exact (new (h' ▸ hv)).elim
          · rintro rfl
            exact ⟨hpt ▸ (show P.finish ∈ P.vertexSet from ⟨Fin.last _,rfl⟩),Or.inl rfl⟩
        obtain ⟨Q,_,hQs,hQt,hQv,hQe⟩ := graphPath_concat_exists P B (hpt.trans hBs.symm) int
        refine ⟨Q,hQs.trans hps,hQt.trans hBt,?_,?_⟩
        · rw [hQv,hpv,show B.vertexSet = {q j.castSucc,q j.succ} from onePath'_vertices _ _ _]
          ext v
          constructor
          · rintro (⟨i,hi,rfl⟩ | h' | h')
            · exact ⟨i,by simp only [Fin.val_castSucc,Fin.val_succ] at *; omega,rfl⟩
            · exact ⟨j.castSucc,by simp,h'.symm⟩
            · exact ⟨j.succ,le_rfl,h'.symm⟩
          · rintro ⟨i,hi,hiv⟩
            by_cases h' : i.val ≤ j.val
            · exact Or.inl ⟨i,h',hiv⟩
            · have hei : i = j.succ := Fin.ext (by simp only [Fin.val_succ] at *; omega)
              exact Or.inr (Or.inr ((hei ▸ hiv).symm))
        · rw [hQe,hpe,show B.edgeSet = {edge j h} from onePath'_edges _ _ _]
          ext e
          constructor
          · rintro (⟨i,hi,h'⟩ | h')
            · exact ⟨i,by simp only [Fin.val_castSucc,Fin.val_succ] at *; omega,h'⟩
            · exact ⟨j,by simp,h,h'.symm⟩
          · rintro ⟨i,hi,h0,he⟩
            by_cases h' : i.val < j.val
            · exact Or.inl ⟨i,h',h0,he⟩
            · have hei : i = j := Fin.ext (by simp only [Fin.val_succ] at *; omega)
              subst i
              exact Or.inr he.symm
  obtain ⟨P,hs,ht,hv,he⟩ := aux (Fin.last m)
  refine ⟨P,hs,ht,?_,by simpa using he⟩
  rw [hv]
  ext x
  exact ⟨fun ⟨i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨i,Nat.le_of_lt_succ i.isLt,hi⟩⟩

#print axioms compress_linear_trace
end Q23.Repair
