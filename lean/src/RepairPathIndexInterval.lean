import RepairPathOps

open Set
namespace Q23.Repair

/-- An injective integer walk with unit steps never reverses direction. The
extension beyond the finite index interval is irrelevant. -/
private theorem unit_index_walk_affine (g : ℕ → ℕ) (L : ℕ)
    (hinj : ∀ x y, x ≤ L → y ≤ L → g x = g y → x = y)
    (hstep : ∀ x < L, g (x+1) = g x+1 ∨ g x = g (x+1)+1) :
    (∀ x ≤ L, g x = g 0+x) ∨ (∀ x ≤ L, g x+x = g 0) := by
  by_cases hL : L = 0
  · left
    intro x hx
    have h : x = 0 := by omega
    simp [h]
  have hfirst := hstep 0 (by omega)
  rcases hfirst with hF|hF
  · left
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h₀ : k=0
      · simp [h₀]
      by_cases h₁ : k=1
      · simpa [h₁] using hF
      have hA := ih (k-1) (by omega) (by omega)
      have hB := ih (k-2) (by omega) (by omega)
      have hs := hstep (k-1) (by omega)
      have he : k-1+1 = k := by omega
      rw [he] at hs
      rcases hs with h|h
      · omega
      · have hback : g k = g (k-2) := by omega
        have := hinj k (k-2) hk (by omega) hback
        omega
  · right
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h₀ : k=0
      · simp [h₀]
      by_cases h₁ : k=1
      · rw [h₁]; exact hF.symm
      have hA := ih (k-1) (by omega) (by omega)
      have hB := ih (k-2) (by omega) (by omega)
      have hs := hstep (k-1) (by omega)
      have he : k-1+1 = k := by omega
      rw [he] at hs
      rcases hs with h|h
      · have hback : g k = g (k-2) := by omega
        have := hinj k (k-2) hk (by omega) hback
        omega
      · omega

/-- A simple path supported on the vertices and edges of a second simple
path has exactly the vertices and edge identities between its two endpoints.
The formula works with either orientation and also for a point path. -/
theorem graphPath_subpath_index_interval {G : FiniteMultigraph} (P Q : GraphPath G)
    (hv : P.vertexSet ⊆ Q.vertexSet) (he : P.edgeSet ⊆ Q.edgeSet) :
    ∃ a b : Fin (Q.length+1), Q.vertex a = P.start ∧ Q.vertex b = P.finish ∧
      P.vertexSet = {v | ∃ i : Fin (Q.length+1),
        v = Q.vertex i ∧ min a.val b.val ≤ i.val ∧ i.val ≤ max a.val b.val} ∧
      P.edgeSet = {e | ∃ i : Fin Q.length,
        e = Q.edge i ∧ min a.val b.val ≤ i.val ∧ i.val < max a.val b.val} := by
  classical
  choose f hf using fun i : Fin (P.length+1) => hv (show P.vertex i ∈ P.vertexSet from ⟨i,rfl⟩)
  choose k hk using fun i : Fin P.length => he (show P.edge i ∈ P.edgeSet from ⟨i,rfl⟩)
  have hf_inj : Function.Injective f := by
    intro x y h
    apply P.vertex_injective
    rw [← hf x,← hf y,h]
  have hstep (i : Fin P.length) :
      (f i.castSucc = (k i).castSucc ∧ f i.succ = (k i).succ) ∨
      (f i.castSucc = (k i).succ ∧ f i.succ = (k i).castSucc) := by
    have hP := P.incidence i
    rw [← hk i,← hf i.castSucc,← hf i.succ] at hP
    have hQ := Q.incidence (k i)
    unfold FiniteMultigraph.Incident at hP hQ
    rcases hP with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hQ with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · exact Or.inl ⟨Q.vertex_injective (h₁.symm.trans h₃),Q.vertex_injective (h₂.symm.trans h₄)⟩
    · exact Or.inr ⟨Q.vertex_injective (h₁.symm.trans h₃),Q.vertex_injective (h₂.symm.trans h₄)⟩
    · exact Or.inr ⟨Q.vertex_injective (h₂.symm.trans h₄),Q.vertex_injective (h₁.symm.trans h₃)⟩
    · exact Or.inl ⟨Q.vertex_injective (h₂.symm.trans h₄),Q.vertex_injective (h₁.symm.trans h₃)⟩
  let g (i : ℕ) := if h : i ≤ P.length then (f ⟨i,by omega⟩).val else 0
  have hg (i : Fin (P.length+1)) : g i.val = (f i).val := by
    unfold g
    rw [dif_pos (by have := i.isLt; omega)]
  have hginj : ∀ x y, x ≤ P.length → y ≤ P.length → g x = g y → x = y := by
    intro x y hx hy hxy
    rw [show g x = (f ⟨x,by omega⟩).val from hg ⟨x,by omega⟩,
      show g y = (f ⟨y,by omega⟩).val from hg ⟨y,by omega⟩] at hxy
    exact congrArg Fin.val (hf_inj (Fin.ext hxy))
  have hgs : ∀ i < P.length, g (i+1) = g i+1 ∨ g i = g (i+1)+1 := by
    intro i hi
    let j : Fin P.length := ⟨i,hi⟩
    have h₁ : g i = (f j.castSucc).val := hg j.castSucc
    have h₂ : g (i+1) = (f j.succ).val := hg j.succ
    rw [h₁,h₂]
    rcases hstep j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · left
      rw [h₁,h₂]
      rfl
    · right
      rw [h₁,h₂]
      rfl
  let a := f 0
  let b := f (Fin.last P.length)
  have ha : a.val = g 0 := (hg 0).symm
  have hb : b.val = g P.length := (hg (Fin.last P.length)).symm
  obtain hinc|hdec := unit_index_walk_affine g P.length hginj hgs
  · have hab : b.val = a.val+P.length := by rw [ha,hb,hinc _ le_rfl]
    have hab₁ : min a.val b.val = a.val := min_eq_left (by omega)
    have hab₂ : max a.val b.val = b.val := max_eq_right (by omega)
    have hV (i : Fin (P.length+1)) : (f i).val = a.val+i.val := by
      rw [← hg,ha,hinc _ (by have := i.isLt; omega)]
    have hE (i : Fin P.length) : (k i).val = a.val+i.val := by
      have h₁ := hV i.castSucc
      have h₂ := hV i.succ
      rcases hstep i with ⟨hx,hy⟩|⟨hx,hy⟩
      · rw [hx] at h₁
        exact h₁
      · rw [hx] at h₁; rw [hy] at h₂
        simp only [Fin.val_succ,Fin.val_castSucc] at h₁ h₂
        omega
    refine ⟨a,b,hf 0,hf (Fin.last P.length),?_,?_⟩
    · ext x
      change x ∈ P.vertexSet ↔ ∃ i : Fin (Q.length+1),
        x = Q.vertex i ∧ min a.val b.val ≤ i.val ∧ i.val ≤ max a.val b.val
      rw [hab₁,hab₂]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨f j,(hf j).symm,by rw [hV j]; omega,by rw [hV j,hab]; have := j.isLt; omega⟩
      · rintro ⟨i,rfl,hil,hiu⟩
        let j : Fin (P.length+1) := ⟨i.val-a.val,by omega⟩
        have hj : f j = i := by apply Fin.ext; rw [hV]; change a.val+(i.val-a.val)=i.val; omega
        exact ⟨j, hj ▸ (hf j).symm⟩
    · ext x
      change x ∈ P.edgeSet ↔ ∃ i : Fin Q.length,
        x = Q.edge i ∧ min a.val b.val ≤ i.val ∧ i.val < max a.val b.val
      rw [hab₁,hab₂]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨k j,(hk j).symm,by rw [hE]; omega,by rw [hE,hab]; have := j.isLt; omega⟩
      · rintro ⟨i,rfl,hil,hiu⟩
        let j : Fin P.length := ⟨i.val-a.val,by omega⟩
        have hj : k j = i := by apply Fin.ext; rw [hE]; change a.val+(i.val-a.val)=i.val; omega
        exact ⟨j, hj ▸ (hk j).symm⟩
  · have hab : b.val+P.length = a.val := by rw [ha,hb,hdec _ le_rfl]
    have hab₁ : min a.val b.val = b.val := min_eq_right (by omega)
    have hab₂ : max a.val b.val = a.val := max_eq_left (by omega)
    have hV (i : Fin (P.length+1)) : (f i).val+i.val = a.val := by
      rw [← hg,ha,hdec _ (by have := i.isLt; omega)]
    have hE (i : Fin P.length) : (k i).val+i.val+1 = a.val := by
      have h₁ := hV i.castSucc
      have h₂ := hV i.succ
      rcases hstep i with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx] at h₁ <;> rw [hy] at h₂ <;>
        simp only [Fin.val_succ,Fin.val_castSucc] at h₁ h₂ <;> omega
    refine ⟨a,b,hf 0,hf (Fin.last P.length),?_,?_⟩
    · ext x
      change x ∈ P.vertexSet ↔ ∃ i : Fin (Q.length+1),
        x = Q.vertex i ∧ min a.val b.val ≤ i.val ∧ i.val ≤ max a.val b.val
      rw [hab₁,hab₂]
      constructor
      · rintro ⟨j,rfl⟩
        have hv := hV j
        have hj := j.isLt
        exact ⟨f j,(hf j).symm,by omega,by omega⟩
      · rintro ⟨i,rfl,hil,hiu⟩
        let j : Fin (P.length+1) := ⟨a.val-i.val,by omega⟩
        have hj : f j = i := by
          apply Fin.ext
          have hz := hV j
          change (f j).val + (a.val-i.val) = a.val at hz
          omega
        exact ⟨j, hj ▸ (hf j).symm⟩
    · ext x
      change x ∈ P.edgeSet ↔ ∃ i : Fin Q.length,
        x = Q.edge i ∧ min a.val b.val ≤ i.val ∧ i.val < max a.val b.val
      rw [hab₁,hab₂]
      constructor
      · rintro ⟨j,rfl⟩
        have hv := hE j
        have hj := j.isLt
        exact ⟨k j,(hk j).symm,by omega,by omega⟩
      · rintro ⟨i,rfl,hil,hiu⟩
        let j : Fin P.length := ⟨a.val-i.val-1,by omega⟩
        have hj : k j = i := by
          apply Fin.ext
          have hz := hE j
          change (k j).val + (a.val-i.val-1) + 1 = a.val at hz
          omega
        exact ⟨j, hj ▸ (hk j).symm⟩

#print axioms graphPath_subpath_index_interval
end Q23.Repair
