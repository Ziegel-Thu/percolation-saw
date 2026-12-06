import RepairDrawingPathInclusion
import RepairDryWellArmOrder

open Set
namespace Q23.Repair

private theorem index_nearby_constant_direction {n : ℕ} (f : Fin (n+1) → ℕ)
    (hf : Function.Injective f)
    (hstep : ∀ k : Fin n, f k.succ = f k.castSucc + 1 ∨ f k.castSucc = f k.succ + 1) :
    (∀ k : Fin (n+1), f k = f 0 + k.val) ∨
      (∀ k : Fin (n+1), f k + k.val = f 0) := by
  by_cases hn : 0 < n
  swap
  · left
    intro k
    have hk : k = 0 := Fin.ext (by have := k.isLt; change k.val = 0; omega)
    subst k
    simp
  let first : Fin n := ⟨0,hn⟩
  have hc : first.castSucc = 0 := Fin.ext rfl
  have li (k : ℕ) (hk : k < n+1) : ∃ j : Fin (n+1), j.val = k := ⟨⟨k,hk⟩,rfl⟩
  have step_at (k : ℕ) (h : k < n) :
      f ⟨k+1,by omega⟩ = f ⟨k,by omega⟩ + 1 ∨
        f ⟨k,by omega⟩ = f ⟨k+1,by omega⟩ + 1 := hstep ⟨k,h⟩
  have no_turn (k : ℕ) (h : k+1 < n) :
      f ⟨k,by omega⟩ ≠ f ⟨k+2,by omega⟩ := by
    intro he
    have hv := congrArg Fin.val (hf he)
    change k = k+2 at hv
    omega
  rcases hstep first with hpos|hneg
  · left
    have e (k : ℕ) (hk : k < n) : f ⟨k+1,by omega⟩ = f ⟨k,by omega⟩ + 1 := by
      induction k with
      | zero => exact hpos
      | succ k ih =>
        obtain h | h := step_at (k+1) hk
        · exact h
        · exfalso
          have hlast := ih (by omega)
          exact no_turn k hk (Nat.add_right_cancel (hlast.symm.trans h))
    have eq (k : ℕ) (hk : k < n+1) : f ⟨k,hk⟩ = f 0 + k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have he := e k (by omega)
        have hi := ih (by omega)
        omega
    intro k
    exact eq k.val k.isLt
  · right
    have e (k : ℕ) (hk : k < n) : f ⟨k,by omega⟩ = f ⟨k+1,by omega⟩ + 1 := by
      induction k with
      | zero => exact hneg
      | succ k ih =>
        obtain h | h := step_at (k+1) hk
        · exfalso
          have hlast := ih (by omega)
          exact no_turn k hk (hlast.trans h.symm)
        · exact h
    have eq (k : ℕ) (hk : k < n+1) : f ⟨k,hk⟩ + k = f 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have he := e k (by omega)
        have hi := ih (by omega)
        omega
    intro k
    exact eq k.val k.isLt

/-- When actual graph paths are nested in physical support, the smaller
path's vertex sequence is a single contiguous ordered interval, up to
reversal, in the larger path's physical vertex sequence. -/
theorem GraphPath.support_interval_order {G : FiniteMultigraph} (p q : GraphPath G)
    (hv : q.vertexSet ⊆ p.vertexSet) (he : q.edgeSet ⊆ p.edgeSet) :
    ∃ j : Fin (q.length+1) ↪ Fin (p.length+1),
      (∀ t, p.vertex (j t) = q.vertex t) ∧
      ((∀ t, (j t).val = (j 0).val + t.val) ∨
        (∀ t, (j t).val + t.val = (j 0).val)) := by
  classical
  have h (i : Fin (q.length+1)) : ∃ j, p.vertex j = q.vertex i :=
    hv (show q.vertex i ∈ q.vertexSet from ⟨i,rfl⟩)
  choose j hj using h
  have hinj : Function.Injective j := by
    intro x y hxy
    exact q.vertex_injective ((hj x).symm.trans ((congrArg p.vertex hxy).trans (hj y)))
  refine ⟨⟨j,hinj⟩,hj,?_⟩
  apply index_nearby_constant_direction (fun i => (j i).val)
    (fun _ _ hj' => hinj (Fin.ext hj'))
  intro i
  obtain ⟨k,hk⟩ := he (show q.edge i ∈ q.edgeSet from ⟨i,rfl⟩)
  rcases q.incidence i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases p.incidence k with ⟨g₁,g₂⟩|⟨g₁,g₂⟩
  · have a := p.vertex_injective ((hj i.castSucc).trans (h₁.symm.trans
      ((congrArg G.src hk).symm.trans g₁)))
    have b := p.vertex_injective ((hj i.succ).trans (h₂.symm.trans
      ((congrArg G.dst hk).symm.trans g₂)))
    left
    rw [a,b]
    rfl
  · have a := p.vertex_injective ((hj i.castSucc).trans (h₁.symm.trans
      ((congrArg G.src hk).symm.trans g₁)))
    have b := p.vertex_injective ((hj i.succ).trans (h₂.symm.trans
      ((congrArg G.dst hk).symm.trans g₂)))
    right
    rw [a,b]
    rfl
  · have a := p.vertex_injective ((hj i.castSucc).trans (h₂.symm.trans
      ((congrArg G.dst hk).symm.trans g₂)))
    have b := p.vertex_injective ((hj i.succ).trans (h₁.symm.trans
      ((congrArg G.src hk).symm.trans g₁)))
    right
    rw [a,b]
    rfl
  · have a := p.vertex_injective ((hj i.castSucc).trans (h₂.symm.trans
      ((congrArg G.dst hk).symm.trans g₂)))
    have b := p.vertex_injective ((hj i.succ).trans (h₁.symm.trans
      ((congrArg G.src hk).symm.trans g₁)))
    left
    rw [a,b]
    rfl

#print axioms GraphPath.support_interval_order
end Q23.Repair
