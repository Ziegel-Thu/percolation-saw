import RepairCombingCutDualRotation

open Set
namespace Q23.Repair

/-- At a true degree-two subdivision vertex, the unordered pair of
incident faces is the same on both atoms. This includes bridges where
the two face labels coincide; an evenness-only argument would not
determine which repeated face label occurs. -/
theorem DualFaceRotation.same_face_pair_at_bend {F : Type*} {G : FiniteMultigraph}
    {left right : G.Edge → F} {v : G.Vertex} (R : DualFaceRotation left right v)
    (deg : Nat.card (PrimalIncidentDart G v) = 2) (i j : PrimalIncidentDart G v) :
    s(left i.val.1,right i.val.1) = s(left j.val.1,right j.val.1) := by
  obtain ⟨n,d,c,h⟩ := R
  have hn : n+1 = 2 := by
    have hd := Nat.card_congr d
    simpa [deg] using hd
  have hn' : n = 1 := by omega
  subst n
  have same (k : Fin (1+1)) :
      s(left (d k).val.1,right (d k).val.1) = s(c 0,c 1) := by
    fin_cases k
    · have hk := h (0 : Fin 2)
      change (left (d 0).val.1 = c 0 ∧ right (d 0).val.1 = c 1) ∨
        (right (d 0).val.1 = c 0 ∧ left (d 0).val.1 = c 1) at hk
      exact Sym2.eq_iff.mpr (hk.imp id (fun h => ⟨h.2,h.1⟩))
    · have hk := h (1 : Fin 2)
      change (left (d 1).val.1 = c 1 ∧ right (d 1).val.1 = c 0) ∨
        (right (d 1).val.1 = c 1 ∧ left (d 1).val.1 = c 0) at hk
      exact Sym2.eq_iff.mpr (hk.symm.imp (fun h => ⟨h.2,h.1⟩) id)
  obtain ⟨i,rfl⟩ := d.surjective i
  obtain ⟨j,rfl⟩ := d.surjective j
  exact (same i).trans (same j).symm

/-- A whole ordered original polyline has the same true incident face
pair along all its atoms, once every intermediate bend has its exact
degree-two rotation. The index skips geometrically new corners, not
original vertices. -/
theorem face_pair_constant_along_degree_two_chain {F : Type*} {G : FiniteMultigraph}
    (left right : G.Edge → F) (e : ℕ → G.Edge) (n : ℕ)
    (join : ∀ k < n, ∃ (v : G.Vertex) (R : DualFaceRotation left right v)
      (_ : Nat.card (PrimalIncidentDart G v) = 2)
      (i j : PrimalIncidentDart G v), i.val.1 = e k ∧ j.val.1 = e (k+1)) :
    ∀ k ≤ n, s(left (e k),right (e k)) = s(left (e 0),right (e 0)) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    obtain ⟨v,R,deg,i,j,e1,e2⟩ := join k (by omega)
    have h := R.same_face_pair_at_bend deg i j
    rw [e1,e2] at h
    exact h.symm.trans (ih (by omega))

end Q23.Repair
#print axioms Q23.Repair.face_pair_constant_along_degree_two_chain
