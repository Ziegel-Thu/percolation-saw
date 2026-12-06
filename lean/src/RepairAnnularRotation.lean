import RepairAnnularReflection

open Set
namespace Q23.Repair.AnnularSlit

private theorem distance_eq_sub (s : ℕ) [NeZero s] (a b : Fin s) :
    cycleForwardDistance s a b = (b-a).val := by
  rw [cycleForwardDistance,Fin.val_sub]
  congr 1
  have := a.isLt
  omega

private theorem plus_one_eq_cycleNext (L : ℕ) [NeZero L] (hL : 2 ≤ L) (x : Fin L) :
    x + 1 = cycleNext L (by omega) x := by
  apply Fin.ext
  simp only [Fin.val_add,cycleNext,Fin.val_mk]
  have he : (1 : Fin L).val = 1 := by
    change 1%L = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [he]

/-- Rotate the first index of an actual circle to one chosen vertex; all
vertices, original edges, and incidences are retained. -/
def rotateCircle {G : FiniteMultigraph} (C : GraphCycle G) [NeZero C.length]
    (shift : Fin C.length) : GraphCycle G where
  length := C.length
  length_ge_two := C.length_ge_two
  vertex := fun i => C.vertex (shift+i)
  edge := fun i => C.edge (shift+i)
  vertex_injective := fun _ _ h => add_left_cancel (C.vertex_injective h)
  edge_injective := fun _ _ h => add_left_cancel (C.edge_injective h)
  incidence := by
    intro i
    have h := C.incidence (shift+i)
    rw [← plus_one_eq_cycleNext _ C.length_ge_two, add_assoc,
      plus_one_eq_cycleNext _ C.length_ge_two] at h
    exact h

@[simp] theorem rotateCircle_vertexSet {G : FiniteMultigraph} (C : GraphCycle G)
    [NeZero C.length] (shift : Fin C.length) :
    (rotateCircle C shift).vertexSet = C.vertexSet := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨shift+(show Fin C.length from i),rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i-shift,by simp [rotateCircle]⟩

@[simp] theorem rotateCircle_edgeSet {G : FiniteMultigraph} (C : GraphCycle G)
    [NeZero C.length] (shift : Fin C.length) :
    (rotateCircle C shift).edgeSet = C.edgeSet := by
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨shift+(show Fin C.length from i),rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i-shift,by simp [rotateCircle]⟩

private theorem cyclic_distance_shift {s : ℕ} [NeZero s] (a b shift : Fin s) :
    cycleForwardDistance s (a-shift) (b-shift) = cycleForwardDistance s a b := by
  rw [distance_eq_sub,distance_eq_sub,sub_sub_sub_cancel_right]

private theorem dist_piece {s : ℕ} (a b : Fin s) :
    cycleForwardDistance s a b = if a.val ≤ b.val then b.val-a.val else b.val+s-a.val := by
  unfold cycleForwardDistance
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i h
    rw [show b.val+s-a.val = b.val-a.val+s by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

/-- An increasing contact order on a row remains increasing after both
the row and its track labels are rotated to the chosen pinned contact. -/
theorem rotate_contact_order {s L : ℕ} [NeZero s] [NeZero L]
    (f : Fin s → Fin L) (hf : StrictMono f) (a : Fin s) :
    StrictMono (fun i => f (a+i)-f a) := by
  intro i j hij
  have haL := a.isLt
  have hiL := i.isLt
  have hjL := j.isLt
  have hfL := (f a).isLt
  have hh (t : Fin s) : (a+t).val =
      if a.val+t.val < s then a.val+t.val else a.val+t.val-s := by
    change (a.val+t.val)%s = _
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rename_i h
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt]
      have := t.isLt
      omega
  change (f (a+i)-f a).val < (f (a+j)-f a).val
  rw [← distance_eq_sub,← distance_eq_sub,dist_piece,dist_piece]
  by_cases h₁ : a.val+i.val < s <;> by_cases h₂ : a.val+j.val < s
  · have hIA : a ≤ a+i := by change a.val ≤ (a+i).val; rw [hh,if_pos h₁]; omega
    have hJA : a ≤ a+j := by change a.val ≤ (a+j).val; rw [hh,if_pos h₂]; omega
    have hIJ : a+i < a+j := by
      change (a+i).val < (a+j).val
      rw [hh,hh,if_pos h₁,if_pos h₂]
      exact Nat.add_lt_add_left hij _
    have he := hf hIJ
    have hIA' : (f a).val ≤ (f (a+i)).val := hf.monotone hIA
    have hJA' : (f a).val ≤ (f (a+j)).val := hf.monotone hJA
    rw [if_pos hIA',if_pos hJA']
    omega
  · have hIA : a ≤ a+i := by change a.val ≤ (a+i).val; rw [hh,if_pos h₁]; omega
    have hJA : a+j < a := by change (a+j).val < a.val; rw [hh,if_neg h₂]; omega
    have hIL := (f (a+i)).isLt
    have he : (f a).val ≤ (f (a+i)).val := hf.monotone hIA
    have he' : (f (a+j)).val < (f a).val := hf hJA
    rw [if_pos he,if_neg (Nat.not_le_of_lt he')]
    omega
  · exact (h₁ (lt_trans (Nat.add_lt_add_left hij _) h₂)).elim
  · have hIA : a+i < a := by change (a+i).val < a.val; rw [hh,if_neg h₁]; omega
    have hJA : a+j < a := by change (a+j).val < a.val; rw [hh,if_neg h₂]; omega
    have hIJ : a+i < a+j := by
      change (a+i).val < (a+j).val
      rw [hh,hh,if_neg h₁,if_neg h₂]
      omega
    have he := hf hIJ
    have hIA' : (f (a+i)).val < (f a).val := hf hIA
    have hJA' : (f (a+j)).val < (f a).val := hf hJA
    rw [if_neg (Nat.not_le_of_lt hIA'),if_neg (Nat.not_le_of_lt hJA')]
    omega

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.rotate_contact_order

namespace Q23.Repair.AnnularSlit

variable {G : FiniteMultigraph} {n : ℕ} {A : AnnularPointGrid G n}
local instance (r : Fin (2*n+2)) : NeZero (A.row r).length :=
  ⟨by have := (A.row r).length_ge_two; omega⟩

/-- Rotate the physical row enumerations and the common column labels to
a distinguished pinned starting column. -/
def rotatedGrid (D : AnnularGridCoordinates A) (a : Fin (2*n+2)) :
    AnnularPointGrid G n where
  row := fun r => rotateCircle (A.row r) (D.rowIndex r a)
  rail := fun t => A.rail (a+t)
  contact := fun r t => A.contact r (a+t)
  contact_exact := by
    intro r t
    rw [rotateCircle_vertexSet]
    exact A.contact_exact r (a+t)
  contact_order := fun r r' t h => A.contact_order r r' (a+t) h
  rows_disjoint := by
    intro r r' h
    simp only [rotateCircle_vertexSet]
    exact A.rows_disjoint r r' h
  rails_disjoint := fun t t' h =>
    A.rails_disjoint _ _ (fun he => h (add_left_cancel he))

@[simp] theorem rotatedGrid_edgeSupport (D : AnnularGridCoordinates A) (a : Fin (2*n+2)) :
    (rotatedGrid D a).edgeSupport = A.edgeSupport := by
  ext e
  constructor
  · rintro (h | h)
    · obtain ⟨r,hr⟩ := Set.mem_iUnion.mp h
      exact Or.inl (Set.mem_iUnion.mpr ⟨r,by simpa [rotatedGrid] using hr⟩)
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
      exact Or.inr (Set.mem_iUnion.mpr ⟨a+t,ht⟩)
  · rintro (h | h)
    · obtain ⟨r,hr⟩ := Set.mem_iUnion.mp h
      exact Or.inl (Set.mem_iUnion.mpr ⟨r,by simpa [rotatedGrid] using hr⟩)
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
      exact Or.inr (Set.mem_iUnion.mpr ⟨t-a,by simpa [rotatedGrid] using ht⟩)

/-- Canonical coordinates after rotation. These enumerate the same actual
vertices and use the same literal strict edge union. -/
def rotateCoordinates (D : AnnularGridCoordinates A) (a : Fin (2*n+2)) :
    AnnularGridCoordinates (rotatedGrid D a) where
  rowIndex := fun r t => D.rowIndex r (a+t)-D.rowIndex r a
  rowPoint := by
    intro r t
    change (A.row r).vertex (D.rowIndex r a+(D.rowIndex r (a+t)-D.rowIndex r a)) =
      A.point r (a+t)
    simpa using D.rowPoint r (a+t)
  rowZero := by
    intro r
    change (D.rowIndex r (a+0)-D.rowIndex r a).val = 0
    simp
  rowStrict := fun r => rotate_contact_order (D.rowIndex r) (D.rowStrict r) a
  railZero := fun t => D.railZero (a+t)
  railLast := fun t => D.railLast (a+t)

/-- The prescribed pairing lemma on the coherent (possibly subdivided)
point-contact grid. The two input lists are in the same cyclic direction
read from their respective first endpoints. All output paths use exactly
the original grid's strict edge support; no prescribed matching or
contraction of subdivided paths is assumed during Menger. -/
theorem coherent_grid_prescribed_linkage (D : AnnularGridCoordinates A)
    (x y : Fin (n+1) ↪ Fin (2*n+2))
    (hx : StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (x 0) (x i.succ)))
    (hy : StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (y 0) (y i.succ))) :
    ∃ P : Fin (n+1) → GraphPath G,
      (∀ i, (P i).start = (A.rail (x i)).start ∧ (P i).finish = (A.rail (y i)).finish ∧
        (P i).edgeSet ⊆ A.edgeSupport) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  let a := x 0
  let x' : Fin (n+1) ↪ Fin (2*n+2) := ⟨fun i => x i-a,by
    intro i j h
    apply x.injective
    simpa using congrArg (fun z : Fin (2*n+2) => z+a) h⟩
  let y' : Fin (n+1) ↪ Fin (2*n+2) := ⟨fun i => y i-a,by
    intro i j h
    apply y.injective
    simpa using congrArg (fun z : Fin (2*n+2) => z+a) h⟩
  have hX₀ : x' 0 = 0 := sub_self (x 0)
  have hX : StrictMono (fun i : Fin n => (x' i.succ).val) := by
    intro i j h
    have hh := hx h
    change cycleForwardDistance (2*n+2) a (x i.succ) <
      cycleForwardDistance (2*n+2) a (x j.succ) at hh
    simpa only [x',Function.Embedding.coeFn_mk,distance_eq_sub] using hh
  have hY : StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (y' 0) (y' i.succ)) := by
    intro i j h
    have hh := hy h
    change cycleForwardDistance (2*n+2) (y 0) (y i.succ) <
      cycleForwardDistance (2*n+2) (y 0) (y j.succ) at hh
    change cycleForwardDistance (2*n+2) (y 0-a) (y i.succ-a) <
      cycleForwardDistance (2*n+2) (y 0-a) (y j.succ-a)
    simpa only [cyclic_distance_shift] using hh
  obtain ⟨P,hP,hD⟩ := normalized_prescribed_linkage
    (rotateCoordinates D a) x' y' hX₀ hX hY
  refine ⟨P,?_,hD⟩
  intro i
  have he₁ : a+x' i = x i := by change a+(x i-a)=x i; simp
  have he₂ : a+y' i = y i := by change a+(y i-a)=y i; simp
  have h := hP i
  rw [rotatedGrid_edgeSupport] at h
  change (P i).start = (A.rail (a+x' i)).start ∧ (P i).finish = (A.rail (a+y' i)).finish ∧
    (P i).edgeSet ⊆ A.edgeSupport at h
  rwa [he₁,he₂] at h

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.rotateCoordinates
#print axioms Q23.Repair.AnnularSlit.coherent_grid_prescribed_linkage
