import RepairAnnularNormalizedPin

open Set
namespace Q23.Repair.AnnularSlit

/-- Reflect cyclic coordinates while leaving the pinned starting column 0 fixed. -/
def reflectCol {s : ℕ} (i : Fin s) : Fin s :=
  if hi : i.val = 0 then i else ⟨s-i.val,by have := i.isLt; omega⟩

@[simp] theorem reflectCol_zero {s : ℕ} [NeZero s] : reflectCol (0 : Fin s) = 0 := by
  simp [reflectCol]

theorem reflectCol_val {s : ℕ} (i : Fin s) (hi : i.val ≠ 0) :
    (reflectCol i).val = s-i.val := by simp [reflectCol,hi]

@[simp] theorem reflectCol_involutive {s : ℕ} (i : Fin s) : reflectCol (reflectCol i) = i := by
  by_cases h : i.val = 0
  · simp [reflectCol,h]
  · have hi : 0 < i.val := Nat.pos_of_ne_zero h
    have hv := reflectCol_val i h
    have hn : (reflectCol i).val ≠ 0 := by have := i.isLt; omega
    apply Fin.ext
    rw [reflectCol_val _ hn,hv]
    have := i.isLt
    omega

theorem reflectCol_injective {s : ℕ} : Function.Injective (reflectCol (s := s)) := by
  intro i j h
  have h' := congrArg reflectCol h
  simpa using h'

theorem reflectCol_positive {s : ℕ} (i : Fin s) (hi : 0 < i.val) : 0 < (reflectCol i).val := by
  have := i.isLt
  rw [reflectCol_val i hi.ne']
  omega

theorem reflectCol_antitone_positive {s : ℕ} {i j : Fin s}
    (hi : 0 < i.val) (hij : i < j) : reflectCol j < reflectCol i := by
  have hj : 0 < j.val := hi.trans hij
  change (reflectCol j).val < (reflectCol i).val
  rw [reflectCol_val _ hj.ne',reflectCol_val _ hi.ne']
  have := j.isLt
  omega

private theorem reflectCol_next {s : ℕ} (hs : 0 < s) (i : Fin s) :
    reflectCol (cycleNext s hs i) = i.rev := by
  have hi := i.isLt
  by_cases h : i.val+1 < s
  · have hd : (cycleNext s hs i).val = i.val+1 := Nat.mod_eq_of_lt h
    apply Fin.ext
    rw [reflectCol_val _ (by omega),hd]
    rw [Fin.val_rev]
  · have he : i.val+1 = s := by omega
    have hz : (cycleNext s hs i).val = 0 := by
      change (i.val+1)%s = 0
      rw [he,Nat.mod_self]
    apply Fin.ext
    unfold reflectCol
    rw [dif_pos hz,hz,Fin.val_rev]
    omega

private theorem reflectCol_rev_next {s : ℕ} (hs : 0 < s) (i : Fin s) :
    cycleNext s hs i.rev = reflectCol i := by
  have h := congrArg reflectCol (reflectCol_next hs i.rev)
  simpa using h

/-- Reverse the boundary cycle's orientation but keep vertex index 0.
All original vertices and edges are retained. -/
def reverseCircle {G : FiniteMultigraph} (C : GraphCycle G) : GraphCycle G where
  length := C.length
  length_ge_two := C.length_ge_two
  vertex := fun i => C.vertex (reflectCol i)
  edge := fun i => C.edge i.rev
  vertex_injective := C.vertex_injective.comp reflectCol_injective
  edge_injective := C.edge_injective.comp Fin.rev_injective
  incidence := by
    intro i
    have H := C.incidence i.rev
    rw [reflectCol_rev_next] at H
    rw [reflectCol_next]
    exact H.elim Or.inr Or.inl

@[simp] theorem reverseCircle_vertexSet {G : FiniteMultigraph} (C : GraphCycle G) :
    (reverseCircle C).vertexSet = C.vertexSet := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨reflectCol i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨reflectCol i,by simp [reverseCircle]⟩

@[simp] theorem reverseCircle_edgeSet {G : FiniteMultigraph} (C : GraphCycle G) :
    (reverseCircle C).edgeSet = C.edgeSet := by
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev,by simp [reverseCircle]⟩

/-- Reverse all row cycles and the common column labels. Rails are the
actual same original paths. -/
def reflectedGrid {G : FiniteMultigraph} {n : ℕ} (A : AnnularPointGrid G n) :
    AnnularPointGrid G n where
  row := fun r => reverseCircle (A.row r)
  rail := fun t => A.rail (reflectCol t)
  contact := fun r t => A.contact r (reflectCol t)
  contact_exact := by
    intro r t
    rw [reverseCircle_vertexSet]
    exact A.contact_exact r (reflectCol t)
  contact_order := fun r r' t h => A.contact_order r r' (reflectCol t) h
  rows_disjoint := by
    intro r r' h
    simp only [reverseCircle_vertexSet]
    exact A.rows_disjoint r r' h
  rails_disjoint := fun t t' h =>
    A.rails_disjoint _ _ (fun he => h (reflectCol_injective he))

@[simp] theorem reflectedGrid_edgeSupport {G : FiniteMultigraph} {n : ℕ} (A : AnnularPointGrid G n) :
    (reflectedGrid A).edgeSupport = A.edgeSupport := by
  ext e
  constructor
  · rintro (h | h)
    · obtain ⟨r,hr⟩ := Set.mem_iUnion.mp h
      exact Or.inl (Set.mem_iUnion.mpr ⟨r,by simpa [reflectedGrid] using hr⟩)
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
      exact Or.inr (Set.mem_iUnion.mpr ⟨reflectCol t,ht⟩)
  · rintro (h | h)
    · obtain ⟨r,hr⟩ := Set.mem_iUnion.mp h
      exact Or.inl (Set.mem_iUnion.mpr ⟨r,by simpa [reflectedGrid] using hr⟩)
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
      exact Or.inr (Set.mem_iUnion.mpr ⟨reflectCol t,by simpa [reflectedGrid] using ht⟩)

/-- Coherence of actual contact indices survives a simultaneous reversal.
This operation does not assume an extra geometric embedding or alter
strict graph support. -/
def reflectCoordinates {G : FiniteMultigraph} {n : ℕ} {A : AnnularPointGrid G n}
    (D : AnnularGridCoordinates A) : AnnularGridCoordinates (reflectedGrid A) where
  rowIndex := fun r t => reflectCol (D.rowIndex r (reflectCol t))
  rowPoint := by
    intro r t
    change (A.row r).vertex (reflectCol (reflectCol (D.rowIndex r (reflectCol t)))) =
      A.point r (reflectCol t)
    rw [reflectCol_involutive,D.rowPoint]
  rowZero := by
    intro r
    rw [reflectCol_zero]
    have he := D.rowZero r
    change (reflectCol (D.rowIndex r 0)).val = 0
    unfold reflectCol
    rw [dif_pos he]
    exact he
  rowStrict := by
    intro r i j hij
    change reflectCol (D.rowIndex r (reflectCol i)) < reflectCol (D.rowIndex r (reflectCol j))
    have hj : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
    have hJ : 0 < (D.rowIndex r (reflectCol j)).val := by
      have hh := D.rowStrict r (show (0 : Fin (2*n+2)) < reflectCol j from reflectCol_positive j hj)
      change (D.rowIndex r 0).val < _ at hh
      rwa [D.rowZero] at hh
    by_cases hi : i.val = 0
    · have he : i = 0 := Fin.ext hi
      subst i
      rw [reflectCol_zero]
      have hZ := D.rowZero r
      change (reflectCol (D.rowIndex r 0)).val < _
      rw [show reflectCol (D.rowIndex r 0) = D.rowIndex r 0 by simp [reflectCol,hZ],hZ]
      exact reflectCol_positive _ hJ
    · exact reflectCol_antitone_positive hJ
        (D.rowStrict r (reflectCol_antitone_positive (Nat.pos_of_ne_zero hi) hij))
  railZero := fun t => D.railZero (reflectCol t)
  railLast := fun t => D.railLast (reflectCol t)

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.reflectedGrid_edgeSupport
#print axioms Q23.Repair.AnnularSlit.reflectCoordinates

namespace Q23.Repair.AnnularSlit

private theorem cycDist (s : ℕ) (a b : Fin s) :
    cycleForwardDistance s a b = if a.val ≤ b.val then b.val-a.val else b.val+s-a.val := by
  unfold cycleForwardDistance
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i h
    rw [show b.val+s-a.val = b.val-a.val+s by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

theorem cyclic_distance_reflect {s : ℕ} (a b : Fin s) (hne : a ≠ b) :
    cycleForwardDistance s (reflectCol a) (reflectCol b) =
      s-cycleForwardDistance s a b := by
  have ha := a.isLt
  have hb := b.isLt
  have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rw [cycDist,cycDist]
  by_cases ha₀ : a.val = 0 <;> by_cases hb₀ : b.val = 0
  · omega
  · rw [show reflectCol a = a by simp [reflectCol,ha₀],reflectCol_val b hb₀]
    split <;> split <;> omega
  · rw [show reflectCol b = b by simp [reflectCol,hb₀],reflectCol_val a ha₀]
    split <;> split <;> omega
  · rw [reflectCol_val a ha₀,reflectCol_val b hb₀]
    split <;> split <;> omega

/-- Reverse the list of all endpoints after index zero, keeping the pinned
first endpoint fixed. -/
def tailFlip (n : ℕ) : Fin (n+1) ↪ Fin (n+1) :=
  ⟨Fin.cases 0 (fun i => i.rev.succ),by
    intro a b e
    revert b
    refine Fin.cases ?_ (fun a => ?_) a
    · intro b
      refine Fin.cases (fun _ => rfl) (fun b he => ?_) b
      have hh := congrArg Fin.val he
      change 0 = b.rev.val+1 at hh
      omega
    · intro b
      refine Fin.cases (fun he => ?_) (fun b he => ?_) b
      · have hh := congrArg Fin.val he
        change a.rev.val+1 = 0 at hh
        omega
      · exact congrArg Fin.succ (Fin.rev_injective (Fin.succ_inj.mp he))⟩

@[simp] theorem tailFlip_zero (n : ℕ) : tailFlip n 0 = 0 := rfl
@[simp] theorem tailFlip_succ {n : ℕ} (i : Fin n) : tailFlip n i.succ = i.rev.succ := rfl
@[simp] theorem tailFlip_involutive {n : ℕ} (i : Fin (n+1)) :
    tailFlip n (tailFlip n i) = i := by
  refine Fin.cases rfl (fun j => ?_) i
  simp only [tailFlip_succ,Fin.rev_rev]

/-- Prescribed pairing for either direction of the pin arc. The outer
first selected column is normalized to zero. When the forward arc is too
long, reflect all cyclic coordinates and reverse both endpoint tails;
the underlying original graph and the set of allowed edges do not change. -/
theorem normalized_prescribed_linkage {G : FiniteMultigraph} {n : ℕ}
    {A : AnnularPointGrid G n} (D : AnnularGridCoordinates A)
    (x y : Fin (n+1) ↪ Fin (2*n+2)) (hx₀ : x 0 = 0)
    (hx : StrictMono (fun i : Fin n => (x i.succ).val))
    (hy : StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (y 0) (y i.succ))) :
    ∃ P : Fin (n+1) → GraphPath G,
      (∀ i, (P i).start = (A.rail (x i)).start ∧ (P i).finish = (A.rail (y i)).finish ∧
        (P i).edgeSet ⊆ A.edgeSupport) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  by_cases hk : (y 0).val ≤ n+1
  · exact normalized_forward_prescribed_linkage D x y hx₀ hk hx hy
  · let flip : Fin (2*n+2) ↪ Fin (2*n+2) := ⟨reflectCol,reflectCol_injective⟩
    let x' := (tailFlip n).trans (x.trans flip)
    let y' := (tailFlip n).trans (y.trans flip)
    have hx' (i) : x' i = reflectCol (x (tailFlip n i)) := rfl
    have hy' (i) : y' i = reflectCol (y (tailFlip n i)) := rfl
    have hposₓ (i : Fin n) : 0 < (x i.succ).val := by
      by_contra! hn
      have he : x i.succ = x 0 := Fin.ext (by rw [hx₀]; simpa using Nat.eq_zero_of_le_zero hn)
      have hh := congrArg Fin.val (x.injective he)
      change i.val+1 = 0 at hh
      omega
    have hneqᵧ (i : Fin n) : y 0 ≠ y i.succ := by
      intro he
      have hh := congrArg Fin.val (y.injective he)
      change 0 = i.val+1 at hh
      omega
    have hX₀ : x' 0 = 0 := by rw [hx',tailFlip_zero,hx₀,reflectCol_zero]
    have hY₀ : (y' 0).val ≤ n+1 := by
      rw [hy',tailFlip_zero,reflectCol_val _ (by omega)]
      omega
    have hX : StrictMono (fun i : Fin n => (x' i.succ).val) := by
      intro i j h
      change (x' i.succ).val < (x' j.succ).val
      rw [hx',hx',tailFlip_succ,tailFlip_succ]
      exact reflectCol_antitone_positive (hposₓ j.rev) (hx (Fin.rev_lt_rev.mpr h))
    have hY : StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (y' 0) (y' i.succ)) := by
      intro i j h
      change cycleForwardDistance (2*n+2) (y' 0) (y' i.succ) <
        cycleForwardDistance (2*n+2) (y' 0) (y' j.succ)
      rw [hy',hy',hy',tailFlip_zero,tailFlip_succ,tailFlip_succ,
        cyclic_distance_reflect _ _ (hneqᵧ _),cyclic_distance_reflect _ _ (hneqᵧ _)]
      have hr := hy (Fin.rev_lt_rev.mpr h)
      change cycleForwardDistance (2*n+2) (y 0) (y j.rev.succ) <
        cycleForwardDistance (2*n+2) (y 0) (y i.rev.succ) at hr
      have hbound : cycleForwardDistance (2*n+2) (y 0) (y i.rev.succ) < 2*n+2 :=
        Nat.mod_lt _ (by omega)
      omega
    obtain ⟨P,hP,hD⟩ := normalized_forward_prescribed_linkage
      (reflectCoordinates D) x' y' hX₀ hY₀ hX hY
    refine ⟨(fun i => P (tailFlip n i)),?_,?_⟩
    · intro i
      have H := hP (tailFlip n i)
      simp only [hx',hy',tailFlip_involutive,reflectedGrid_edgeSupport] at H
      simpa only [reflectedGrid,reflectCol_involutive] using H
    · intro i j h
      exact hD _ _ (fun he => h ((tailFlip n).injective he))

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.cyclic_distance_reflect
#print axioms Q23.Repair.AnnularSlit.normalized_prescribed_linkage
