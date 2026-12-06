import RepairUniformSupplyWindow

namespace Q23.Repair

/-- The actual coarse square, starting at its southwest corner and walking
counterclockwise. Each corner occurs exactly once. -/
def uniformSupplyCoarseRing (r : ℕ) (k : Fin (8*r)) : Vertex :=
  let x : ℤ := r
  let i : ℤ := k.val
  if k.val < 2*r then (i-x,-x)
  else if k.val < 4*r then (x,i-3*x)
  else if k.val < 6*r then (5*x-i,x)
  else (-x,7*x-i)

theorem uniformSupplyCoarseRing_injective (r : ℕ) :
    Function.Injective (uniformSupplyCoarseRing r) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  unfold uniformSupplyCoarseRing at hij
  dsimp only at hij
  split_ifs at hij with h₁ h₂ h₃ h₄ h₅ h₆
  all_goals
    have e₁ := congrArg Prod.fst hij
    have e₂ := congrArg Prod.snd hij
    simp only [Prod.fst,Prod.snd] at e₁ e₂
    apply Fin.ext
    omega

theorem uniformSupplyCoarseRing_bounds (r : ℕ) (k : Fin (8*r)) :
    let v := uniformSupplyCoarseRing r k
    (-(r:ℤ) ≤ v.1 ∧ v.1 ≤ r) ∧ (-(r:ℤ) ≤ v.2 ∧ v.2 ≤ r) ∧
      (v.1 = r ∨ v.1 = -(r:ℤ) ∨ v.2 = r ∨ v.2 = -(r:ℤ)) := by
  have hk := k.isLt
  unfold uniformSupplyCoarseRing
  dsimp only
  split_ifs <;> simp only [Prod.fst,Prod.snd]
  all_goals
    refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_⟩
    simp

private theorem uniformSupplyCoarseRing_step (r : ℕ) (hr : 0 < r) (i j : Fin (8*r))
    (hstep : j.val = i.val+1 ∨ (j.val = 0 ∧ i.val+1 = 8*r)) :
    let p := uniformSupplyCoarseRing r i
    let q := uniformSupplyCoarseRing r j
    (p.1-q.1 = 1 ∧ p.2=q.2) ∨ (p.1-q.1 = -1 ∧ p.2=q.2) ∨
    (p.1=q.1 ∧ p.2-q.2 = 1) ∨ (p.1=q.1 ∧ p.2-q.2 = -1) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold uniformSupplyCoarseRing
  dsimp only
  rcases hstep with hStep|⟨hZero,hLast⟩
  all_goals
    split_ifs <;> simp only [Prod.fst,Prod.snd]
  all_goals (try simp) <;> omega

theorem uniformSupplyCoarseRing_adjacent (r : ℕ) (hr : 0 < r) (k : Fin (8*r)) :
    latticeAdj (uniformSupplyCoarseRing r k)
      (uniformSupplyCoarseRing r (cycleNext (8*r) (by omega) k)) := by
  have hk := k.isLt
  let j := cycleNext (8*r) (by omega) k
  change latticeAdj (uniformSupplyCoarseRing r k) (uniformSupplyCoarseRing r j)
  have hj : j.val = (k.val+1) % (8*r) := rfl
  have hNext : j.val = k.val+1 ∨ (j.val = 0 ∧ k.val+1 = 8*r) := by
    by_cases h : k.val+1 < 8*r
    · exact Or.inl (hj.trans (Nat.mod_eq_of_lt h))
    · have h' : k.val+1 = 8*r := by omega
      exact Or.inr ⟨by rw [hj,h',Nat.mod_self],h'⟩
  have hd := uniformSupplyCoarseRing_step r hr k j hNext
  unfold latticeAdj
  rcases hd with ⟨h,e⟩|⟨h,e⟩|⟨e,h⟩|⟨e,h⟩
  all_goals simp [h,e]

/-- Literal horizontal rail at height `y`, oriented outer to inner. -/
def uniformSupplyCoarseRail (a b : ℕ) (y : ℤ) (k : Fin (b-a+1)) : Vertex :=
  ((b:ℤ)-k.val,y)

theorem uniformSupplyCoarseRail_injective (a b : ℕ) (y : ℤ) :
    Function.Injective (uniformSupplyCoarseRail a b y) := by
  intro i j h
  have h' := congrArg Prod.fst h
  change (b:ℤ)-i.val = (b:ℤ)-j.val at h'
  apply Fin.ext
  omega

theorem uniformSupplyCoarseRail_adjacent (a b : ℕ) (y : ℤ) (k : Fin (b-a)) :
    latticeAdj (uniformSupplyCoarseRail a b y k.castSucc)
      (uniformSupplyCoarseRail a b y k.succ) := by
  unfold uniformSupplyCoarseRail latticeAdj
  simp

theorem uniformSupplyCoarseRail_fst_bounds (a b : ℕ) (hab : a ≤ b)
    (y : ℤ) (k : Fin (b-a+1)) :
    (a:ℤ) ≤ (uniformSupplyCoarseRail a b y k).1 ∧
      (uniformSupplyCoarseRail a b y k).1 ≤ b := by
  have hk := k.isLt
  change (a:ℤ) ≤ (b:ℤ)-k.val ∧ (b:ℤ)-k.val ≤ b
  omega

/-- East-side rail/circle contact is exactly the one noncorner coarse site.
This is equality of actual lattice vertices, not of a label alone. -/
theorem uniformSupplyCoarse_cross_exact (a r b : ℕ) (har : a ≤ r) (hrb : r ≤ b)
    (ha : 0 < a) (y : ℕ) (hy : y < a) :
    Set.range (uniformSupplyCoarseRing r) ∩ Set.range (uniformSupplyCoarseRail a b y) =
      {((r:ℤ),(y:ℤ))} := by
  ext z
  constructor
  · rintro ⟨⟨i,hir⟩,⟨j,hjr⟩⟩
    have hb := uniformSupplyCoarseRing_bounds r i
    dsimp only at hb
    rw [hir] at hb
    have ha' := uniformSupplyCoarseRail_fst_bounds a b (har.trans hrb) (y:ℤ) j
    rw [hjr] at ha'
    have hz₂ : z.2 = (y:ℤ) := congrArg Prod.snd hjr.symm
    have hz₁ : z.1 = (r:ℤ) := by rcases hb.2.2 with h|h|h|h <;> omega
    exact Prod.ext hz₁ hz₂
  · intro hz
    have hz' : z = ((r:ℤ),(y:ℤ)) := hz
    subst z
    let k : Fin (8*r) := ⟨3*r+y,by omega⟩
    let j : Fin (b-a+1) := ⟨b-r,by omega⟩
    refine ⟨⟨k,?_⟩,⟨j,?_⟩⟩
    · unfold uniformSupplyCoarseRing
      dsimp only [k]
      rw [if_neg (by omega),if_pos (by omega)]
      apply Prod.ext <;> simp only [Prod.fst,Prod.snd]
      omega
    · apply Prod.ext
      · change (b:ℤ) - ((b-r:ℕ):ℤ) = r
        omega
      · rfl

theorem uniformSupplyCoarse_rings_disjoint {r s : ℕ} (h : r ≠ s) :
    Disjoint (Set.range (uniformSupplyCoarseRing r)) (Set.range (uniformSupplyCoarseRing s)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,hi⟩ ⟨j,hj⟩
  have a := uniformSupplyCoarseRing_bounds r i
  have b := uniformSupplyCoarseRing_bounds s j
  dsimp only at a b
  rw [hi] at a
  rw [hj] at b
  rcases a.2.2 with ha|ha|ha|ha <;> rcases b.2.2 with hb|hb|hb|hb <;> omega

theorem uniformSupplyCoarse_rails_disjoint (a b : ℕ) {y z : ℤ} (h : y ≠ z) :
    Disjoint (Set.range (uniformSupplyCoarseRail a b y)) (Set.range (uniformSupplyCoarseRail a b z)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨i,hi⟩ ⟨j,hj⟩
  exact h (congrArg Prod.snd (hi.trans hj.symm))

end Q23.Repair
#print axioms Q23.Repair.uniformSupplyCoarseRing_injective
#print axioms Q23.Repair.uniformSupplyCoarseRing_adjacent
#print axioms Q23.Repair.uniformSupplyCoarseRail_adjacent
#print axioms Q23.Repair.uniformSupplyCoarse_cross_exact
#print axioms Q23.Repair.uniformSupplyCoarse_rings_disjoint
#print axioms Q23.Repair.uniformSupplyCoarse_rails_disjoint
