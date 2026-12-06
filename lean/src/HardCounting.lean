import Defs

/-! Counting statements for the actual rooted self-avoiding walks and unoriented
square-lattice edges of `Q23Defs`.  Adapted and revalidated in lean_new; no extendability of an
arbitrary self-avoiding walk is assumed. -/

namespace Q23

/-- The four possible coordinate moves, obtained directly from ℓ¹ adjacency. -/
private theorem foundationP2_neighbors_explicit (x : Vertex) :
    {y : Vertex | latticeAdj x y} =
      {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)} := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h₁n : Int.natAbs (x.1 - y.1) ≤ 1 := by unfold latticeAdj at h; omega
    have h₂n : Int.natAbs (x.2 - y.2) ≤ 1 := by unfold latticeAdj at h; omega
    have h₁ : |x.1 - y.1| ≤ (1 : ℤ) := by
      have hc : (Int.natAbs (x.1 - y.1) : ℤ) ≤ 1 := by exact_mod_cast h₁n
      simpa only [Int.natCast_natAbs] using hc
    have h₂ : |x.2 - y.2| ≤ (1 : ℤ) := by
      have hc : (Int.natAbs (x.2 - y.2) : ℤ) ≤ 1 := by exact_mod_cast h₂n
      simpa only [Int.natCast_natAbs] using hc
    have h₁b := abs_le.mp h₁
    have h₂b := abs_le.mp h₂
    have hz : x.1 = y.1 ∨ x.2 = y.2 := by
      have hz' : Int.natAbs (x.1 - y.1) = 0 ∨ Int.natAbs (x.2 - y.2) = 0 := by
        unfold latticeAdj at h
        omega
      simpa only [Int.natAbs_eq_zero, sub_eq_zero] using hz'
    have hne : x ≠ y := by
      intro he
      subst y
      norm_num [latticeAdj] at h
    have hne' : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_contra hc
      push_neg at hc
      exact hne (Prod.ext hc.1 hc.2)
    rcases hz with hx | hy
    · by_cases hp : x.2 < y.2
      · right; right; left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
      · right; right; right; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
    · by_cases hp : x.1 < y.1
      · left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
      · right; left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [latticeAdj, show x.1 - (x.1 + 1) = -1 by omega,
        show x.1 - (x.1 - 1) = 1 by omega,
        show x.2 - (x.2 + 1) = -1 by omega,
        show x.2 - (x.2 - 1) = 1 by omega]

/-- CG: the real lattice has four neighbours. -/
theorem foundationP2_neighbors_finite (x : Vertex) :
    {y : Vertex | latticeAdj x y}.Finite := by
  rw [foundationP2_neighbors_explicit]
  exact Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))

theorem foundationP2_neighbors_ncard (x : Vertex) :
    {y : Vertex | latticeAdj x y}.ncard = 4 := by
  rw [foundationP2_neighbors_explicit]
  have h₁ : (x.1 + 1, x.2) ∉ ({(x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)} : Set Vertex) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
    omega
  have h₂ : (x.1 - 1, x.2) ∉ ({(x.1, x.2 + 1), (x.1, x.2 - 1)} : Set Vertex) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
    omega
  have h₃ : (x.1, x.2 + 1) ∉ ({(x.1, x.2 - 1)} : Set Vertex) := by
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  rw [Set.ncard_insert_of_notMem h₁, Set.ncard_insert_of_notMem h₂,
    Set.ncard_insert_of_notMem h₃, Set.ncard_singleton]

theorem foundationP2_forward_neighbors_ncard (x prev : Vertex)
    (hprev : latticeAdj x prev) :
    {y : Vertex | latticeAdj x y ∧ y ≠ prev}.ncard ≤ 3 := by
  have hs : ({prev} : Set Vertex) ⊆ {y : Vertex | latticeAdj x y} := by
    simpa only [Set.singleton_subset_iff, Set.mem_setOf_eq] using hprev
  have heq : {y : Vertex | latticeAdj x y ∧ y ≠ prev} =
      {y : Vertex | latticeAdj x y} \ {prev} := by
    ext y
    simp
  rw [heq, Set.ncard_sdiff hs, foundationP2_neighbors_ncard, Set.ncard_singleton]

theorem foundationP2_saw_card_one (v : Vertex) :
    Fintype.card (SAW v 1) ≤ 4 := by
  classical
  let S : Set Vertex := {y | latticeAdj v y}
  letI : Fintype S := (foundationP2_neighbors_finite v).fintype
  let f : SAW v 1 → S := fun γ =>
    ⟨γ.vertices (Fin.last 1), by
      have h := γ.adjacent (0 : Fin 1)
      simpa [S, γ.start] using h⟩
  have hf : Function.Injective f := by
    intro γ δ he
    have hlast : γ.vertices (Fin.last 1) = δ.vertices (Fin.last 1) :=
      congrArg Subtype.val he
    have hv : γ.vertices = δ.vertices := by
      funext i
      fin_cases i
      · exact γ.start.trans δ.start.symm
      · exact hlast
    cases γ with
    | mk γv γs γa γi =>
      cases δ with
      | mk δv δs δa δi =>
        dsimp at hv
        cases hv
        rfl
  calc
    Fintype.card (SAW v 1) ≤ Fintype.card S := Fintype.card_le_of_injective f hf
    _ = 4 := by rw [Set.fintypeCard_eq_ncard]; exact foundationP2_neighbors_ncard v

theorem foundationP2_saw_card_succ (v : Vertex) (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (SAW v (n + 1)) ≤ 3 * Fintype.card (SAW v n) := by
  classical
  let prev : Fin (n + 1) := ⟨n - 1, by omega⟩
  let S (δ : SAW v n) : Set Vertex :=
    {y | latticeAdj (δ.vertices (Fin.last n)) y ∧ y ≠ δ.vertices prev}
  letI (δ : SAW v n) : Fintype (S δ) :=
    ((foundationP2_neighbors_finite (δ.vertices (Fin.last n))).subset
      (by intro y hy; exact hy.1)).fintype
  have hS (δ : SAW v n) : Fintype.card (S δ) ≤ 3 := by
    rw [Set.fintypeCard_eq_ncard]
    let k : Fin n := ⟨n - 1, by omega⟩
    have hk₁ : k.castSucc = prev := by
      apply Fin.ext
      simp [k, prev]
    have hk₂ : k.succ = Fin.last n := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_last]
      dsimp [k]
      omega
    have ha' : latticeAdj (δ.vertices prev) (δ.vertices (Fin.last n)) := by
      have ha := δ.adjacent k
      rwa [hk₁, hk₂] at ha
    have hprev : latticeAdj (δ.vertices (Fin.last n)) (δ.vertices prev) := by
      unfold latticeAdj at ha' ⊢
      rw [show (δ.vertices (Fin.last n)).1 - (δ.vertices prev).1 =
          -((δ.vertices prev).1 - (δ.vertices (Fin.last n)).1) by omega,
        show (δ.vertices (Fin.last n)).2 - (δ.vertices prev).2 =
          -((δ.vertices prev).2 - (δ.vertices (Fin.last n)).2) by omega,
        Int.natAbs_neg, Int.natAbs_neg]
      exact ha'
    exact foundationP2_forward_neighbors_ncard _ _ hprev
  let code : SAW v (n + 1) → (Σ δ : SAW v n, S δ) := fun γ =>
    ⟨sawPrefix γ (Nat.le_succ n),
      ⟨γ.vertices (Fin.last (n + 1)), by
        constructor
        · have ha := γ.adjacent (Fin.last n)
          exact ha
        · intro he
          have he' := γ.injective he
          have hv := congrArg Fin.val he'
          simp only [Fin.val_last, Fin.val_castLE] at hv
          dsimp [prev] at hv
          omega⟩⟩
  have hcode : Function.Injective code := by
    intro γ δ he
    have hp := congrArg Sigma.fst he
    have hl := congrArg (fun t : (Σ δ : SAW v n, S δ) => t.2.val) he
    have hv : γ.vertices = δ.vertices := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hl
      · have hj := congrFun (congrArg SAW.vertices hp) j
        exact hj
    cases γ with
    | mk γv γs γa γi =>
      cases δ with
      | mk δv δs δa δi =>
        dsimp at hv
        cases hv
        rfl
  calc
    Fintype.card (SAW v (n + 1)) ≤ Fintype.card (Σ δ : SAW v n, S δ) :=
      Fintype.card_le_of_injective code hcode
    _ = ∑ δ : SAW v n, Fintype.card (S δ) := Fintype.card_sigma
    _ ≤ ∑ _δ : SAW v n, 3 := Finset.sum_le_sum (by intro δ _; exact hS δ)
    _ = 3 * Fintype.card (SAW v n) := by simp [Nat.mul_comm]

/-- CP: discard the final step; no short-walk extendability is asserted. -/
theorem foundationP2_sigma_succ (ω : Environment) (v : Vertex)
    (n : ℕ) (hn : 1 ≤ n) :
    sigma ω v (n + 1) ≤ 3 * sigma ω v n := by
  classical
  let O (k : ℕ) := {γ : SAW v k // isOpenWalk ω γ}
  let prev : Fin (n + 1) := ⟨n - 1, by omega⟩
  let S (δ : O n) : Set Vertex :=
    {y | latticeAdj (δ.val.vertices (Fin.last n)) y ∧ y ≠ δ.val.vertices prev}
  letI (δ : O n) : Fintype (S δ) :=
    ((foundationP2_neighbors_finite (δ.val.vertices (Fin.last n))).subset
      (by intro y hy; exact hy.1)).fintype
  have hS (δ : O n) : Fintype.card (S δ) ≤ 3 := by
    rw [Set.fintypeCard_eq_ncard]
    let k : Fin n := ⟨n - 1, by omega⟩
    have hk₁ : k.castSucc = prev := by
      apply Fin.ext
      simp [k, prev]
    have hk₂ : k.succ = Fin.last n := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_last]
      dsimp [k]
      omega
    have ha' : latticeAdj (δ.val.vertices prev) (δ.val.vertices (Fin.last n)) := by
      have ha := δ.val.adjacent k
      rwa [hk₁, hk₂] at ha
    have hprev : latticeAdj (δ.val.vertices (Fin.last n)) (δ.val.vertices prev) := by
      unfold latticeAdj at ha' ⊢
      rw [show (δ.val.vertices (Fin.last n)).1 - (δ.val.vertices prev).1 =
          -((δ.val.vertices prev).1 - (δ.val.vertices (Fin.last n)).1) by omega,
        show (δ.val.vertices (Fin.last n)).2 - (δ.val.vertices prev).2 =
          -((δ.val.vertices prev).2 - (δ.val.vertices (Fin.last n)).2) by omega,
        Int.natAbs_neg, Int.natAbs_neg]
      exact ha'
    exact foundationP2_forward_neighbors_ncard _ _ hprev
  let code : O (n + 1) → (Σ δ : O n, S δ) := fun γ =>
    ⟨⟨sawPrefix γ.val (Nat.le_succ n),
      sawPrefix_open ω γ.val (Nat.le_succ n) γ.property⟩,
      ⟨γ.val.vertices (Fin.last (n + 1)), by
        constructor
        · have ha := γ.val.adjacent (Fin.last n)
          exact ha
        · intro he
          have he' := γ.val.injective he
          have hv := congrArg Fin.val he'
          simp only [Fin.val_last, Fin.val_castLE] at hv
          dsimp [prev] at hv
          omega⟩⟩
  have hcode : Function.Injective code := by
    intro ⟨γ, hγ⟩ ⟨δ, hδ⟩ he
    apply Subtype.ext
    have hp := congrArg (fun t : (Σ δ : O n, S δ) => t.1.val) he
    have hl := congrArg (fun t : (Σ δ : O n, S δ) => t.2.val) he
    have hv : γ.vertices = δ.vertices := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hl
      · have hj := congrFun (congrArg SAW.vertices hp) j
        exact hj
    cases γ with
    | mk γv γs γa γi =>
      cases δ with
      | mk δv δs δa δi =>
        dsimp at hv
        cases hv
        rfl
  calc
    sigma ω v (n + 1) = Fintype.card (O (n + 1)) := by
      simp [sigma, O, Fintype.card_subtype]
    _ ≤ Fintype.card (Σ δ : O n, S δ) := Fintype.card_le_of_injective code hcode
    _ = ∑ δ : O n, Fintype.card (S δ) := Fintype.card_sigma
    _ ≤ ∑ _δ : O n, 3 := Finset.sum_le_sum (by intro δ _; exact hS δ)
    _ = 3 * Fintype.card (O n) := by simp [Nat.mul_comm]
    _ = 3 * sigma ω v n := by simp [sigma, O, Fintype.card_subtype]

/-- CU: equal used edges force the next vertex once the earlier vertices agree. -/
theorem foundationP2_same_edges_next {v : Vertex} {n : ℕ}
    (γ η : SAW v n) (hE : walkEdges γ = walkEdges η) (i : Fin n)
    (hp : ∀ j : Fin (n + 1), j.val ≤ i.val → γ.vertices j = η.vertices j) :
    γ.vertices i.succ = η.vertices i.succ := by
  classical
  have hcur : γ.vertices i.castSucc = η.vertices i.castSucc :=
    hp i.castSucc (by simp)
  have he : edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i) ∈
      walkEdges η := by
    rw [← hE]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp he
  have heq : s(η.vertices k.castSucc, η.vertices k.succ) =
      s(γ.vertices i.castSucc, γ.vertices i.succ) := congrArg Subtype.val hk
  rcases Sym2.eq_iff.mp heq with ⟨hk₁, hk₂⟩ | ⟨hk₁, hk₂⟩
  · have hki : k = i := by
      have h := η.injective (hk₁.trans hcur)
      apply Fin.ext
      simpa only [Fin.val_castSucc] using congrArg Fin.val h
    subst k
    exact hk₂.symm
  · have hki := η.injective (hk₂.trans hcur)
    have hki_val := congrArg Fin.val hki
    simp only [Fin.val_succ, Fin.val_castSucc] at hki_val
    have hpk : γ.vertices k.castSucc = η.vertices k.castSucc :=
      hp k.castSucc (by simp only [Fin.val_castSucc]; omega)
    have hcontra := γ.injective (hpk.trans hk₁)
    have hcontra_val := congrArg Fin.val hcontra
    simp only [Fin.val_castSucc, Fin.val_succ] at hcontra_val
    omega

theorem foundationP2_same_edges_vertices {v : Vertex} {n : ℕ}
    (γ η : SAW v n) (hE : walkEdges γ = walkEdges η) :
    γ.vertices = η.vertices := by
  have hprefix : ∀ i : Fin (n + 1), ∀ j : Fin (n + 1),
      j.val ≤ i.val → γ.vertices j = η.vertices j := by
    intro i
    induction i using Fin.induction with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by
        apply Fin.ext
        simp only [Fin.val_zero] at hj ⊢
        omega
      subst j
      exact γ.start.trans η.start.symm
    | succ i ih =>
      intro j hj
      by_cases hji : j.val ≤ i.val
      · apply ih j
        simpa only [Fin.val_castSucc] using hji
      · have hj' : j = i.succ := by
          apply Fin.ext
          simp only [Fin.val_succ] at hj ⊢
          omega
        subst j
        apply foundationP2_same_edges_next γ η hE i
        intro k hk
        apply ih k
        simpa only [Fin.val_castSucc] using hk
  funext j
  exact hprefix j j (le_refl _)

/-- CB: horizontal and remaining (vertical) physical unoriented edges. -/
def foundationP2_horizontalEdges (v : Vertex) (n : ℕ) : Set Edge :=
  {e | e ∈ innerEdges (box v (n : ℝ)) ∧
    ∃ x y : Vertex, e.val = s(x,y) ∧ x.2 = y.2}

private theorem cb_box_iff (v x : Vertex) (n : ℕ) :
    x ∈ box v (n : ℝ) ↔
      v.1 - (n : ℤ) ≤ x.1 ∧ x.1 ≤ v.1 + (n : ℤ) ∧
      v.2 - (n : ℤ) ≤ x.2 ∧ x.2 ≤ v.2 + (n : ℤ) := by
  constructor
  · intro h
    have h₁ : |x.1 - v.1| ≤ (n : ℤ) := by exact_mod_cast h.1
    have h₂ : |x.2 - v.2| ≤ (n : ℤ) := by exact_mod_cast h.2
    have h₁' := abs_le.mp h₁
    have h₂' := abs_le.mp h₂
    omega
  · intro h
    have h₁ : |x.1 - v.1| ≤ (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have h₂ : |x.2 - v.2| ≤ (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    change |(x.1 : ℝ) - (v.1 : ℝ)| ≤ (n : ℝ) ∧
      |(x.2 : ℝ) - (v.2 : ℝ)| ≤ (n : ℝ)
    constructor <;> exact_mod_cast (by first | exact h₁ | exact h₂)

private theorem cb_adj_symm {x y : Vertex} (h : latticeAdj x y) : latticeAdj y x := by
  unfold latticeAdj at *
  simpa only [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, Int.natAbs_neg] using h

private theorem cb_adj_of_edge (e : Edge) (x y : Vertex) (h : e.val = s(x,y)) :
    latticeAdj x y := by
  obtain ⟨a, b, hab, he⟩ := e.property
  have hh : s(a,b) = s(x,y) := he.symm.trans h
  rcases Sym2.eq_iff.mp hh with hxy | hyx
  · rcases hxy with ⟨rfl, rfl⟩
    exact hab
  · rcases hyx with ⟨rfl, rfl⟩
    exact cb_adj_symm hab

private def cb_horiz (p : Vertex) : Edge :=
  edgeOfAdjacent p (p.1 + 1, p.2) (by simp [latticeAdj])

private def cb_domain (v : Vertex) (n : ℕ) : Set Vertex :=
  (Set.Ico (v.1 - (n : ℤ)) (v.1 + (n : ℤ))).prod
    (Set.Icc (v.2 - (n : ℤ)) (v.2 + (n : ℤ)))

private theorem cb_horiz_injective : Function.Injective cb_horiz := by
  intro p q h
  have h' : s(p, (p.1 + 1, p.2)) = s(q, (q.1 + 1, q.2)) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h' with hh | hh
  · exact hh.1
  · have h₁ := congrArg Prod.fst hh.1
    have h₂ := congrArg Prod.fst hh.2
    simp only at h₁ h₂
    omega

private theorem cb_horiz_image (v : Vertex) (n : ℕ) :
    foundationP2_horizontalEdges v n = cb_horiz '' cb_domain v n := by
  ext e
  constructor
  · rintro ⟨he, x, y, hxy, hy⟩
    have hxbox : x ∈ box v (n : ℝ) := he x (by rw [hxy]; simp)
    have hybox : y ∈ box v (n : ℝ) := he y (by rw [hxy]; simp)
    have hx := (cb_box_iff v x n).mp hxbox
    have hy' := (cb_box_iff v y n).mp hybox
    have ha := cb_adj_of_edge e x y hxy
    have hd : Int.natAbs (x.1 - y.1) = 1 := by simpa [latticeAdj, hy] using ha
    have hd' : |x.1 - y.1| = (1 : ℤ) := by
      have hz : ((x.1 - y.1).natAbs : ℤ) = 1 := by exact_mod_cast hd
      simpa only [Int.natCast_natAbs] using hz
    by_cases horder : x.1 ≤ y.1
    · have hsub : x.1 - y.1 ≤ 0 := by omega
      rw [abs_of_nonpos hsub] at hd'
      have hstep : y = (x.1 + 1, x.2) := by
        apply Prod.ext <;> simp_all <;> omega
      refine ⟨x, ?_, ?_⟩
      · change (v.1 - (n : ℤ) ≤ x.1 ∧ x.1 < v.1 + (n : ℤ)) ∧
          (v.2 - (n : ℤ) ≤ x.2 ∧ x.2 ≤ v.2 + (n : ℤ))
        have hh := congrArg Prod.fst hstep
        simp only [Prod.fst] at hh
        omega
      · apply Subtype.ext
        simpa [cb_horiz, edgeOfAdjacent, hstep] using hxy.symm
    · have hsub : 0 ≤ x.1 - y.1 := by omega
      rw [abs_of_nonneg hsub] at hd'
      have hstep : x = (y.1 + 1, y.2) := by
        apply Prod.ext <;> simp_all <;> omega
      refine ⟨y, ?_, ?_⟩
      · change (v.1 - (n : ℤ) ≤ y.1 ∧ y.1 < v.1 + (n : ℤ)) ∧
          (v.2 - (n : ℤ) ≤ y.2 ∧ y.2 ≤ v.2 + (n : ℤ))
        have hh := congrArg Prod.fst hstep
        simp only [Prod.fst] at hh
        omega
      · apply Subtype.ext
        simpa [cb_horiz, edgeOfAdjacent, hstep, Sym2.eq_swap] using hxy.symm
  · rintro ⟨p, hp, rfl⟩
    change (v.1 - (n : ℤ) ≤ p.1 ∧ p.1 < v.1 + (n : ℤ)) ∧
      (v.2 - (n : ℤ) ≤ p.2 ∧ p.2 ≤ v.2 + (n : ℤ)) at hp
    constructor
    · intro z hz
      change z ∈ s(p, (p.1 + 1, p.2)) at hz
      simp only [Sym2.mem_iff] at hz
      rcases hz with hz | hz
      · rw [hz]
        apply (cb_box_iff v p n).mpr
        omega
      · rw [hz]
        apply (cb_box_iff v (p.1 + 1, p.2) n).mpr
        simp only [Prod.fst, Prod.snd]
        omega
    · exact ⟨p, (p.1 + 1, p.2), rfl, rfl⟩

theorem foundationP2_horizontal_ncard (v : Vertex) (n : ℕ) :
    (foundationP2_horizontalEdges v n).ncard = 2 * n * (2 * n + 1) := by
  rw [cb_horiz_image, Set.ncard_image_of_injective _ cb_horiz_injective]
  rw [show (cb_domain v n).ncard =
    (Set.Ico (v.1 - (n : ℤ)) (v.1 + (n : ℤ))).ncard *
    (Set.Icc (v.2 - (n : ℤ)) (v.2 + (n : ℤ))).ncard from
      @Set.ncard_prod ℤ ℤ _ _]
  rw [← Finset.coe_Ico, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Int.card_Ico, Int.card_Icc]
  have h₁ : (v.1 + (n : ℤ) - (v.1 - (n : ℤ))).toNat = 2 * n := by omega
  have h₂ : (v.2 + (n : ℤ) + 1 - (v.2 - (n : ℤ))).toNat = 2 * n + 1 := by omega
  rw [h₁, h₂]

private def cb_swapEdge (e : Edge) : Edge :=
  ⟨Sym2.map Prod.swap e.val, by
    obtain ⟨x, y, h, he⟩ := e.property
    refine ⟨x.swap, y.swap, ?_, ?_⟩
    · simpa [latticeAdj, add_comm] using h
    · rw [he]
      rfl⟩

private theorem cb_swap_swap (e : Edge) : cb_swapEdge (cb_swapEdge e) = e := by
  apply Subtype.ext
  change Sym2.map Prod.swap (Sym2.map Prod.swap e.val) = e.val
  rw [Sym2.map_map]
  change Sym2.map (fun x : Vertex => x) e.val = e.val
  exact congrFun Sym2.map_id' e.val

private theorem cb_swap_box (v x : Vertex) (n : ℕ) :
    x.swap ∈ box v.swap (n : ℝ) ↔ x ∈ box v (n : ℝ) := by
  rw [cb_box_iff, cb_box_iff]
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

private theorem cb_swap_inner (v : Vertex) (n : ℕ) (e : Edge) :
    cb_swapEdge e ∈ innerEdges (box v.swap (n : ℝ)) ↔
      e ∈ innerEdges (box v (n : ℝ)) := by
  constructor
  · intro h x hx
    have hx' : x.swap ∈ (cb_swapEdge e).val := by
      change x.swap ∈ Sym2.map Prod.swap e.val
      exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
    exact (cb_swap_box v x n).mp (h x.swap hx')
  · intro h z hz
    change z ∈ Sym2.map Prod.swap e.val at hz
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hz
    exact (cb_swap_box v x n).mpr (h x hx)

private theorem cb_swap_axis (e : Edge) :
    (∃ x y : Vertex, (cb_swapEdge e).val = s(x,y) ∧ x.2 = y.2) ↔
      (∃ x y : Vertex, e.val = s(x,y) ∧ x.1 = y.1) := by
  constructor
  · rintro ⟨x, y, hxy, h⟩
    refine ⟨x.swap, y.swap, ?_, h⟩
    have hm := congrArg (Sym2.map (Prod.swap : Vertex → Vertex)) hxy
    change (cb_swapEdge (cb_swapEdge e)).val = s(x.swap,y.swap) at hm
    simpa only [cb_swap_swap] using hm
  · rintro ⟨x, y, hxy, h⟩
    refine ⟨x.swap, y.swap, ?_, h⟩
    have hm := congrArg (Sym2.map (Prod.swap : Vertex → Vertex)) hxy
    change (cb_swapEdge e).val = s(x.swap,y.swap) at hm
    exact hm

private theorem cb_axis_classification (e : Edge) :
    (∃ x y : Vertex, e.val = s(x,y) ∧ x.1 = y.1) ↔
      ¬ (∃ x y : Vertex, e.val = s(x,y) ∧ x.2 = y.2) := by
  obtain ⟨x, y, ha, he⟩ := e.property
  have hc (a b : Vertex) (hab : e.val = s(a,b)) :
      (a.1 = b.1 ↔ x.1 = y.1) ∧ (a.2 = b.2 ↔ x.2 = y.2) := by
    rcases Sym2.eq_iff.mp (he.symm.trans hab) with h | h
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rcases h with ⟨rfl, rfl⟩
      simp [eq_comm]
  have hnot : ¬ (x.1 = y.1 ∧ x.2 = y.2) := by
    rintro ⟨h₁, h₂⟩
    simp [latticeAdj, h₁, h₂] at ha
  have hor : x.1 = y.1 ∨ x.2 = y.2 := by
    by_contra h
    push_neg at h
    have h₁ : Int.natAbs (x.1 - y.1) ≠ 0 := by
      intro hz
      exact h.1 (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
    have h₂ : Int.natAbs (x.2 - y.2) ≠ 0 := by
      intro hz
      exact h.2 (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
    unfold latticeAdj at ha
    omega
  constructor
  · rintro ⟨a, b, hab, h₁⟩ ⟨c, d, hcd, h₂⟩
    exact hnot ⟨(hc a b hab).1.mp h₁, (hc c d hcd).2.mp h₂⟩
  · intro h
    have h₂ : x.2 ≠ y.2 := by
      intro h₂
      exact h ⟨x, y, he, h₂⟩
    exact ⟨x, y, he, hor.resolve_right h₂⟩

private theorem cb_swap_horizontal (v : Vertex) (n : ℕ) (e : Edge) :
    cb_swapEdge e ∈ foundationP2_horizontalEdges v.swap n ↔
      e ∈ innerEdges (box v (n : ℝ)) \ foundationP2_horizontalEdges v n := by
  simp only [foundationP2_horizontalEdges, Set.mem_setOf_eq, Set.mem_diff,
    cb_swap_inner, cb_swap_axis, cb_axis_classification]
  constructor
  · rintro ⟨hi, hn⟩
    exact ⟨hi, fun h => hn h.2⟩
  · rintro ⟨hi, hn⟩
    exact ⟨hi, fun h => hn ⟨hi, h⟩⟩

theorem foundationP2_vertical_ncard (v : Vertex) (n : ℕ) :
    (innerEdges (box v (n : ℝ)) \ foundationP2_horizontalEdges v n).ncard =
      2 * n * (2 * n + 1) := by
  have hset : innerEdges (box v (n : ℝ)) \ foundationP2_horizontalEdges v n =
      cb_swapEdge '' foundationP2_horizontalEdges v.swap n := by
    ext e
    constructor
    · intro he
      exact ⟨cb_swapEdge e, (cb_swap_horizontal v n e).mpr he, cb_swap_swap e⟩
    · rintro ⟨p, hp, rfl⟩
      apply (cb_swap_horizontal v n (cb_swapEdge p)).mp
      simpa only [cb_swap_swap] using hp
  rw [hset, Set.ncard_image_of_injective _ (Function.Involutive.injective cb_swap_swap),
    foundationP2_horizontal_ncard]



/-- The first step has at most four choices and subsequent steps at most three. -/
theorem saw_card_bound (v : Vertex) (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (SAW v n) ≤ 4 * 3 ^ (n - 1) := by
  have hiter : ∀ k : ℕ, Fintype.card (SAW v (k + 1)) ≤ 4 * 3 ^ k := by
    intro k
    induction k with
    | zero => simpa using foundationP2_saw_card_one v
    | succ k ih =>
      calc
        Fintype.card (SAW v ((k + 1) + 1)) ≤
            3 * Fintype.card (SAW v (k + 1)) :=
          foundationP2_saw_card_succ v (k + 1) (by omega)
        _ ≤ 3 * (4 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
        _ = 4 * 3 ^ (k + 1) := by rw [pow_succ]; ring
  cases n with
  | zero => omega
  | succ k => simpa using hiter k

/-- A simple path's unoriented edge set and its fixed root determine the walk. -/
theorem walk_edges_determine_rooted_saw {v : Vertex} {n : ℕ}
    (γ η : SAW v n) (h : walkEdges γ = walkEdges η) : γ = η := by
  have hv := foundationP2_same_edges_vertices γ η h
  cases γ with
  | mk γv γs γa γi =>
    cases η with
    | mk ηv ηs ηa ηi =>
      dsimp at hv
      cases hv
      rfl

/-- Fixed-root, fixed-length edge-set encoding is injective (shared repair interface D). -/
theorem walkEdges_injective (v : Vertex) (n : ℕ) :
    Function.Injective (@walkEdges v n) := by
  intro γ η h
  exact walk_edges_determine_rooted_saw γ η h

/-- Count longer open walks via their prefixes, without assuming extendability. -/
theorem sigma_prefix_bound (ω : Environment) (v : Vertex) (m N : ℕ)
    (hN : 1 ≤ N) (hNm : N ≤ m) :
    sigma ω v m ≤ 3 ^ (m - N) * sigma ω v N := by
  have hiter : ∀ k : ℕ, sigma ω v (N + k) ≤ 3 ^ k * sigma ω v N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        sigma ω v (N + (k + 1)) = sigma ω v ((N + k) + 1) := by rw [Nat.add_assoc]
        _ ≤ 3 * sigma ω v (N + k) :=
          foundationP2_sigma_succ ω v (N + k) (by omega)
        _ ≤ 3 * (3 ^ k * sigma ω v N) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (k + 1) * sigma ω v N := by rw [pow_succ]; ring
  simpa only [Nat.add_sub_of_le hNm] using hiter (m - N)

/-- Distinct step indices give distinct *unoriented* edges. -/
theorem foundationP1_walkStepEdge_injective {v : Vertex} {n : ℕ} (γ : SAW v n) :
    Function.Injective (fun i : Fin n =>
      edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i)) := by
  intro i j h
  have he : s(γ.vertices i.castSucc, γ.vertices i.succ) =
      s(γ.vertices j.castSucc, γ.vertices j.succ) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with h | h
  · have hij := γ.injective h.1
    apply Fin.ext
    simpa only [Fin.val_castSucc] using congrArg Fin.val hij
  · have hij := γ.injective h.1
    have hji := γ.injective h.2
    have h₁ := congrArg Fin.val hij
    have h₂ := congrArg Fin.val hji
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

/-- Each step of a self-avoiding walk uses a different unoriented edge. -/
theorem walkEdges_card {v : Vertex} {n : ℕ} (γ : SAW v n) :
    (walkEdges γ).card = n := by
  classical
  unfold walkEdges
  rw [Finset.card_image_of_injective _ (foundationP1_walkStepEdge_injective γ)]
  simp

/-- Open walks form a subset of all self-avoiding walks of the same length. -/
theorem sigma_le_saw_card (ω : Environment) (v : Vertex) (n : ℕ) :
    sigma ω v n ≤ Fintype.card (SAW v n) := by
  classical
  unfold sigma
  simpa only [Finset.card_univ] using
    Finset.card_filter_le (Finset.univ : Finset (SAW v n)) (isOpenWalk ω)

/-- The actual zero-step walk: its sole vertex is the prescribed root. -/
def foundationP1_zeroSAW (v : Vertex) : SAW v 0 where
  vertices := fun _ => v
  start := rfl
  adjacent := fun i => Fin.elim0 i
  injective := by
    intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- Every rooted zero-step SAW equals the constructed walk. -/
theorem foundationP1_zeroSAW_eq (v : Vertex) (γ : SAW v 0) :
    γ = foundationP1_zeroSAW v := by
  cases γ with
  | mk vertices start adjacent injective =>
    have hv : vertices = fun _ => v := by
      funext i
      have hi : i = (0 : Fin 1) := by
        apply Fin.ext
        have hi := i.isLt
        simp only [Fin.val_zero]
        omega
      simpa only [hi] using start
    cases hv
    rfl

/-- The finite type of zero-step walks is exactly the singleton constructed above. -/
theorem foundationP1_zeroSAW_univ (v : Vertex) :
    (Finset.univ : Finset (SAW v 0)) = {foundationP1_zeroSAW v} := by
  classical
  ext γ
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact foundationP1_zeroSAW_eq v γ

/-- No edge is traversed in zero steps. -/
theorem foundationP1_walkEdges_zero {v : Vertex} (γ : SAW v 0) :
    walkEdges γ = ∅ := by
  classical
  simp [walkEdges]

/-- There is exactly one zero-step walk from a given root. -/
theorem saw_card_zero (v : Vertex) : Fintype.card (SAW v 0) = 1 := by
  classical
  rw [← Finset.card_univ, foundationP1_zeroSAW_univ]
  exact Finset.card_singleton _

/-- The unique zero-step walk is open in every environment. -/
theorem sigma_zero (ω : Environment) (v : Vertex) : sigma ω v 0 = 1 := by
  classical
  simp [sigma, foundationP1_zeroSAW_univ, isOpenWalk, foundationP1_walkEdges_zero]

/-- The unique zero-step walk has no defective edges. -/
theorem defectCount_zero (ω : Environment) (v : Vertex) (k : ℕ) :
    defectCount ω v 0 k = if k = 0 then 1 else 0 := by
  classical
  by_cases h : k = 0
  · subst k
    simp [defectCount, foundationP1_zeroSAW_univ, defectEdges,
      foundationP1_walkEdges_zero]
  · have h' : 0 ≠ k := Ne.symm h
    simp [defectCount, foundationP1_zeroSAW_univ, defectEdges,
      foundationP1_walkEdges_zero, h, h']

/- Adapted from the local bounds in Q23Defs.finiteSAW (frozen source). -/
private theorem foundationP1_vertex_coordinate_bounds {v : Vertex} {n : ℕ}
    (γ : SAW v n) (i : Fin (n + 1)) :
    v.1 - (i.val : ℤ) ≤ (γ.vertices i).1 ∧
    (γ.vertices i).1 ≤ v.1 + (i.val : ℤ) ∧
    v.2 - (i.val : ℤ) ≤ (γ.vertices i).2 ∧
    (γ.vertices i).2 ≤ v.2 + (i.val : ℤ) := by
  induction i using Fin.induction with
  | zero => simp [γ.start]
  | succ i ih =>
    have ha := γ.adjacent i
    unfold latticeAdj at ha
    have hn₁ : Int.natAbs ((γ.vertices i.castSucc).1 - (γ.vertices i.succ).1) ≤ 1 := by omega
    have hn₂ : Int.natAbs ((γ.vertices i.castSucc).2 - (γ.vertices i.succ).2) ≤ 1 := by omega
    have h₁ : |(γ.vertices i.castSucc).1 - (γ.vertices i.succ).1| ≤ (1 : ℤ) := by
      have h : (Int.natAbs ((γ.vertices i.castSucc).1 - (γ.vertices i.succ).1) : ℤ) ≤ 1 := by
        exact_mod_cast hn₁
      simpa only [Int.natCast_natAbs] using h
    have h₂ : |(γ.vertices i.castSucc).2 - (γ.vertices i.succ).2| ≤ (1 : ℤ) := by
      have h : (Int.natAbs ((γ.vertices i.castSucc).2 - (γ.vertices i.succ).2) : ℤ) ≤ 1 := by
        exact_mod_cast hn₂
      simpa only [Int.natCast_natAbs] using h
    have h₁' := abs_le.mp h₁
    have h₂' := abs_le.mp h₂
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    omega

/-- Every vertex of an n-step walk lies in the radius-n box about its root. -/
theorem saw_vertices_mem_box {v : Vertex} {n : ℕ} (γ : SAW v n)
    (i : Fin (n + 1)) : γ.vertices i ∈ box v (n : ℝ) := by
  have hi : (i.val : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hb := foundationP1_vertex_coordinate_bounds γ i
  have h₁ : |(γ.vertices i).1 - v.1| ≤ (n : ℤ) := by
    apply abs_le.mpr
    omega
  have h₂ : |(γ.vertices i).2 - v.2| ≤ (n : ℤ) := by
    apply abs_le.mpr
    omega
  change |((γ.vertices i).1 : ℝ) - (v.1 : ℝ)| ≤ (n : ℝ) ∧
    |((γ.vertices i).2 : ℝ) - (v.2 : ℝ)| ≤ (n : ℝ)
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

/-- Every edge of an n-step walk has both endpoints in that box. -/
theorem saw_edges_subset_box {v : Vertex} {n : ℕ} (γ : SAW v n) :
    (↑(walkEdges γ) : Set Edge) ⊆ innerEdges (box v (n : ℝ)) := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  intro x hx
  change x ∈ s(γ.vertices i.castSucc, γ.vertices i.succ) at hx
  simp only [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact saw_vertices_mem_box γ i.castSucc
  · exact saw_vertices_mem_box γ i.succ

private theorem foundationP1_box_finite (v : Vertex) (R : ℝ) : (box v R).Finite := by
  obtain ⟨m, hm⟩ := exists_nat_ge R
  let B : Set Vertex :=
    (Set.Icc (v.1 - (m : ℤ)) (v.1 + (m : ℤ))).prod
      (Set.Icc (v.2 - (m : ℤ)) (v.2 + (m : ℤ)))
  have hB : B.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply hB.subset
  intro y hy
  change |(y.1 : ℝ) - (v.1 : ℝ)| ≤ R ∧ |(y.2 : ℝ) - (v.2 : ℝ)| ≤ R at hy
  have h₁ := abs_le.mp (le_trans hy.1 hm)
  have h₂ := abs_le.mp (le_trans hy.2 hm)
  change (v.1 - (m : ℤ) ≤ y.1 ∧ y.1 ≤ v.1 + (m : ℤ)) ∧
    (v.2 - (m : ℤ) ≤ y.2 ∧ y.2 ≤ v.2 + (m : ℤ))
  have h₁l : ((v.1 - (m : ℤ) : ℤ) : ℝ) ≤ (y.1 : ℝ) := by push_cast; linarith
  have h₁r : (y.1 : ℝ) ≤ ((v.1 + (m : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have h₂l : ((v.2 - (m : ℤ) : ℤ) : ℝ) ≤ (y.2 : ℝ) := by push_cast; linarith
  have h₂r : (y.2 : ℝ) ≤ ((v.2 + (m : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  exact ⟨⟨by exact_mod_cast h₁l, by exact_mod_cast h₁r⟩,
    ⟨by exact_mod_cast h₂l, by exact_mod_cast h₂r⟩⟩

/-- Even for a real radius, only finitely many edges have both ends in a box. -/
theorem innerEdges_box_finite (v : Vertex) (R : ℝ) :
    (innerEdges (box v R)).Finite := by
  have hv := foundationP1_box_finite v R
  have hp : ((box v R).prod (box v R)).Finite := hv.prod hv
  have himage := hp.image (fun p : Vertex × Vertex => s(p.1, p.2))
  have hsub : (Subtype.val : Edge → Sym2 Vertex) '' (innerEdges (box v R)) ⊆
      (fun p : Vertex × Vertex => s(p.1, p.2)) '' ((box v R).prod (box v R)) := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨x, y, _, hxy⟩ := e.property
    have hx : x ∈ e.val := by rw [hxy]; simp
    have hy : y ∈ e.val := by rw [hxy]; simp
    exact ⟨(x, y), ⟨he x hx, he y hy⟩, hxy.symm⟩
  exact Set.Finite.of_finite_image (himage.subset hsub) Subtype.val_injective.injOn

/-- Exact number of unoriented nearest-neighbour edges in an integer-radius box. -/
theorem innerEdges_box_ncard (v : Vertex) (n : ℕ) :
    (innerEdges (box v (n : ℝ))).ncard = 4 * n * (2 * n + 1) := by
  have hsub : foundationP2_horizontalEdges v n ⊆ innerEdges (box v (n : ℝ)) := by
    intro e he
    exact he.1
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub (innerEdges_box_finite v (n : ℝ))
  calc
    (innerEdges (box v (n : ℝ))).ncard =
        (innerEdges (box v (n : ℝ)) \ foundationP2_horizontalEdges v n).ncard +
          (foundationP2_horizontalEdges v n).ncard := hsum.symm
    _ = 4 * n * (2 * n + 1) := by
      rw [foundationP2_vertical_ncard, foundationP2_horizontal_ncard]
      ring

/-- The repair preimage encoding can use the explicit constant C₀ = 12. -/
theorem innerEdges_box_ncard_le (v : Vertex) (n : ℕ) (hn : 1 ≤ n) :
    (innerEdges (box v (n : ℝ))).ncard ≤ 12 * n ^ 2 := by
  rw [innerEdges_box_ncard]
  have h : n ≤ n * n := by
    simpa using Nat.mul_le_mul_left n hn
  nlinarith [h]

end Q23

#print axioms Q23.saw_card_bound
#print axioms Q23.sigma_prefix_bound
#print axioms Q23.walk_edges_determine_rooted_saw
#print axioms Q23.walkEdges_injective
#print axioms Q23.innerEdges_box_ncard_le
