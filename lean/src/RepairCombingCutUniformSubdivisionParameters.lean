import RepairCombingCutRedrawMarkedAvoidance
import Schoenflies.Graph.Drawing

open Set Metric unitInterval Schoenflies
open scoped Graph
namespace Q23.Repair

noncomputable def indexedSplitTime (n : ℕ) (j : Fin n) (t : ℝ) : ℝ := ((j.val:ℝ)+t)/n

theorem indexedSplitTime_mem {n : ℕ} (j : Fin n) {t : ℝ} (ht : t ∈ I) :
    indexedSplitTime n j t ∈ I := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0:ℝ) ≤ j.val := by positivity
  exact ⟨div_nonneg (add_nonneg hj0 ht.1) hn.le,
    (div_le_one hn).mpr ((add_le_add_right ht.2 _).trans hj)⟩

theorem indexedSplitTime_distance_le {n : ℕ} (j : Fin n) {t u : ℝ}
    (ht : t ∈ I) (hu : u ∈ I) :
    dist (indexedSplitTime n j t) (indexedSplitTime n j u) ≤ 1/(n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  simp only [Real.dist_eq,indexedSplitTime,← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos hn]
  gcongr
  exact abs_le.mpr ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.1]⟩

private theorem exists_integer_unit_interval_below {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 ≤ x) (hxn : x ≤ n) :
    ∃ j : Fin n, (j.val:ℝ) ≤ x ∧ x ≤ (j.val:ℝ)+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : x ≤ (n:ℝ)
    · by_cases h0 : n = 0
      · subst n
        exact ⟨⟨0,by decide⟩,by simpa using hx,by simp at h; linarith⟩
      · obtain ⟨j,hj₁,hj₂⟩ := ih (Nat.pos_of_ne_zero h0) h
        exact ⟨⟨j.val,j.isLt.trans (Nat.lt_succ_self n)⟩,hj₁,hj₂⟩
    · exact ⟨⟨n,Nat.lt_succ_self _⟩,(not_le.mp h).le,by exact_mod_cast hxn⟩

theorem indexedSplitTime_surj_onto {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ I) :
    ∃ (j : Fin n) (s : ℝ), s ∈ I ∧ indexedSplitTime n j s = t := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨j,hl,hr⟩ := exists_integer_unit_interval_below hn (x := t*n)
    (mul_nonneg ht.1 hn'.le) (by nlinarith [ht.2])
  refine ⟨j,t*n-(j.val:ℝ),⟨by linarith,by linarith⟩,?_⟩
  apply (div_eq_iff hn'.ne').mpr
  ring

/-- Distinct slices have only their actual shared numbered endpoint in
common; the position is uniquely determined even for a curved edge. -/
theorem indexedSplitTime_eq_cases {n : ℕ} (j k : Fin n) {t u : ℝ}
    (ht : t ∈ I) (hu : u ∈ I)
    (e : indexedSplitTime n j t = indexedSplitTime n k u) :
    (j = k ∧ t = u) ∨
    (j.val+1 = k.val ∧ t = 1 ∧ u = 0) ∨
    (k.val+1 = j.val ∧ t = 0 ∧ u = 1) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have e' : (j.val:ℝ)+t = (k.val:ℝ)+u := (div_left_inj' hn.ne').mp e
  rcases lt_trichotomy j.val k.val with hjk|hjk|hjk
  · have h : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast hjk
    have he : (j.val:ℝ)+1 = k.val := by linarith [ht.2,hu.1]
    exact Or.inr (Or.inl ⟨by exact_mod_cast he,by linarith [ht.2,hu.1],by linarith [ht.2,hu.1]⟩)
  · have h' := Fin.ext hjk
    subst k
    exact Or.inl ⟨rfl,by linarith⟩
  · have h : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast hjk
    have he : (k.val:ℝ)+1 = j.val := by linarith [hu.2,ht.1]
    exact Or.inr (Or.inr ⟨by exact_mod_cast he,by linarith [hu.2,ht.1],by linarith [hu.2,ht.1]⟩)

theorem indexedSplitTime_eq_zero {n : ℕ} (j : Fin n) {t : ℝ} (ht : t ∈ I)
    (eq : indexedSplitTime n j t = 0) : t = 0 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have e := (div_eq_iff hn.ne').mp eq
  have hj : (0:ℝ) ≤ j.val := by positivity
  linarith [ht.1]

theorem indexedSplitTime_eq_one {n : ℕ} (j : Fin n) {t : ℝ} (ht : t ∈ I)
    (eq : indexedSplitTime n j t = 1) : t = 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have e := (div_eq_iff hn.ne').mp eq
  have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  linarith [ht.2]

/-- All edges of a finite drawing can be uniformly sliced into numbered
pieces of arbitrarily small diameter with exact common parameter mesh. -/
theorem finite_drawing_indexed_slice_small {β : Type*} {G : Graph Schoenflies.Plane β} [G.Finite]
    {a : β → ℝ → Schoenflies.Plane} (h : Graph.IsDrawing G a) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ e ∈ E(G), ∀ (j : Fin n), ∀ s ∈ I, ∀ t ∈ I,
      dist (a e (indexedSplitTime n j s)) (a e (indexedSplitTime n j t)) < ε := by
  letI : Finite ↑E(G) := (Graph.finite_edgeSet (G := G)).to_subtype
  obtain ⟨n,hn,hh⟩ := fixed_subdivision_small_trajectory
    (fun e : ↑E(G) => fun t => a e.val t.val)
    (fun e => (h.edge_param e.property).1.restrict) ε hε
  refine ⟨n,hn,?_⟩
  intro e he j s hs t ht
  exact hh ⟨e,he⟩ ⟨_,indexedSplitTime_mem j hs⟩ ⟨_,indexedSplitTime_mem j ht⟩
    (indexedSplitTime_distance_le j hs ht)

end Q23.Repair
#print axioms Q23.Repair.indexedSplitTime_eq_cases
#print axioms Q23.Repair.finite_drawing_indexed_slice_small
