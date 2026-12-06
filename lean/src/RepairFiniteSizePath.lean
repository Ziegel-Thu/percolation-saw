import RepairFiniteSizeData

namespace Q23.RepairPercolation.FiniteSize

/-- The actual open graph restricted to S, on the ambient vertex type.
    Adapted from the private open-graph construction in HardInfinite. -/
private def restrictedOpenGraph (S : Finset Vertex) (ω : Environment) : SimpleGraph Vertex where
  Adj u v := u ∈ S ∧ v ∈ S ∧ openAdj ω u v
  symm.symm := by
    intro x y h
    obtain ⟨hx, hy, hxy, hopen⟩ := h
    have hyx : latticeAdj y x := by
      unfold latticeAdj at *
      simpa only [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, Int.natAbs_neg] using hxy
    refine ⟨hy, hx, hyx, ?_⟩
    have he : edgeOfAdjacent y x hyx = edgeOfAdjacent x y hxy := by
      apply Subtype.ext
      exact Sym2.eq_swap
    rwa [he]
  loopless.irrefl := by
    intro x h
    obtain ⟨_, _, h, _⟩ := h
    simp [latticeAdj] at h

/-- Thin induced-open-graph loop erasure, retaining every vertex in S and
handling the zero-length path. Existing graph/SAW proofs are read-only sources. -/
theorem restricted_connection_iff_saw : RestrictedSawLaw := by
  classical
  intro S x y ω
  constructor
  · rintro ⟨hx, hy, hr⟩
    have hreach : (restrictedOpenGraph S ω).Reachable x y :=
      ((restrictedOpenGraph S ω).reachable_iff_reflTransGen x y).mpr hr
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    let γ : SAW x p.length := {
      vertices := fun i => p.getVert i.val
      start := by simp
      adjacent := by
        intro i
        exact (p.adj_getVert_succ i.isLt).2.2.choose
      injective := by
        intro i j hij
        apply Fin.ext
        change p.getVert i.val = p.getVert j.val at hij
        have hi : i.val ≤ p.length := by omega
        have hj : j.val ≤ p.length := by omega
        rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at hij
        exact hp.support_nodup.getElem_inj_iff.mp hij }
    refine ⟨p.length, γ, ?_, p.getVert_length, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      have ho := (p.adj_getVert_succ i.isLt).2.2
      exact ho.choose_spec
    · intro i
      by_cases hi : i.val = 0
      · simpa [γ, hi] using hx
      · have hprev : i.val - 1 < p.length := by have := i.isLt; omega
        have hstep := p.adj_getVert_succ hprev
        have hv := hstep.2.1
        have hidx : i.val - 1 + 1 = i.val := by omega
        simpa [γ, hidx] using hv
  · rintro ⟨m, γ, hopen, hend, hverts⟩
    have hx : x ∈ S := by simpa only [γ.start] using hverts 0
    have hy : y ∈ S := by simpa only [hend] using hverts (Fin.last m)
    have hreach : ∀ k : ℕ, ∀ hk : k ≤ m,
        Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ openAdj ω u v)
          x (γ.vertices ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero =>
          intro hk
          have hidx : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
          rw [hidx, γ.start]
      | succ k ih =>
          intro hk
          let i : Fin m := ⟨k, by omega⟩
          have hadj : openAdj ω (γ.vertices i.castSucc) (γ.vertices i.succ) := by
            refine ⟨γ.adjacent i, ?_⟩
            apply hopen
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have hprev := ih (by omega)
          exact hprev.tail ⟨hverts i.castSucc, hverts i.succ, hadj⟩
    refine ⟨hx, hy, ?_⟩
    have hlast := hreach m (le_refl m)
    have hidx : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [hidx, hend] at hlast
    exact hlast

/-- One lattice step from the origin n-box stays in the (n+1)-box.
    This coordinate argument is adapted from RepairExplorationPath. -/
private theorem adjacent_origin_box (x y : Vertex) (n : ℕ)
    (hx : x ∈ box (0, 0) (n : ℝ)) (hxy : latticeAdj x y) :
    y ∈ box (0, 0) ((n + 1 : ℕ) : ℝ) := by
  have hn1 : Int.natAbs (x.1 - y.1) ≤ 1 := by unfold latticeAdj at hxy; omega
  have hn2 : Int.natAbs (x.2 - y.2) ≤ 1 := by unfold latticeAdj at hxy; omega
  have hi1 : |x.1 - y.1| ≤ (1 : ℤ) := by
    have h : (Int.natAbs (x.1 - y.1) : ℤ) ≤ 1 := by exact_mod_cast hn1
    simpa only [Int.natCast_natAbs] using h
  have hi2 : |x.2 - y.2| ≤ (1 : ℤ) := by
    have h : (Int.natAbs (x.2 - y.2) : ℤ) ≤ 1 := by exact_mod_cast hn2
    simpa only [Int.natCast_natAbs] using h
  have hr1 : |(x.1 : ℝ) - (y.1 : ℝ)| ≤ 1 := by exact_mod_cast hi1
  have hr2 : |(x.2 : ℝ) - (y.2 : ℝ)| ≤ 1 := by exact_mod_cast hi2
  simp only [box, Set.mem_setOf_eq, Int.cast_zero] at hx ⊢
  constructor
  · have ht := abs_sub_le (y.1 : ℝ) (x.1 : ℝ) (0 : ℝ)
    have hd : |(y.1 : ℝ) - (x.1 : ℝ)| ≤ 1 := by simpa only [abs_sub_comm] using hr1
    push_cast
    linarith
  · have ht := abs_sub_le (y.2 : ℝ) (x.2 : ℝ) (0 : ℝ)
    have hd : |(y.2 : ℝ) - (x.2 : ℝ)| ≤ 1 := by simpa only [abs_sub_comm] using hr2
    push_cast
    linarith

/-- First strict exit from the inner box has an actual SAW prefix whose last
vertex is in the outer shell and whose entire trace is in the outer box. -/
theorem first_exit_prefix : FirstExitPrefixLaw := by
  classical
  intro n m ω γ _ hout
  let T : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun i => γ.vertices i ∉ box (0, 0) (n : ℝ))
  have hT : T.Nonempty := ⟨Fin.last m, by simp [T, hout]⟩
  let t : Fin (m + 1) := T.min' hT
  have htout : γ.vertices t ∉ box (0, 0) (n : ℝ) :=
    (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
  have hzero : γ.vertices 0 ∈ box (0, 0) (n : ℝ) := by
    rw [γ.start]
    simp [box]
  have htpos : 0 < t.val := by
    by_contra h
    have htzero : t = 0 := by
      apply Fin.ext
      change t.val = (0 : ℕ)
      omega
    rw [htzero] at htout
    exact htout hzero
  let k : ℕ := t.val
  have hk : k ≤ m := Nat.le_of_lt_succ t.isLt
  have hbefore (i : Fin (m + 1)) (hi : i.val < k) :
      γ.vertices i ∈ box (0, 0) (n : ℝ) := by
    by_contra h
    have hiT : i ∈ T := by simp [T, h]
    have hle := Finset.min'_le T i hiT
    change t.val ≤ i.val at hle
    dsimp [k] at hi
    omega
  let j : Fin m := ⟨k - 1, by omega⟩
  have hjbefore : j.castSucc.val < k := by simp only [Fin.val_castSucc, j]; omega
  have hprev := hbefore j.castSucc hjbefore
  have hjt : j.succ = t := by
    apply Fin.ext
    simp only [Fin.val_succ, j]
    dsimp [k]
    omega
  have houter : γ.vertices t ∈ box (0, 0) ((n + 1 : ℕ) : ℝ) := by
    have h := adjacent_origin_box (γ.vertices j.castSucc) (γ.vertices j.succ)
      n hprev (γ.adjacent j)
    rwa [hjt] at h
  have hprefixend : (sawPrefix γ hk).vertices (Fin.last k) = γ.vertices t := by
    change γ.vertices (Fin.castLE (Nat.add_le_add_right hk 1) (Fin.last k)) = γ.vertices t
    congr 1
  refine ⟨k, hk, ?_, ?_⟩
  · simp only [outerShell, Finset.mem_sdiff, outerBox, innerBox, mem_originBoxVertices,
      hprefixend]
    exact ⟨houter, htout⟩
  · intro i
    change γ.vertices (Fin.castLE (Nat.add_le_add_right hk 1) i) ∈ outerBox n
    rw [outerBox, mem_originBoxVertices]
    by_cases hi : i.val < k
    · have hb := hbefore (Fin.castLE (Nat.add_le_add_right hk 1) i) (by simpa using hi)
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact ⟨hb.1.trans hle, hb.2.trans hle⟩
    · have heq : Fin.castLE (Nat.add_le_add_right hk 1) i = t := by
        apply Fin.ext
        simp only [Fin.val_castLE]
        have := i.isLt
        dsimp [k] at *
        omega
      simpa only [heq] using houter

/-- Middle-layer path combination: paper boundary radius n+1 equals the actual
strict escape from the closed radius-n box, configuration by configuration. -/
theorem box_hit_eq_openConnection_of_paths
    (hsaw : RestrictedSawLaw) (hfirst : FirstExitPrefixLaw) : BoxHitIdentity := by
  intro n
  ext ω
  constructor
  · rintro ⟨z, hz, hconn⟩
    obtain ⟨m, γ, hopen, hend, hvertices⟩ := (hsaw (outerBox n) (0, 0) z ω).1 hconn
    refine ⟨m, γ, hopen, ?_⟩
    rw [hend]
    have hznot : z ∉ innerBox n := (Finset.mem_sdiff.mp hz).2
    simpa only [innerBox, mem_originBoxVertices] using hznot
  · rintro ⟨m, γ, hopen, hout⟩
    obtain ⟨k, hk, hlast, hvertices⟩ := hfirst n m ω γ hopen hout
    refine ⟨(sawPrefix γ hk).vertices (Fin.last k), hlast, ?_⟩
    apply (hsaw (outerBox n) (0, 0) _ ω).2
    exact ⟨k, sawPrefix γ hk, sawPrefix_open ω γ hk hopen, rfl, hvertices⟩

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.restricted_connection_iff_saw
#print axioms Q23.RepairPercolation.FiniteSize.first_exit_prefix
#print axioms Q23.RepairPercolation.FiniteSize.box_hit_eq_openConnection_of_paths
