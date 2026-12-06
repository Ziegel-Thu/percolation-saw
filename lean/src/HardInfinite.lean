import HardCounting

namespace Q23

/-- The undirected graph formed by the open lattice edges. -/
private def openGraph (ω : Environment) : SimpleGraph Vertex where
  Adj := openAdj ω
  symm.symm := by
    intro x y h
    obtain ⟨hxy, hopen⟩ := h
    have hyx : latticeAdj y x := by
      unfold latticeAdj at *
      simpa only [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, Int.natAbs_neg] using hxy
    refine ⟨hyx, ?_⟩
    have he : edgeOfAdjacent y x hyx = edgeOfAdjacent x y hxy := by
      apply Subtype.ext
      exact Sym2.eq_swap
    rwa [he]
  loopless.irrefl := by
    intro x h
    obtain ⟨h, _⟩ := h
    simp [latticeAdj] at h

/-- Loop erasure in the open graph converts reachability into an open SAW. -/
private theorem open_saw_to_reachable (ω : Environment) (v w : Vertex)
    (hw : w ∈ openCluster ω v) :
    ∃ (m : ℕ) (γ : SAW v m), isOpenWalk ω γ ∧ γ.vertices (Fin.last m) = w := by
  classical
  have hr : (openGraph ω).Reachable v w :=
    ((openGraph ω).reachable_iff_reflTransGen v w).mpr hw
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let γ : SAW v p.length := {
    vertices := fun i => p.getVert i.val
    start := by simp
    adjacent := by
      intro i
      exact (p.adj_getVert_succ i.isLt).choose
    injective := by
      intro i j hij
      apply Fin.ext
      change p.getVert i.val = p.getVert j.val at hij
      have hi : i.val ≤ p.length := by omega
      have hj : j.val ≤ p.length := by omega
      rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at hij
      exact hp.support_nodup.getElem_inj_iff.mp hij }
  refine ⟨p.length, γ, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have ho := p.adj_getVert_succ i.isLt
    exact ho.choose_spec
  · exact p.getVert_length

/-- Infinitude is used only to obtain walks of arbitrary prescribed length. -/
theorem exists_open_saw_of_infinite (ω : Environment) (v : Vertex) (n : ℕ)
    (hv : inInfiniteCluster ω v) : ∃ γ : SAW v n, isOpenWalk ω γ := by
  classical
  -- Only finitely many SAWs have length strictly smaller than n.
  let endpoints : Set Vertex := Set.range (fun a : (Σ k : Fin n, SAW v k.val) =>
    a.2.vertices (Fin.last a.1.val))
  have hfinite : endpoints.Finite := Set.finite_range _
  obtain ⟨w, hw, hwout⟩ := hv.exists_notMem_finite hfinite
  obtain ⟨m, γ, hγ, hend⟩ := open_saw_to_reachable ω v w hw
  have hnm : n ≤ m := by
    by_contra h
    have hmn : m < n := Nat.lt_of_not_ge h
    apply hwout
    exact ⟨⟨⟨m, hmn⟩, γ⟩, hend⟩
  exact ⟨sawPrefix γ hnm, sawPrefix_open ω γ hnm hγ⟩

theorem sigma_pos_of_infinite (ω : Environment) (v : Vertex) (n : ℕ)
    (hv : inInfiniteCluster ω v) : 1 ≤ sigma ω v n := by
  classical
  obtain ⟨γ, hγ⟩ := exists_open_saw_of_infinite ω v n hv
  change 1 ≤ (Finset.univ.filter fun γ : SAW v n => isOpenWalk ω γ).card
  exact Finset.one_le_card.mpr ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ⟩⟩

end Q23
#print axioms Q23.exists_open_saw_of_infinite
#print axioms Q23.sigma_pos_of_infinite
