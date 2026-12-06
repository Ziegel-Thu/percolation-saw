import RepairFiniteSizeData

namespace Q23.RepairPercolation.FiniteSize

private theorem inner_subset_outer (n : ℕ) : innerBox n ⊆ outerBox n := by
  intro x hx
  rw [innerBox, mem_originBoxVertices] at hx
  rw [outerBox, mem_originBoxVertices]
  have h : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  exact ⟨hx.1.trans h, hx.2.trans h⟩

private theorem root_mem_outer (n : ℕ) : (0, 0) ∈ outerBox n := by
  rw [outerBox, mem_originBoxVertices]
  simp [box]
  positivity

private theorem shell_mem_outer {n : ℕ} {x : Vertex} (hx : x ∈ outerShell n) :
    x ∈ outerBox n := (Finset.mem_sdiff.mp hx).1

private theorem shell_self_hit (n : ℕ) (ω : Environment) {x : Vertex}
    (hx : x ∈ outerShell n) : ω ∈ boxHit n x := by
  exact ⟨x, hx, shell_mem_outer hx, shell_mem_outer hx, Relation.ReflTransGen.refl⟩

private theorem hit_of_open_step (n : ℕ) (ω : Environment) {x y : Vertex}
    (hx : x ∈ outerBox n) (hy : y ∈ outerBox n) (hxy : openAdj ω x y)
    (hhit : ω ∈ boxHit n y) : ω ∈ boxHit n x := by
  obtain ⟨z, hz, _, hzB, hp⟩ := hhit
  exact ⟨z, hz, hx, hzB, hp.head ⟨hx, hy, hxy⟩⟩

/-- Shell vertices connect to themselves, so the outside-explored cut is interior. -/
theorem outer_cut_subset_inner_box : CutSubsetLaw := by
  classical
  intro n ω x hx
  have hx' : x ∈ outerBox n ∧ ω ∉ boxHit n x := by
    simpa [outerCut] using hx
  by_contra h
  have hs : x ∈ outerShell n := Finset.mem_sdiff.mpr ⟨hx'.1, h⟩
  exact hx'.2 (shell_self_hit n ω hs)

theorem root_in_outer_cut_iff : CutRootLaw := by
  classical
  intro n ω
  simp [outerCut, root_mem_outer]

/-- A path ending at a vertex that hits the shell consists entirely of vertices
that hit the shell. Thus it remains in the complement of the actual outer cut. -/
private theorem path_to_hit_avoids_cut (n : ℕ) (ω : Environment) {x y : Vertex}
    (hx : x ∈ outerBox n) (hy : y ∈ outerBox n)
    (hp : Relation.ReflTransGen
      (fun u v => u ∈ outerBox n ∧ v ∈ outerBox n ∧ openAdj ω u v) x y)
    (hhit : ω ∈ boxHit n y) :
    Relation.ReflTransGen
      (fun u v => u ∈ outerBox n \ outerCut n ω ∧
        v ∈ outerBox n \ outerCut n ω ∧ openAdj ω u v) x y := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z w hp hstep ih =>
    obtain ⟨hz, hw, hzw⟩ := hstep
    have hzhit : ω ∈ boxHit n z := hit_of_open_step n ω hz hw hzw hhit
    have hzout : z ∈ outerBox n \ outerCut n ω := by
      simp [outerCut, hz, hzhit]
    have hwout : w ∈ outerBox n \ outerCut n ω := by
      simp [outerCut, hw, hhit]
    exact (ih hz hzhit).tail ⟨hzout, hwout, hzw⟩

/-- A restricted path lifts through any enlargement of its vertex set. -/
private theorem restricted_mono {B C : Finset Vertex} {x y : Vertex} {ω : Environment}
    (hBC : B ⊆ C) (h : ω ∈ RestrictedConnection B x y) :
    ω ∈ RestrictedConnection C x y := by
  obtain ⟨hx, hy, hp⟩ := h
  refine ⟨hBC hx, hBC hy, ?_⟩
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail hp hstep ih =>
    exact (ih hstep.1).tail ⟨hBC hstep.1, hBC hstep.2.1, hstep.2.2⟩

/-- An open path in the box cannot exit S if every outward step is closed. -/
private theorem path_stays_in_cut (n : ℕ) (ω : Environment) (S : Finset Vertex)
    {x y : Vertex} (hx : x ∈ S)
    (hclosed : ∀ u ∈ S, ∀ v ∈ outerBox n, v ∉ S → ¬ openAdj ω u v)
    (hp : Relation.ReflTransGen
      (fun u v => u ∈ outerBox n ∧ v ∈ outerBox n ∧ openAdj ω u v) x y) : y ∈ S := by
  induction hp with
  | refl => exact hx
  | @tail z w hp hstep ih =>
    by_contra hw
    exact hclosed z ih w hstep.2.1 hw hstep.2.2

/-- Fixed OUTER-cut fibers: all crossing edges closed and every outside
vertex reaches the shell within the outside. No random independence premise. -/
theorem outer_cut_event_characterization : CutCharacterizationLaw := by
  classical
  intro n S hS
  ext ω
  change outerCut n ω = S ↔ _
  constructor
  · intro heq
    constructor
    · intro x hx y hy hynot hxy
      have hxcut : x ∈ outerCut n ω := by simpa [heq] using hx
      have hynotcut : y ∉ outerCut n ω := by simpa [heq] using hynot
      have hyhit : ω ∈ boxHit n y := by
        by_contra hn
        apply hynotcut
        simp [outerCut, hy, hn]
      have hxB : x ∈ outerBox n := inner_subset_outer n (hS hx)
      have hxhit := hit_of_open_step n ω hxB hy hxy hyhit
      have hxnot : ω ∉ boxHit n x := (Finset.mem_filter.mp hxcut).2
      exact hxnot hxhit
    · intro y hy hynot
      have hynotcut : y ∉ outerCut n ω := by simpa [heq] using hynot
      have hyhit : ω ∈ boxHit n y := by
        by_contra hn
        apply hynotcut
        simp [outerCut, hy, hn]
      obtain ⟨z, hz, hyB, hzB, hp⟩ := hyhit
      have hp' := path_to_hit_avoids_cut n ω hyB hzB hp (shell_self_hit n ω hz)
      refine ⟨z, hz, ?_⟩
      have hy' : y ∈ outerBox n \ outerCut n ω := Finset.mem_sdiff.mpr ⟨hy, hynotcut⟩
      have hz' : z ∈ outerBox n \ outerCut n ω := by
        simp [outerCut, hzB, shell_self_hit n ω hz]
      rw [← heq]
      exact ⟨hy', hz', hp'⟩
  · rintro ⟨hclosed, houtside⟩
    apply Finset.ext
    intro x
    constructor
    · intro hxcut
      have hxB : x ∈ outerBox n := (Finset.mem_filter.mp hxcut).1
      by_contra hxS
      obtain ⟨z, hz, hp⟩ := houtside x hxB hxS
      have hpB : ω ∈ RestrictedConnection (outerBox n) x z :=
        restricted_mono (Finset.sdiff_subset) hp
      exact (Finset.mem_filter.mp hxcut).2 ⟨z, hz, hpB⟩
    · intro hxS
      have hxB : x ∈ outerBox n := inner_subset_outer n (hS hxS)
      apply Finset.mem_filter.mpr
      refine ⟨hxB, ?_⟩
      rintro ⟨z, hz, _, _, hp⟩
      have hzS := path_stays_in_cut n ω S hxS hclosed hp
      have hznot : z ∉ innerBox n := (Finset.mem_sdiff.mp hz).2
      exact hznot (hS hzS)

-- Boundary cases of the same quantified theorems; no positivity premise is used.
example (ω : Environment) : outerCut 0 ω ⊆ innerBox 0 :=
  outer_cut_subset_inner_box 0 ω

example : outerCutEvent 0 ∅ =
    {ω | (∀ x ∈ (∅ : Finset Vertex), ∀ y ∈ outerBox 0, y ∉ (∅ : Finset Vertex) →
      ¬ openAdj ω x y) ∧
      (∀ y ∈ outerBox 0, y ∉ (∅ : Finset Vertex) → ∃ z ∈ outerShell 0,
        ω ∈ RestrictedConnection (outerBox 0 \ ∅) y z)} :=
  outer_cut_event_characterization 0 ∅ (Finset.empty_subset _)

example (n : ℕ) (S : Finset Vertex) (hS : S ⊆ innerBox n)
    (hroot : (0, 0) ∉ S) (ω : Environment) (hω : ω ∈ outerCutEvent n S) :
    ω ∈ boxHit n (0, 0) := by
  have hnot : (0, 0) ∉ outerCut n ω := by simpa [outerCutEvent] using (hω ▸ hroot)
  exact Classical.not_not.mp (fun h => hnot ((root_in_outer_cut_iff n ω).2 h))

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.outer_cut_subset_inner_box
#print axioms Q23.RepairPercolation.FiniteSize.root_in_outer_cut_iff
#print axioms Q23.RepairPercolation.FiniteSize.outer_cut_event_characterization
