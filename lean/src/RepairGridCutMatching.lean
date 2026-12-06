import RepairGridCutData
import RepairGridCutIntersection

namespace Q23.Repair

/-- The successor is a permutation of the six cyclic positions. -/
private theorem matching_next_injective : Function.Injective sixCutNext := by
  intro i j hij
  have h := congrArg Fin.val hij
  simp only [sixCutNext, cycleNext, Fin.val_mk] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  omega

/-- A six-cycle has no two-step return. -/
private theorem matching_next_two_ne (i : Fin 6) :
    sixCutNext (sixCutNext i) ≠ i := by
  fin_cases i <;> decide

/-- The three column slots pair all six labels; the complementary slots
therefore form the exterior perfect matching and cannot be adjacent. -/
theorem six_slots_complement_matching
    (label : Fin 6 ≃ Grid43End) (index : (Fin 3 ⊕ Fin 3) ≃ Fin 6)
    (hcol : ∀ c : Fin 3,
      (label (index (.inl c)) = (c, false) ∧
       label (sixCutNext (index (.inl c))) = (c, true)) ∨
      (label (index (.inl c)) = (c, true) ∧
       label (sixCutNext (index (.inl c))) = (c, false))) :
    Grid43ExternalMatching (fun c =>
      (label (index (.inr c)), label (sixCutNext (index (.inr c))))) ∧
    (∀ i j : Fin 3, i ≠ j → index (.inr i) ≠ sixCutNext (index (.inr j))) := by
  classical
  -- Every marker is one of the two ends of its own column slot.
  have hcover (p : Fin 6) :
      p = index (.inl (label p).1) ∨
        p = sixCutNext (index (.inl (label p).1)) := by
    cases hb : (label p).2 with
    | false =>
      rcases hcol (label p).1 with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · left
        apply label.injective
        rw [h0]
        exact Prod.ext rfl hb
      · right
        apply label.injective
        rw [h0]
        exact Prod.ext rfl hb
    | true =>
      rcases hcol (label p).1 with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · right
        apply label.injective
        rw [h1]
        exact Prod.ext rfl hb
      · left
        apply label.injective
        rw [h1]
        exact Prod.ext rfl hb
  have hnot (i c : Fin 3) : index (.inr i) ≠ index (.inl c) := by
    intro h
    have hh := index.injective h
    cases hh
  -- The cover and injectivity of successor force the complementary slots to
  -- alternate with the column slots.  This includes the case i = j.
  have hsep (i j : Fin 3) :
      index (.inr i) ≠ sixCutNext (index (.inr j)) := by
    intro he
    rcases hcover (sixCutNext (index (.inr j))) with hc | hc
    · exact hnot i _ (he.trans hc)
    · exact hnot j _ (matching_next_injective hc)
  constructor
  · unfold Grid43ExternalMatching Grid43PerfectMatching
    constructor
    · have hinj : Function.Injective (fun x : Fin 3 × Bool =>
          if x.2 then label (sixCutNext (index (.inr x.1)))
          else label (index (.inr x.1))) := by
        rintro ⟨i, bi⟩ ⟨j, bj⟩ h
        cases bi <;> cases bj
        · have he : index (.inr i) = index (.inr j) :=
            label.injective (by simpa using h)
          have hij : i = j := Sum.inr.inj (index.injective he)
          cases hij
          rfl
        · have he : index (.inr i) = sixCutNext (index (.inr j)) :=
            label.injective (by simpa using h)
          exact False.elim (hsep i j he)
        · have he : sixCutNext (index (.inr i)) = index (.inr j) :=
            label.injective (by simpa using h)
          exact False.elim (hsep j i he.symm)
        · have he : sixCutNext (index (.inr i)) =
              sixCutNext (index (.inr j)) := label.injective (by simpa using h)
          have hij : i = j := Sum.inr.inj (index.injective (matching_next_injective he))
          cases hij
          rfl
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    · intro i hsame
      let p := index (.inr i)
      let q := sixCutNext p
      let c := (label p).1
      have hpq : p ≠ q := hsep i i
      have hp : p = index (.inl c) ∨ p = sixCutNext (index (.inl c)) := hcover p
      have hq : q = index (.inl c) ∨ q = sixCutNext (index (.inl c)) := by
        have he : (label q).1 = c := by
          dsimp [p, q, c]
          exact hsame.symm
        simpa only [he] using hcover q
      rcases hp with hp | hp
      · exact hnot i c hp
      · rcases hq with hq | hq
        · apply matching_next_two_ne (index (.inl c))
          calc
            sixCutNext (sixCutNext (index (.inl c))) = sixCutNext p :=
              congrArg sixCutNext hp.symm
            _ = q := rfl
            _ = index (.inl c) := hq
        · exact hpq (hp.trans hq.symm)
  · intro i j hij
    exact hsep i j

/-- Pure six-index matching leaf. A same-column exterior arc would close a
proper subcycle with that column, contradicting the single original cycle.
No planarity or finite enumeration of spatial drawings is allowed. -/
theorem grid43_cut_exterior_matching {G : FiniteMultigraph} (S : GraphCycle G)
    (M : Grid43Subdivision G) (O : GridSixOrder S M) (A : SixCutArcs S O.order)
    (K : GridArcPartition S M O A) :
    Grid43ExternalMatching (exteriorMatching K) := by
  exact (six_slots_complement_matching O.label K.index K.column_ends).1

/-- Exact arc intervals prove different exterior arcs have no common vertex:
their endpoint labels are disjoint after removing the three column arcs. -/
theorem grid43_cut_exterior_disjoint {G : FiniteMultigraph} (S : GraphCycle G)
    (M : Grid43Subdivision G) (O : GridSixOrder S M) (A : SixCutArcs S O.order)
    (K : GridArcPartition S M O A) :
    ∀ i j, i ≠ j → Disjoint ((exteriorPaths K) i).vertexSet
      ((exteriorPaths K) j).vertexSet := by
  have hsep := (six_slots_complement_matching O.label K.index K.column_ends).2
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hvi hvj
  have hidx : K.index (.inr i) ≠ K.index (.inr j) := by
    intro he
    have hh := K.index.injective he
    exact hij (Sum.inr.inj hh)
  obtain h | h := (graphCycle_six_cut_intersections S O.order A).2
    (K.index (.inr i)) (K.index (.inr j)) hidx v hvi hvj
  · exact hsep i j hij h.1
  · exact hsep j i hij.symm h.1


end Q23.Repair
#print axioms Q23.Repair.six_slots_complement_matching
#print axioms Q23.Repair.grid43_cut_exterior_matching
#print axioms Q23.Repair.grid43_cut_exterior_disjoint
