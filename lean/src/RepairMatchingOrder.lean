import RepairGridCore

namespace Q23.Repair

/-- The endpoint pair belonging to one of the three exterior or interior pieces. -/
def matchingPieceEndpoints (m n : Grid43Matching) :
    (Fin 3 ⊕ Fin 3) → Grid43End × Grid43End
  | .inl i => m i
  | .inr i => n i

/-- A true cyclic ordering of all six endpoint labels and all six matching
edges, including each piece's orientation. No graph path or assembled cycle
is assumed in this finite data structure. -/
structure Grid43CycleOrdering (m n : Grid43Matching) where
  vertex : Fin 6 ≃ Grid43End
  piece : Fin 6 ≃ (Fin 3 ⊕ Fin 3)
  reverse : Fin 6 → Bool
  incidence : ∀ i : Fin 6,
    (if reverse i then Prod.swap (matchingPieceEndpoints m n (piece i))
      else matchingPieceEndpoints m n (piece i)) =
      (vertex i, vertex (cycleNext 6 (by decide) i))

/-- Each explicit A/B/C list is genuinely a perfect matching. -/
theorem grid43_choice_perfect (choice : Fin 3) :
    Grid43PerfectMatching (grid43MatchingChoice choice) := by
  unfold Grid43PerfectMatching
  fin_cases choice <;> decide

private def matchingFlip (i : Fin 6) : Fin 6 := ![1, 0, 3, 2, 5, 4] i

private def matchingOrbit (p : Fin 6 → Fin 6) : Fin 6 → Fin 6 :=
  ![0, 1, p 1, matchingFlip (p 1), p (matchingFlip (p 1)),
    matchingFlip (p (matchingFlip (p 1)))]

/-- The combinatorial core: the second matching is a fixed-point-free
involution disjoint from the three fixed edges of `matchingFlip`. -/
private theorem matching_orbit_finite (p : Fin 6 → Fin 6)
    (hp : Function.Involutive p) (hfix : ∀ i, p i ≠ i)
    (hdisj : ∀ i, p i ≠ matchingFlip i) :
    Function.Bijective (matchingOrbit p) ∧ p (matchingOrbit p 5) = 0 := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hp3 := hp 3
  have hp4 := hp 4
  have hp5 := hp 5
  have hf0 := hfix 0
  have hf1 := hfix 1
  have hf2 := hfix 2
  have hf3 := hfix 3
  have hf4 := hfix 4
  have hf5 := hfix 5
  have hd0 := hdisj 0
  have hd1 := hdisj 1
  have hd2 := hdisj 2
  have hd3 := hdisj 3
  have hd4 := hdisj 4
  have hd5 := hdisj 5
  clear hp hfix hdisj
  generalize h0 : p 0 = x0 at *
  generalize h1 : p 1 = x1 at *
  generalize h2 : p 2 = x2 at *
  generalize h3 : p 3 = x3 at *
  generalize h4 : p 4 = x4 at *
  generalize h5 : p 5 = x5 at *
  fin_cases x0 <;> simp_all [matchingFlip, matchingOrbit]
  all_goals fin_cases x1 <;> simp_all [matchingFlip, matchingOrbit]
  all_goals fin_cases x2 <;> simp_all [matchingFlip, matchingOrbit]
  all_goals fin_cases x3 <;> simp_all [matchingFlip, matchingOrbit]
  all_goals fin_cases x4 <;> simp_all [matchingFlip, matchingOrbit]
  all_goals fin_cases x5 <;> simp_all [matchingFlip, matchingOrbit]
  all_goals decide

private def matchingSlot (m : Grid43Matching) (s : Fin 3 × Bool) : Grid43End :=
  if s.2 then (m s.1).2 else (m s.1).1

private def slotFlip (s : Fin 3 × Bool) : Fin 3 × Bool := (s.1, !s.2)

private theorem slotFlip_involutive (s : Fin 3 × Bool) : slotFlip (slotFlip s) = s := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

private theorem slotFlip_ne (s : Fin 3 × Bool) : slotFlip s ≠ s := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [slotFlip]

private noncomputable def matchingSlots : Fin 6 ≃ (Fin 3 × Bool) :=
  Equiv.ofBijective ![(0, false), (0, true), (1, false), (1, true),
    (2, false), (2, true)] (by decide)

private theorem matchingSlots_flip (i : Fin 6) :
    matchingSlots (matchingFlip i) = slotFlip (matchingSlots i) := by
  fin_cases i <;> rfl

private theorem matching_no_common_slots (m n : Grid43Matching)
    (h : Grid43NoCommonPair m n) (s t : Fin 3 × Bool)
    (h0 : matchingSlot m s = matchingSlot n t)
    (h1 : matchingSlot m (slotFlip s) = matchingSlot n (slotFlip t)) : False := by
  rcases s with ⟨i, b⟩
  rcases t with ⟨j, c⟩
  cases b <;> cases c
  · exact (h i j).1 ⟨h0, h1⟩
  · exact (h i j).2 ⟨h0, h1⟩
  · exact (h i j).2 ⟨h1, h0⟩
  · exact (h i j).1 ⟨h1, h0⟩

private theorem matching_slot_incidence (m : Grid43Matching) (s : Fin 3 × Bool) :
    (if s.2 then Prod.swap (m s.1) else m s.1) =
      (matchingSlot m s, matchingSlot m (slotFlip s)) := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

private theorem slot_first_eq (s t : Fin 3 × Bool) (h : s.1 = t.1) :
    s = t ∨ slotFlip s = t := by
  rcases s with ⟨i, b⟩
  rcases t with ⟨j, c⟩
  simp only at h
  subst j
  cases b <;> cases c <;> simp [slotFlip]

private theorem slot_first_ne (e : (Fin 3 × Bool) ≃ Grid43End)
    (v : Fin 6 ≃ Grid43End) (i j : Fin 6)
    (hn : e (slotFlip (e.symm (v i))) = v (cycleNext 6 (by decide) i))
    (hij : i ≠ j) (hnj : cycleNext 6 (by decide) i ≠ j) :
    (e.symm (v i)).1 ≠ (e.symm (v j)).1 := by
  intro h
  rcases slot_first_eq _ _ h with he | he
  · apply hij
    apply v.injective
    simpa only [Equiv.apply_symm_apply] using congrArg e he
  · apply hnj
    apply v.injective
    have he' := congrArg e he
    rwa [hn, Equiv.apply_symm_apply] at he'

set_option maxHeartbeats 2000000 in
/-- On six vertices, two perfect matchings with no common pair form one
alternating six-cycle, not several cycles. Produce its actual finite ordering.
This is purely finite matching combinatorics, with no planarity premise. -/
theorem grid43_matching_cycle_order (m n : Grid43Matching)
    (hm : Grid43PerfectMatching m) (hn : Grid43PerfectMatching n)
    (hcommon : Grid43NoCommonPair m n) : Nonempty (Grid43CycleOrdering m n) := by
  classical
  let em : (Fin 3 × Bool) ≃ Grid43End := Equiv.ofBijective (matchingSlot m) hm
  let en : (Fin 3 × Bool) ≃ Grid43End := Equiv.ofBijective (matchingSlot n) hn
  let ev : Fin 6 ≃ Grid43End := matchingSlots.trans em
  let partner : Grid43End → Grid43End := fun x => en (slotFlip (en.symm x))
  let p : Fin 6 → Fin 6 := fun i => ev.symm (partner (ev i))
  have hp : Function.Involutive p := by
    intro i
    change ev.symm (partner (ev (ev.symm (partner (ev i))))) = i
    rw [Equiv.apply_symm_apply]
    change ev.symm (en (slotFlip (en.symm (en (slotFlip (en.symm (ev i))))))) = i
    rw [Equiv.symm_apply_apply, slotFlip_involutive, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
  have hfix : ∀ i, p i ≠ i := by
    intro i h
    have he : partner (ev i) = ev i := by
      have he := congrArg ev h
      simpa [p] using he
    apply slotFlip_ne (en.symm (ev i))
    apply en.injective
    simpa [partner] using he
  have hdisj : ∀ i, p i ≠ matchingFlip i := by
    intro i h
    have he : partner (ev i) = ev (matchingFlip i) := by
      have he := congrArg ev h
      simpa [p] using he
    apply matching_no_common_slots m n hcommon (matchingSlots i) (en.symm (ev i))
    · change em (matchingSlots i) = en (en.symm (ev i))
      simp [ev]
    · change em (slotFlip (matchingSlots i)) = en (slotFlip (en.symm (ev i)))
      have : ev (matchingFlip i) = partner (ev i) := he.symm
      simpa [ev, matchingSlots_flip, partner] using this
  obtain ⟨horbit, hclose⟩ := matching_orbit_finite p hp hfix hdisj
  let v : Fin 6 ≃ Grid43End := (Equiv.ofBijective (matchingOrbit p) horbit).trans ev
  have mstep (i : Fin 6) :
      em (slotFlip (em.symm (v i))) = ev (matchingFlip (matchingOrbit p i)) := by
    simp only [v, Equiv.trans_apply, Equiv.ofBijective_apply, ev,
      Equiv.symm_apply_apply, matchingSlots_flip]
  have nstep (i : Fin 6) :
      en (slotFlip (en.symm (v i))) = ev (p (matchingOrbit p i)) := by
    simp only [v, Equiv.trans_apply, Equiv.ofBijective_apply, p, partner,
      Equiv.apply_symm_apply]
  have hvM (i : Fin 6) (hi : i = 0 ∨ i = 2 ∨ i = 4) :
      em (slotFlip (em.symm (v i))) = v (cycleNext 6 (by decide) i) := by
    rw [mstep]
    change ev (matchingFlip (matchingOrbit p i)) =
      ev (matchingOrbit p (cycleNext 6 (by decide) i))
    apply congrArg ev
    rcases hi with rfl | rfl | rfl <;> simp [matchingOrbit, matchingFlip, cycleNext]
  have hvN (i : Fin 6) (hi : i = 1 ∨ i = 3 ∨ i = 5) :
      en (slotFlip (en.symm (v i))) = v (cycleNext 6 (by decide) i) := by
    rw [nstep]
    change ev (p (matchingOrbit p i)) =
      ev (matchingOrbit p (cycleNext 6 (by decide) i))
    apply congrArg ev
    rcases hi with rfl | rfl | rfl <;>
      simp [matchingOrbit, cycleNext] at hclose ⊢
    exact hclose
  have m02 := slot_first_ne em v 0 2 (hvM 0 (by simp)) (by decide) (by decide)
  have m04 := slot_first_ne em v 0 4 (hvM 0 (by simp)) (by decide) (by decide)
  have m24 := slot_first_ne em v 2 4 (hvM 2 (by simp)) (by decide) (by decide)
  have n13 := slot_first_ne en v 1 3 (hvN 1 (by simp)) (by decide) (by decide)
  have n15 := slot_first_ne en v 1 5 (hvN 1 (by simp)) (by decide) (by decide)
  have n35 := slot_first_ne en v 3 5 (hvN 3 (by simp)) (by decide) (by decide)
  let pieceFun : Fin 6 → (Fin 3 ⊕ Fin 3) :=
    ![.inl (em.symm (v 0)).1, .inr (en.symm (v 1)).1,
      .inl (em.symm (v 2)).1, .inr (en.symm (v 3)).1,
      .inl (em.symm (v 4)).1, .inr (en.symm (v 5)).1]
  let reverseFun : Fin 6 → Bool :=
    ![(em.symm (v 0)).2, (en.symm (v 1)).2,
      (em.symm (v 2)).2, (en.symm (v 3)).2,
      (em.symm (v 4)).2, (en.symm (v 5)).2]
  have pinj : Function.Injective pieceFun := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [pieceFun] at h ⊢
    all_goals first
      | exact (m02 h).elim | exact (m02 h.symm).elim
      | exact (m04 h).elim | exact (m04 h.symm).elim
      | exact (m24 h).elim | exact (m24 h.symm).elim
      | exact (n13 h).elim | exact (n13 h.symm).elim
      | exact (n15 h).elim | exact (n15 h.symm).elim
      | exact (n35 h).elim | exact (n35 h.symm).elim
  have pbij : Function.Bijective pieceFun :=
    (Fintype.bijective_iff_injective_and_card pieceFun).2 ⟨pinj, by decide⟩
  have incM (i : Fin 6) (hi : i = 0 ∨ i = 2 ∨ i = 4) :
      (if (em.symm (v i)).2 then Prod.swap (m (em.symm (v i)).1)
        else m (em.symm (v i)).1) = (v i, v (cycleNext 6 (by decide) i)) := by
    have hx : matchingSlot m (em.symm (v i)) = v i := em.apply_symm_apply (v i)
    have hy : matchingSlot m (slotFlip (em.symm (v i))) =
        v (cycleNext 6 (by decide) i) := hvM i hi
    simpa only [hx, hy] using matching_slot_incidence m (em.symm (v i))
  have incN (i : Fin 6) (hi : i = 1 ∨ i = 3 ∨ i = 5) :
      (if (en.symm (v i)).2 then Prod.swap (n (en.symm (v i)).1)
        else n (en.symm (v i)).1) = (v i, v (cycleNext 6 (by decide) i)) := by
    have hx : matchingSlot n (en.symm (v i)) = v i := en.apply_symm_apply (v i)
    have hy : matchingSlot n (slotFlip (en.symm (v i))) =
        v (cycleNext 6 (by decide) i) := hvN i hi
    simpa only [hx, hy] using matching_slot_incidence n (en.symm (v i))
  refine ⟨⟨v, Equiv.ofBijective pieceFun pbij, reverseFun, ?_⟩⟩
  intro i
  fin_cases i
  · simpa [pieceFun, reverseFun, matchingPieceEndpoints] using incM 0 (by simp)
  · simpa [pieceFun, reverseFun, matchingPieceEndpoints] using incN 1 (by simp)
  · simpa [pieceFun, reverseFun, matchingPieceEndpoints] using incM 2 (by simp)
  · simpa [pieceFun, reverseFun, matchingPieceEndpoints] using incN 3 (by simp)
  · simpa [pieceFun, reverseFun, matchingPieceEndpoints] using incM 4 (by simp)
  · simpa [pieceFun, reverseFun, matchingPieceEndpoints] using incN 5 (by simp)

end Q23.Repair

#print axioms Q23.Repair.grid43_choice_perfect
#print axioms Q23.Repair.grid43_matching_cycle_order
