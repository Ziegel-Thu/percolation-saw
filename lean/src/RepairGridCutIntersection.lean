import RepairCycleCut

namespace Q23.Repair

/-- Forward distance is subtraction of cycle indices, including across zero. -/
private theorem intersection_distance_eq_sub (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b = (b - a).val := by
  rw [cycleForwardDistance, Fin.val_sub]
  congr 1
  have ha := a.isLt
  omega

/-- For a fixed initial marker, distance determines the original cycle index. -/
private theorem intersection_distance_injective (L : ℕ) (a : Fin L) :
    Function.Injective (cycleForwardDistance L a) := by
  have hL : 0 < L := by have := a.isLt; omega
  letI : NeZero L := ⟨by omega⟩
  intro b c h
  have hsub : b - a = c - a := by
    apply Fin.ext
    simpa only [intersection_distance_eq_sub] using h
  have hadd := congrArg (fun x : Fin L => x + a) hsub
  simpa using hadd

private theorem intersection_distance_self (L : ℕ) (a : Fin L) :
    cycleForwardDistance L a a = 0 := by
  have hL : 0 < L := by have := a.isLt; omega
  letI : NeZero L := ⟨by omega⟩
  rw [intersection_distance_eq_sub]
  simp

private theorem intersection_next_injective : Function.Injective sixCutNext := by
  intro i j hij
  have h := congrArg Fin.val hij
  simp only [sixCutNext, cycleNext, Fin.val_mk] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  omega

/-- Two distinct true cycle-cut arcs can meet only when their slots are
adjacent, and then only at their shared original marker. -/
theorem graphCycle_six_cut_intersections {G : FiniteMultigraph}
    (S : GraphCycle G) (O : SixCutOrder S) (A : SixCutArcs S O) :
    (∀ i j, i ≠ j → Disjoint (A.path i).edgeSet (A.path j).edgeSet) ∧
    (∀ i j, i ≠ j → ∀ v,
      v ∈ (A.path i).vertexSet → v ∈ (A.path j).vertexSet →
      (i = sixCutNext j ∧ v = S.vertex (O.position i)) ∨
      (j = sixCutNext i ∧ v = S.vertex (O.position j))) := by
  classical
  have hunique (x : Fin S.length) (i j : Fin 6)
      (hi : cycleForwardDistance S.length (O.position i) x <
        cycleForwardDistance S.length (O.position i) (O.position (sixCutNext i)))
      (hj : cycleForwardDistance S.length (O.position j) x <
        cycleForwardDistance S.length (O.position j) (O.position (sixCutNext j))) :
      i = j := by
    obtain ⟨k, _, hk⟩ := sixCut_halfopen_partition S.length O.position O.increasing x
    exact (hk i hi).trans (hk j hj).symm
  have hstart (i : Fin 6) :
      cycleForwardDistance S.length (O.position i) (O.position i) <
        cycleForwardDistance S.length (O.position i) (O.position (sixCutNext i)) := by
    rw [intersection_distance_self, ← A.length_eq i]
    exact A.positive i
  constructor
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro e hei hej
    rw [A.edge_exact i] at hei
    rw [A.edge_exact j] at hej
    obtain ⟨x, hxi, hi⟩ := hei
    obtain ⟨y, hyj, hj⟩ := hej
    have hxy : x = y := S.edge_injective (hxi.symm.trans hyj)
    subst y
    exact hij (hunique x i j hi hj)
  · intro i j hij v hvi hvj
    rw [A.vertex_exact i] at hvi
    rw [A.vertex_exact j] at hvj
    obtain ⟨x, hxi, hi⟩ := hvi
    obtain ⟨y, hyj, hj⟩ := hvj
    have hxy : x = y := S.vertex_injective (hxi.symm.trans hyj)
    subst y
    rcases lt_or_eq_of_le hi with hi | hi <;>
      rcases lt_or_eq_of_le hj with hj | hj
    · exact (hij (hunique x i j hi hj)).elim
    · have hxj : x = O.position (sixCutNext j) :=
        intersection_distance_injective S.length (O.position j) hj
      have hidx : i = sixCutNext j := by
        apply hunique x i (sixCutNext j) hi
        simpa only [hxj] using hstart (sixCutNext j)
      left
      refine ⟨hidx, ?_⟩
      rw [hxj, ← hidx] at hxi
      exact hxi
    · have hxi' : x = O.position (sixCutNext i) :=
        intersection_distance_injective S.length (O.position i) hi
      have hidx : j = sixCutNext i := by
        apply hunique x j (sixCutNext i) hj
        simpa only [hxi'] using hstart (sixCutNext i)
      right
      refine ⟨hidx, ?_⟩
      rw [hxi', ← hidx] at hxi
      exact hxi
    · have hxi' : x = O.position (sixCutNext i) :=
        intersection_distance_injective S.length (O.position i) hi
      have hxj : x = O.position (sixCutNext j) :=
        intersection_distance_injective S.length (O.position j) hj
      have heq : sixCutNext i = sixCutNext j :=
        O.increasing.injective (hxi'.symm.trans hxj)
      exact (hij (intersection_next_injective heq)).elim

end Q23.Repair
#print axioms Q23.Repair.graphCycle_six_cut_intersections
