import RepairLocalFailureData
import RepairLocalFailureParity
import RepairDuality

open Set
open Q23.RepairPercolation
namespace Q23.Repair

private theorem latticeAdj_rev {a b : Vertex} (h : latticeAdj a b) : latticeAdj b a := by
  simpa only [latticeAdj, ← neg_sub a.1 b.1, ← neg_sub a.2 b.2, Int.natAbs_neg] using h

private theorem edge_rev {a b : Vertex} (h : latticeAdj a b) :
    edgeOfAdjacent b a (latticeAdj_rev h) = edgeOfAdjacent a b h := by
  apply Subtype.ext
  exact Sym2.eq_swap

private theorem reachable_to_lattice_saw (G : SimpleGraph Vertex)
    (hA : ∀ a b, G.Adj a b → latticeAdj a b) (u v : Vertex) (h : G.Reachable u v) :
    ∃ n : ℕ, ∃ P : SAW u n, P.vertices (Fin.last n) = v ∧
      ∀ i : Fin n, G.Adj (P.vertices i.castSucc) (P.vertices i.succ) := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  let P : SAW u p.length := {
    vertices := fun i => p.getVert i.val
    start := by simp
    adjacent := by intro i; exact hA _ _ (p.adj_getVert_succ i.isLt)
    injective := by
      intro i j hij
      apply Fin.ext
      change p.getVert i.val = p.getVert j.val at hij
      rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at hij
      exact hp.support_nodup.getElem_inj_iff.mp hij }
  exact ⟨p.length, P, p.getVert_length, fun i => p.adj_getVert_succ i.isLt⟩

def localFailureDualGraph (ω : Environment) : SimpleGraph Vertex where
  Adj a b := ∃ h : latticeAdj a b, ∃ e : Edge, ω e = false ∧ dualEdge e = edgeOfAdjacent a b h
  symm.symm := by
    rintro a b ⟨h,e,he,heq⟩
    exact ⟨latticeAdj_rev h,e,he,heq.trans (edge_rev h).symm⟩
  loopless.irrefl a := by rintro ⟨h, _⟩; simp [latticeAdj] at h

theorem localFailure_dual_reachable_connection (ω : Environment) (r : ℕ) (a b : Vertex)
    (hr : (localFailureDualGraph ω).Reachable a b) (hb : b ∉ box a (r : ℝ)) :
    ω ∈ ClosedDualConnection a r := by
  obtain ⟨n,P,hP,hadj⟩ := reachable_to_lattice_saw (localFailureDualGraph ω)
    (fun _ _ h => h.choose) a b hr
  refine ⟨n,P,?_,hP.symm ▸ hb⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact (hadj i).choose_spec

/-- Integer primal coordinates: a face at label `(i,j+1)` has lower-left
corner at `(i,j)` in these same coordinates (also when axes are exchanged). -/
def rectVertex (x : Vertex) (b : ℕ) (dir : Fin 2) (i j : ℤ) : Vertex :=
  if dir.val = 0 then (x.1+i,x.2-(b:ℤ)+j) else (x.1-(b:ℤ)+j,x.2+i)

theorem rect_adj_right (x : Vertex) (b : ℕ) (dir : Fin 2) (i j : ℤ) :
    latticeAdj (rectVertex x b dir i j) (rectVertex x b dir (i+1) j) := by
  unfold rectVertex
  split <;> simp [latticeAdj, show x.1+i-(x.1+(i+1)) = -1 by omega,
    show x.2+i-(x.2+(i+1)) = -1 by omega]

theorem rect_adj_up (x : Vertex) (b : ℕ) (dir : Fin 2) (i j : ℤ) :
    latticeAdj (rectVertex x b dir i j) (rectVertex x b dir i (j+1)) := by
  unfold rectVertex
  split <;> simp [latticeAdj,
    show x.1-(b:ℤ)+j-(x.1-(b:ℤ)+(j+1)) = -1 by omega,
    show x.2-(b:ℤ)+j-(x.2-(b:ℤ)+(j+1)) = -1 by omega]

theorem dual_rect_right (x : Vertex) (b : ℕ) (dir : Fin 2) (i j : ℤ) :
    dualEdge (edgeOfAdjacent _ _ (rect_adj_right x b dir i j)) =
      edgeOfAdjacent _ _ (rect_adj_up x b dir i (j-1)) := by
  by_cases hd : dir.val = 0
  · have hp := dual_horizontal (rectVertex x b dir i j)
    convert hp using 1
    · apply congrArg dualEdge
      apply Subtype.ext
      simp only [edgeOfAdjacent, rectVertex, hd, if_true]
      change s((x.1+i,x.2-(b:ℤ)+j),(x.1+(i+1),x.2-(b:ℤ)+j)) =
        s((x.1+i,x.2-(b:ℤ)+j),(x.1+i+1,x.2-(b:ℤ)+j))
      rw [show x.1+(i+1)=x.1+i+1 by omega]
    · apply Subtype.ext
      simp only [edgeOfAdjacent, rectVertex, hd, if_true]
      change s((x.1+i,x.2-(b:ℤ)+(j-1)),(x.1+i,x.2-(b:ℤ)+(j-1+1))) =
        s((x.1+i,x.2-(b:ℤ)+j-1),(x.1+i,x.2-(b:ℤ)+j-1+1))
      rw [show x.2-(b:ℤ)+(j-1)=x.2-(b:ℤ)+j-1 by omega,
        show x.2-(b:ℤ)+(j-1+1)=x.2-(b:ℤ)+j-1+1 by omega]
  · have hp := dual_vertical (rectVertex x b dir i j)
    convert hp using 1
    · apply congrArg dualEdge
      apply Subtype.ext
      simp only [edgeOfAdjacent, rectVertex, hd, if_false]
      change s((x.1-(b:ℤ)+j,x.2+i),(x.1-(b:ℤ)+j,x.2+(i+1))) =
        s((x.1-(b:ℤ)+j,x.2+i),(x.1-(b:ℤ)+j,x.2+i+1))
      rw [show x.2+(i+1)=x.2+i+1 by omega]
    · apply Subtype.ext
      simp only [edgeOfAdjacent, rectVertex, hd, if_false]
      change s((x.1-(b:ℤ)+(j-1),x.2+i),(x.1-(b:ℤ)+(j-1+1),x.2+i)) =
        s((x.1-(b:ℤ)+j-1,x.2+i),(x.1-(b:ℤ)+j-1+1,x.2+i))
      rw [show x.1-(b:ℤ)+(j-1)=x.1-(b:ℤ)+j-1 by omega,
        show x.1-(b:ℤ)+(j-1+1)=x.1-(b:ℤ)+j-1+1 by omega]

theorem dual_rect_up (x : Vertex) (b : ℕ) (dir : Fin 2) (i j : ℤ) :
    dualEdge (edgeOfAdjacent _ _ (rect_adj_up x b dir (i+1) j)) =
      edgeOfAdjacent _ _ (rect_adj_right x b dir i j) := by
  by_cases hd : dir.val = 0
  · have hp := dual_vertical (rectVertex x b dir (i+1) j)
    convert hp using 1
    · apply congrArg dualEdge
      apply Subtype.ext
      simp only [edgeOfAdjacent, rectVertex, hd, if_true]
      change s((x.1+(i+1),x.2-(b:ℤ)+j),(x.1+(i+1),x.2-(b:ℤ)+(j+1))) =
        s((x.1+(i+1),x.2-(b:ℤ)+j),(x.1+(i+1),x.2-(b:ℤ)+j+1))
      rw [show x.2-(b:ℤ)+(j+1)=x.2-(b:ℤ)+j+1 by omega]
    · apply Subtype.ext
      simp only [edgeOfAdjacent, rectVertex, hd, if_true]
      change s((x.1+i,x.2-(b:ℤ)+j),(x.1+(i+1),x.2-(b:ℤ)+j)) =
        s((x.1+(i+1)-1,x.2-(b:ℤ)+j),(x.1+(i+1)-1+1,x.2-(b:ℤ)+j))
      rw [show x.1+(i+1)-1=x.1+i by omega, show x.1+(i+1)=x.1+i+1 by omega]
  · have hp := dual_horizontal (rectVertex x b dir (i+1) j)
    convert hp using 1
    · apply congrArg dualEdge
      apply Subtype.ext
      simp only [edgeOfAdjacent, rectVertex, hd, if_false]
      change s((x.1-(b:ℤ)+j,x.2+(i+1)),(x.1-(b:ℤ)+(j+1),x.2+(i+1))) =
        s((x.1-(b:ℤ)+j,x.2+(i+1)),(x.1-(b:ℤ)+j+1,x.2+(i+1)))
      rw [show x.1-(b:ℤ)+(j+1)=x.1-(b:ℤ)+j+1 by omega]
    · apply Subtype.ext
      simp only [edgeOfAdjacent, rectVertex, hd, if_false]
      change s((x.1-(b:ℤ)+j,x.2+i),(x.1-(b:ℤ)+j,x.2+(i+1))) =
        s((x.1-(b:ℤ)+j,x.2+(i+1)-1),(x.1-(b:ℤ)+j,x.2+(i+1)-1+1))
      rw [show x.2+(i+1)-1=x.2+i by omega, show x.2+(i+1)=x.2+i+1 by omega]

private theorem rectangle_convex (x : Vertex) (L : ℕ) (dir : Fin 2) :
    Convex ℝ (localLongRectangle x L dir) := by
  by_cases hd : dir.val = 0
  · have heq : localLongRectangle x L dir =
        Set.Icc (x.1 : ℝ) ((x.1 : ℝ) + 20 * (L : ℝ)) ×ˢ
          Set.Icc ((x.2 : ℝ) - (L : ℝ) / 4) ((x.2 : ℝ) + (L : ℝ) / 4) := by
      ext p
      simp only [localLongRectangle, longCoordinate, transverseCoordinate, hd, if_true,
        endpointVertexPoint, Set.mem_setOf_eq, abs_le, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro ⟨h₁,h₂,h₃,h₄⟩
        exact ⟨⟨h₁,h₂⟩,by linarith,by linarith⟩
      · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
        exact ⟨h₁,h₂,by linarith,by linarith⟩
    rw [heq]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  · have heq : localLongRectangle x L dir =
        Set.Icc ((x.1 : ℝ) - (L : ℝ) / 4) ((x.1 : ℝ) + (L : ℝ) / 4) ×ˢ
          Set.Icc (x.2 : ℝ) ((x.2 : ℝ) + 20 * (L : ℝ)) := by
      ext p
      simp only [localLongRectangle, longCoordinate, transverseCoordinate, hd, if_false,
        endpointVertexPoint, Set.mem_setOf_eq, abs_le, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro ⟨h₁,h₂,h₃,h₄⟩
        exact ⟨⟨by linarith,by linarith⟩,h₁,h₂⟩
      · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
        exact ⟨h₃,h₄,by linarith,by linarith⟩
    rw [heq]
    exact (convex_Icc _ _).prod (convex_Icc _ _)

private theorem rect_long (x : Vertex) (b : ℕ) (dir : Fin 2) (i j : ℤ) :
    longCoordinate dir (endpointVertexPoint (rectVertex x b dir i j)) =
      longCoordinate dir (endpointVertexPoint x) + (i : ℝ) := by
  by_cases hd : dir.val = 0 <;> simp [longCoordinate, endpointVertexPoint, rectVertex, hd]

private theorem rect_transverse (x : Vertex) (b : ℕ) (dir : Fin 2) (i j : ℤ) :
    transverseCoordinate dir (endpointVertexPoint (rectVertex x b dir i j)) =
      transverseCoordinate dir (endpointVertexPoint x) - (b : ℝ) + (j : ℝ) := by
  by_cases hd : dir.val = 0 <;> simp [transverseCoordinate, endpointVertexPoint, rectVertex, hd]

private theorem rectVertex_mem (x : Vertex) (L : ℕ) (h4 : 4 ∣ L) (dir : Fin 2)
    (i j : ℕ) (hi : i ≤ 20*L) (hj : j ≤ 2*(L/4)) :
    endpointVertexPoint (rectVertex x (L/4) dir i j) ∈ localLongRectangle x L dir := by
  have hL : ((L/4 : ℕ) : ℝ) = (L : ℝ)/4 := by
    obtain ⟨k,hk⟩ := h4
    have hh : L/4 = k := by omega
    rw [hh,hk,Nat.cast_mul]
    norm_num
  have hi' : (i : ℝ) ≤ 20 * (L : ℝ) := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 2 * ((L/4 : ℕ) : ℝ) := by exact_mod_cast hj
  simp only [localLongRectangle, Set.mem_setOf_eq, rect_long, rect_transverse,
    Int.cast_natCast, hL, abs_le] at *
  constructor
  · linarith only [Nat.cast_nonneg (α := ℝ) i]
  · constructor
    · linarith only [hi']
    · constructor
      · linarith only [Nat.cast_nonneg (α := ℝ) j]
      · linarith only [hj']

private def rectangleGraph (x : Vertex) (L : ℕ) (dir : Fin 2) (ω : Environment) :
    SimpleGraph Vertex where
  Adj a b := endpointVertexPoint a ∈ localLongRectangle x L dir ∧
    endpointVertexPoint b ∈ localLongRectangle x L dir ∧
    ∃ h : latticeAdj a b, ω (edgeOfAdjacent a b h) = true
  symm.symm := by
    rintro a b ⟨ha,hb,h,ho⟩
    exact ⟨hb,ha,latticeAdj_rev h,(edge_rev h).symm ▸ ho⟩
  loopless.irrefl a := by rintro ⟨_,_,h,_⟩; simp [latticeAdj] at h

private theorem rectangle_reachable_crosses (x : Vertex) (L : ℕ) (dir : Fin 2)
    (ω : Environment) (a b : Vertex)
    (ha : endpointVertexPoint a ∈ localLongRectangle x L dir)
    (hs : longCoordinate dir (endpointVertexPoint a) = longCoordinate dir (endpointVertexPoint x))
    (ht : longCoordinate dir (endpointVertexPoint b) =
      longCoordinate dir (endpointVertexPoint x) + 20 * (L : ℝ))
    (h : (rectangleGraph x L dir ω).Reachable a b) :
    ω ∈ LocalLongCrossing x L dir := by
  obtain ⟨n,P,hP,hadj⟩ := reachable_to_lattice_saw (rectangleGraph x L dir ω)
    (fun _ _ h => h.2.2.choose) a b h
  have hV (i : Fin (n+1)) :
      endpointVertexPoint (P.vertices i) ∈ localLongRectangle x L dir := by
    cases i using Fin.cases with
    | zero => rw [P.start]; exact ha
    | succ i => exact (hadj i).2.1
  refine ⟨a,n,P,?_,P.start.symm ▸ hs,hP.symm ▸ ht,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact (hadj i).2.2.choose_spec
  · rintro p (⟨i,_,_,rfl⟩ | ⟨i,_,_,hi⟩)
    · exact hV i
    · exact rectangle_convex x L dir |>.segment_subset (hV i.castSucc) (hV i.succ) hi

private theorem rect_bottom_top_far (x : Vertex) (b : ℕ) (dir : Fin 2) (i j : ℕ) :
    rectVertex x b dir (j : ℤ) (2 * (b:ℤ)) ∉
      box (rectVertex x b dir (i : ℤ) (-1)) (b:ℝ) := by
  intro h
  have impossible : (2 * (b : ℝ) + 1) > (b : ℝ) := by
    linarith only [Nat.cast_nonneg (α := ℝ) b]
  by_cases hd : dir.val = 0
  · have hh := h.2
    simp only [rectVertex, if_pos hd, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] at hh
    rw [abs_le] at hh
    linarith only [hh.2, impossible]
  · have hh := h.1
    simp only [rectVertex, if_neg hd, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] at hh
    rw [abs_le] at hh
    linarith only [hh.2, impossible]

/-- Failure of the actual longitudinal open polygonal crossing supplies a
closed dual SAW from an exterior dual face beside the lower long edge. The
finite start set is taken before the environment; both orientations use the
same oriented-grid cancellation proof. -/
theorem rectangle_failure_finite_dual_starts :
    ∃ M : ℕ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L → 4 ∣ L → ∀ x : Vertex, ∀ dir : Fin 2,
      ∃ T : Finset Vertex, T.card ≤ M*L ∧
        (LocalLongCrossing x L dir)ᶜ ⊆
          ⋃ v ∈ T, Q23.RepairPercolation.ClosedDualConnection v (L/4) := by
  classical
  refine ⟨20,by decide,?_⟩
  intro L hL h4 x dir
  let W := 20 * L
  let H := 2 * (L/4)
  let A (i j : ℕ) := rectVertex x (L/4) dir i j
  let B (i j : ℕ) := rectVertex x (L/4) dir i ((j:ℤ)-1)
  let T := (Finset.range W).image (fun i => B i 0)
  refine ⟨T, (Finset.card_image_le).trans (by simp [W]), ?_⟩
  intro ω hfail
  let PG := rectangleGraph x L dir ω
  let DG := localFailureDualGraph ω
  let P (i j : ℕ) := ∃ k ≤ H, PG.Reachable (A 0 k) (A i j)
  let D (i j : ℕ) := ∃ k < W, DG.Reachable (B k 0) (B i j)
  have hleft (j : ℕ) (hj : j ≤ H) : P 0 j := ⟨j,hj,.rfl⟩
  have hright (j : ℕ) (_hj : j ≤ H) : ¬ P W j := by
    rintro ⟨k,hk,hR⟩
    apply hfail
    refine rectangle_reachable_crosses x L dir ω (A 0 k) (A W j)
      (rectVertex_mem x L h4 dir 0 k (by omega) hk) ?_ ?_ hR
    · simp [A, rect_long]
    · simp [A, rect_long, W]
  have hb (i : ℕ) (hi : i < W) : D i 0 := ⟨i,hi,.rfl⟩
  have hclose {i j i' j' : ℕ} (hi : i ≤ W) (hj : j ≤ H)
      (hi' : i' ≤ W) (hj' : j' ≤ H) (ha : latticeAdj (A i j) (A i' j'))
      (hp : ¬ (P i j ↔ P i' j')) :
      ω (edgeOfAdjacent _ _ ha) = false := by
    by_contra! h
    have hbool : ω (edgeOfAdjacent _ _ ha) = true := Bool.eq_true_of_not_eq_false h
    have hadj : PG.Adj (A i j) (A i' j') :=
      ⟨rectVertex_mem x L h4 dir i j hi hj,rectVertex_mem x L h4 dir i' j' hi' hj',ha,hbool⟩
    exact hp ⟨fun ⟨k,hk,hr⟩ => ⟨k,hk,hr.trans hadj.reachable⟩,
      fun ⟨k,hk,hr⟩ => ⟨k,hk,hr.trans hadj.symm.reachable⟩⟩
  have hstep {i j i' j' : ℕ} (h : DG.Adj (B i j) (B i' j')) :
      D i j ↔ D i' j' :=
    ⟨fun ⟨k,hk,hr⟩ => ⟨k,hk,hr.trans h.reachable⟩,
      fun ⟨k,hk,hr⟩ => ⟨k,hk,hr.trans h.symm.reachable⟩⟩
  have hh (i : ℕ) (hi : i < W) (j : ℕ) (hj : j ≤ H)
      (hp : ¬ (P i j ↔ P (i+1) j)) : D i j ↔ D i (j+1) := by
    have ha : latticeAdj (A i j) (A (i+1) j) := by
      simpa [A] using rect_adj_right x (L/4) dir (i : ℤ) (j : ℤ)
    have hd : latticeAdj (B i j) (B i (j+1)) := by
      simpa [B] using rect_adj_up x (L/4) dir (i : ℤ) ((j : ℤ)-1)
    have hdual : dualEdge (edgeOfAdjacent _ _ ha) = edgeOfAdjacent _ _ hd := by
      convert dual_rect_right x (L/4) dir (i : ℤ) (j : ℤ) using 2 <;> simp [A,B]
    exact hstep ⟨hd,_,hclose (by omega) hj (by omega) hj ha hp,hdual⟩
  have hv (i : ℕ) (_hi : i < W) (j : ℕ) (hj : j < H) (hi' : i+1 < W)
      (hp : ¬ (P (i+1) j ↔ P (i+1) (j+1))) : D i (j+1) ↔ D (i+1) (j+1) := by
    have ha : latticeAdj (A (i+1) j) (A (i+1) (j+1)) := by
      simpa [A] using rect_adj_up x (L/4) dir ((i : ℤ)+1) (j : ℤ)
    have hd : latticeAdj (B i (j+1)) (B (i+1) (j+1)) := by
      simpa [B] using rect_adj_right x (L/4) dir (i : ℤ) (j : ℤ)
    have hdual : dualEdge (edgeOfAdjacent _ _ ha) = edgeOfAdjacent _ _ hd := by
      convert dual_rect_up x (L/4) dir (i : ℤ) (j : ℤ) using 2 <;> simp [A,B]
    exact hstep ⟨hd,_,hclose (by omega) (by omega) (by omega) (by omega) ha hp,hdual⟩
  obtain ⟨j,_,i,hi,hR⟩ := rectangle_cut_reaches_top W H P D hleft hright hb hh hv
  have hfar : B j (H+1) ∉ box (B i 0) ((L/4 : ℕ) : ℝ) := by
    simpa [B,H,Int.natCast_mul] using rect_bottom_top_far x (L/4) dir i j
  exact Set.mem_iUnion.mpr ⟨B i 0, Set.mem_iUnion.mpr
    ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,
      localFailure_dual_reachable_connection ω (L/4) _ _ hR hfar⟩⟩

#print axioms rectangle_failure_finite_dual_starts
#print axioms dual_rect_right
#print axioms dual_rect_up
end Q23.Repair
