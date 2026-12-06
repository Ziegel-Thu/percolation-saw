import RepairLocalFailureRectangle

open Set
open Q23.RepairPercolation
namespace Q23.Repair

/-- Plaquette labels covering the closed square of radius L+1. Each label
is the lower-left vertex, so the bounds are deliberately asymmetric. -/
def circleSeedFaces (x : Vertex) (L : ℕ) : Set Vertex :=
  Set.Icc (x.1 - (L:ℤ) - 1) (x.1 + (L:ℤ)) ×ˢ
  Set.Icc (x.2 - (L:ℤ) - 1) (x.2 + (L:ℤ))

noncomputable def circleSeedStarts (x : Vertex) (L : ℕ) : Finset Vertex :=
  let X := Finset.Icc (x.1 - (L:ℤ) - 1) (x.1 + (L:ℤ))
  let Y := Finset.Icc (x.2 - (L:ℤ) - 1) (x.2 + (L:ℤ))
  (X.image (fun i => (i,x.2-(L:ℤ)-1)) ∪ X.image (fun i => (i,x.2+(L:ℤ)))) ∪
    (Y.image (fun j => (x.1-(L:ℤ)-1,j)) ∪ Y.image (fun j => (x.1+(L:ℤ),j)))

private theorem seed_mem (x : Vertex) (L : ℕ) (v : Vertex) :
    v ∈ circleSeedStarts x L ↔ v ∈ circleSeedFaces x L ∧
       (v.1 = x.1-(L:ℤ)-1 ∨ v.1 = x.1+(L:ℤ) ∨
        v.2 = x.2-(L:ℤ)-1 ∨ v.2 = x.2+(L:ℤ)) := by
  rcases x with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  simp only [circleSeedStarts, circleSeedFaces, Finset.mem_union, Finset.mem_image,
    Finset.mem_Icc, Prod.mk.injEq, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ((⟨i,hi,rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩) | (⟨i,hi,rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩)) <;>
      exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by omega⟩
  · rintro ⟨⟨hc,hd⟩,hh | hh | hh | hh⟩
    · exact Or.inr (Or.inl ⟨d,hd,hh.symm,rfl⟩)
    · exact Or.inr (Or.inr ⟨d,hd,hh.symm,rfl⟩)
    · exact Or.inl (Or.inl ⟨c,hc,rfl,hh.symm⟩)
    · exact Or.inl (Or.inr ⟨c,hc,rfl,hh.symm⟩)

theorem circleSeedStarts_card (x : Vertex) (L : ℕ) (hL : 1 ≤ L) :
    (circleSeedStarts x L).card ≤ 16 * L := by
  have hh (a : ℤ) : (Finset.Icc (a-(L:ℤ)-1) (a+(L:ℤ))).card = 2*L+2 := by
    rw [Int.card_Icc]
    have he : a+(L:ℤ)+1-(a-(L:ℤ)-1) = ((2*L+2 : ℕ) : ℤ) := by push_cast; ring
    rw [he,Int.toNat_natCast]
  have hu (s : Finset ℤ) (f g : ℤ → Vertex) :
      (s.image f ∪ s.image g).card ≤ 2*s.card :=
    (Finset.card_union_le _ _).trans (by
      have hf : (s.image f).card ≤ s.card := Finset.card_image_le
      have hg : (s.image g).card ≤ s.card := Finset.card_image_le
      omega)
  unfold circleSeedStarts
  apply (Finset.card_union_le _ _).trans
  have h₁ := hu (Finset.Icc (x.1-(L:ℤ)-1) (x.1+(L:ℤ)))
    (fun i => (i,x.2-(L:ℤ)-1)) (fun i => (i,x.2+(L:ℤ)))
  have h₂ := hu (Finset.Icc (x.2-(L:ℤ)-1) (x.2+(L:ℤ)))
    (fun j => (x.1-(L:ℤ)-1,j)) (fun j => (x.1+(L:ℤ),j))
  rw [hh] at h₁ h₂
  simpa only using (show
    ((Finset.Icc (x.1-(L:ℤ)-1) (x.1+(L:ℤ))).image (fun i => (i,x.2-(L:ℤ)-1)) ∪
      (Finset.Icc (x.1-(L:ℤ)-1) (x.1+(L:ℤ))).image (fun i => (i,x.2+(L:ℤ)))).card +
    ((Finset.Icc (x.2-(L:ℤ)-1) (x.2+(L:ℤ))).image (fun i => (x.1-(L:ℤ)-1,i)) ∪
      (Finset.Icc (x.2-(L:ℤ)-1) (x.2+(L:ℤ))).image (fun i => (x.1+(L:ℤ),i))).card ≤
      16*L by omega)

private theorem neighbor_coords {a b : Vertex} (h : latticeAdj a b) :
    a.1 - 1 ≤ b.1 ∧ b.1 ≤ a.1 + 1 ∧ a.2 - 1 ≤ b.2 ∧ b.2 ≤ a.2 + 1 := by
  unfold latticeAdj at h
  have h₁ : Int.natAbs (a.1-b.1) ≤ 1 := by omega
  have h₂ : Int.natAbs (a.2-b.2) ≤ 1 := by omega
  have h₁' : |a.1-b.1| ≤ 1 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast h₁
  have h₂' : |a.2-b.2| ≤ 1 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast h₂
  have := abs_le.mp h₁'
  have := abs_le.mp h₂'
  omega

private theorem seed_step_of_nonstart {x : Vertex} {L : ℕ} {a b : Vertex}
    (ha : a ∈ circleSeedFaces x L) (hs : a ∉ circleSeedStarts x L)
    (h : latticeAdj a b) : b ∈ circleSeedFaces x L := by
  have hc := neighbor_coords h
  have ht : ¬ (a.1 = x.1-(L:ℤ)-1 ∨ a.1 = x.1+(L:ℤ) ∨
      a.2 = x.2-(L:ℤ)-1 ∨ a.2 = x.2+(L:ℤ)) :=
    fun he => hs ((seed_mem x L a).mpr ⟨ha,he⟩)
  push Not at ht
  simp only [circleSeedFaces, Set.mem_prod, Set.mem_Icc] at *
  omega

/-- A finite collection of dual faces containing the whole inner seed square
and whose transition edges in the dual graph are all blocked. The bounding
rectangle accounts for the exact integer coordinate offset. -/
structure CircleFaceSeparator (x : Vertex) (L : ℕ) (ω : Environment) where
  faces : Set Vertex
  finite : faces.Finite
  inner : circleSeedFaces x L ⊆ faces
  outer : faces ⊆ circleSeedFaces x (L + L/4)
  closedStep : ∀ {a b : Vertex}, a ∈ faces → (localFailureDualGraph ω).Adj a b → b ∈ faces

/-- Unless one of at most 16 L boundary starts makes the required radial
dual connection, all faces reached from the starts form a bounded separator
after adjoining the seed square. -/
theorem finite_circle_face_separator (x : Vertex) (L : ℕ) (ω : Environment)
    (hn : ∀ v ∈ circleSeedStarts x L, ω ∉ ClosedDualConnection v (L/4)) :
    Nonempty (CircleFaceSeparator x L ω) := by
  let R := fun a => ∃ v ∈ circleSeedStarts x L, (localFailureDualGraph ω).Reachable v a
  let F : Set Vertex := circleSeedFaces x L ∪ {a | R a}
  have hout : F ⊆ circleSeedFaces x (L + L/4) := by
    intro a ha
    simp only [circleSeedFaces, Set.mem_prod, Set.mem_Icc, Nat.cast_add]
    rcases ha with ha | ⟨v,hv,hr⟩
    · simp only [circleSeedFaces, Set.mem_prod, Set.mem_Icc] at ha
      omega
    · have hb : a ∈ box v ((L/4 : ℕ) : ℝ) := by
        by_contra he
        exact hn v hv (localFailure_dual_reachable_connection ω (L/4) v a hr he)
      have hv' := ((seed_mem x L v).mp hv).1
      simp only [circleSeedFaces, Set.mem_prod, Set.mem_Icc] at hv'
      simp only [box, Set.mem_setOf_eq, abs_le] at hb
      have h₁ : -(↑(L/4) : ℤ) ≤ a.1-v.1 := by exact_mod_cast hb.1.1
      have h₂ : a.1-v.1 ≤ (↑(L/4) : ℤ) := by
        apply (Int.cast_le (R := ℝ)).mp
        simpa only [Int.cast_sub, Int.cast_natCast] using hb.1.2
      have h₃ : -(↑(L/4) : ℤ) ≤ a.2-v.2 := by exact_mod_cast hb.2.1
      have h₄ : a.2-v.2 ≤ (↑(L/4) : ℤ) := by
        apply (Int.cast_le (R := ℝ)).mp
        simpa only [Int.cast_sub, Int.cast_natCast] using hb.2.2
      omega
  refine ⟨⟨F,((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hout,
    fun _ h => Or.inl h,hout,?_⟩⟩
  intro a b ha hab
  rcases ha with ha | ⟨v,hv,hr⟩
  · by_cases hs : a ∈ circleSeedStarts x L
    · exact Or.inr ⟨a,hs,hab.reachable⟩
    · exact Or.inl (seed_step_of_nonstart ha hs hab.choose)
  · exact Or.inr ⟨v,hv,hr.trans hab.reachable⟩

private abbrev horizontalAdj (i j : ℤ) : latticeAdj (i,j) (i+1,j) := by
  simp [latticeAdj,show i-(i+1) = -1 by omega]

private abbrev verticalAdj (i j : ℤ) : latticeAdj (i,j) (i,j+1) := by
  simp [latticeAdj,show j-(j+1) = -1 by omega]

/-- Horizontal primal boundary edge. -/
def circleHorizontalEdge (i j : ℤ) : Edge := edgeOfAdjacent _ _ (horizontalAdj i j)

/-- Vertical primal boundary edge. -/
def circleVerticalEdge (i j : ℤ) : Edge := edgeOfAdjacent _ _ (verticalAdj i j)

theorem circleHorizontalEdge_dual (i j : ℤ) :
    dualEdge (circleHorizontalEdge i j) = circleVerticalEdge i (j-1) := by
  convert dual_rect_right (0,0) 0 (0 : Fin 2) i j using 1 <;>
    apply Subtype.ext <;> simp [circleHorizontalEdge,circleVerticalEdge,rectVertex,edgeOfAdjacent]

theorem circleVerticalEdge_dual (i j : ℤ) :
    dualEdge (circleVerticalEdge i j) = circleHorizontalEdge (i-1) j := by
  convert dual_rect_up (0,0) 0 (0 : Fin 2) (i-1) j using 1 <;>
    apply Subtype.ext <;> simp [circleHorizontalEdge,circleVerticalEdge,rectVertex,edgeOfAdjacent]

noncomputable def CircleFaceSeparator.indicator {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (i j : ℤ) : ℤ :=
  open Classical in if (i,j) ∈ S.faces then 1 else 0

/-- Horizontal flux oriented eastward, with the face on the north on the left. -/
noncomputable def CircleFaceSeparator.east {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (i j : ℤ) : ℤ :=
  S.indicator i j - S.indicator i (j-1)

/-- Vertical flux oriented northward, with the face on the west on the left. -/
noncomputable def CircleFaceSeparator.north {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (i j : ℤ) : ℤ :=
  S.indicator (i-1) j - S.indicator i j

/-- The oriented frontier is divergence-free even at a vertex where four
frontier edges touch. -/
theorem CircleFaceSeparator.frontier_balance {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (i j : ℤ) :
    S.east i j + S.north i j = S.east (i-1) j + S.north i (j-1) := by
  unfold east north
  ring

private theorem frontier_edge_open {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (e : Edge) (a b : Vertex) (h : latticeAdj a b)
    (hd : dualEdge e = edgeOfAdjacent a b h)
    (hc : ¬ (a ∈ S.faces ↔ b ∈ S.faces)) : ω e = true := by
  by_contra! he
  have he' : ω e = false := by cases hh : ω e <;> simp_all
  have hadj : (localFailureDualGraph ω).Adj a b := ⟨h,e,he',hd⟩
  exact hc ⟨fun ha => S.closedStep ha hadj,fun hb => S.closedStep hb hadj.symm⟩

theorem CircleFaceSeparator.east_open {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (i j : ℤ) (h : S.east i j ≠ 0) :
    ω (circleHorizontalEdge i j) = true := by
  apply frontier_edge_open S _ (i,j-1) (i,j) (by
    simpa only [sub_add_cancel] using verticalAdj i (j-1))
  · have hh := circleHorizontalEdge_dual i j
    rw [hh]
    apply Subtype.ext
    simp [circleVerticalEdge,edgeOfAdjacent]
  · intro hiff
    apply h
    classical
    apply sub_eq_zero.mpr
    unfold indicator
    exact if_congr hiff.symm rfl rfl

theorem CircleFaceSeparator.north_open {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (i j : ℤ) (h : S.north i j ≠ 0) :
    ω (circleVerticalEdge i j) = true := by
  apply frontier_edge_open S _ (i-1,j) (i,j) (by
    simpa only [sub_add_cancel] using horizontalAdj (i-1) j)
  · have hh := circleVerticalEdge_dual i j
    rw [hh]
    apply Subtype.ext
    simp [circleHorizontalEdge,edgeOfAdjacent]
  · intro hiff
    apply h
    classical
    apply sub_eq_zero.mpr
    unfold indicator
    exact if_congr hiff rfl rfl

/-- Across the eastward dual ray from the plaquette with lower-left label x
the signed crossing number of the open frontier is one. All terms after
this finite sum vanish by the outer support bound. -/
theorem CircleFaceSeparator.east_ray_flux {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) :
    (∑ k ∈ Finset.range (L + L/4 + 1), S.north (x.1 + (k:ℤ) + 1) x.2) = 1 := by
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.range n, S.north (x.1+(k:ℤ)+1) x.2) =
        S.indicator x.1 x.2 - S.indicator (x.1+(n:ℤ)) x.2 := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [Finset.sum_range_succ,hn]
      simp only [north, Nat.cast_add, Nat.cast_one, add_assoc]
      abel
  rw [hsum]
  have hx : x ∈ S.faces := S.inner (by
    simp only [circleSeedFaces,Set.mem_prod,Set.mem_Icc]
    omega)
  have hout : (x.1 + ((L + L/4 + 1 : ℕ) : ℤ),x.2) ∉ S.faces := by
    intro hi
    have hh := S.outer hi
    simp only [circleSeedFaces,Set.mem_prod,Set.mem_Icc,Nat.cast_add,
      Nat.cast_one] at hh
    omega
  change S.indicator x.1 x.2 - S.indicator (x.1 + ((L + L/4 + 1 : ℕ) : ℤ)) x.2 = 1
  rw [indicator, indicator, if_pos (show (x.1,x.2) ∈ S.faces from hx), if_neg hout]; norm_num

#print axioms CircleFaceSeparator.frontier_balance
#print axioms CircleFaceSeparator.east_open
#print axioms CircleFaceSeparator.north_open
#print axioms CircleFaceSeparator.east_ray_flux
#print axioms circleSeedStarts_card
#print axioms finite_circle_face_separator
end Q23.Repair
