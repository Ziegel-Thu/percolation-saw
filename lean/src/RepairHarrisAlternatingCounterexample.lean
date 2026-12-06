import RepairHarrisGeometryData

open Set
namespace Q23.RepairPercolation.Harris

private def E (x y : Vertex) (h : latticeAdj x y) : Edge := edgeOfAdjacent x y h

private def H (x y : ℤ) : Edge :=
  E (x,y) (x+1,y) (by simp [latticeAdj, show x-(x+1) = -1 by omega])

private def V (x y : ℤ) : Edge :=
  E (x,y) (x,y+1) (by simp [latticeAdj, show y-(y+1) = -1 by omega])

private theorem H_eq_H {x y u v : ℤ} (h : H x y = H u v) : x = u ∧ y = v := by
  have h' := congrArg Subtype.val h
  change s((x,y),(x+1,y)) = s((u,v),(u+1,v)) at h'
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Prod.mk.inj h₁
  · have a := congrArg Prod.fst h₁
    have b := congrArg Prod.fst h₂
    simp at a b
    omega

private theorem V_eq_V {x y u v : ℤ} (h : V x y = V u v) : x = u ∧ y = v := by
  have h' := congrArg Subtype.val h
  change s((x,y),(x,y+1)) = s((u,v),(u,v+1)) at h'
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Prod.mk.inj h₁
  · have a := congrArg Prod.snd h₁
    have b := congrArg Prod.snd h₂
    simp at a b
    omega

private theorem H_ne_V (x y u v : ℤ) : H x y ≠ V u v := by
  intro h
  have h' := congrArg Subtype.val h
  change s((x,y),(x+1,y)) = s((u,v),(u,v+1)) at h'
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    have a := congrArg Prod.fst h₁ <;> have b := congrArg Prod.fst h₂ <;>
    simp at a b <;> omega

private theorem dualH (x y : ℤ) : dualEdge (H x y) = V x (y-1) :=
  dual_horizontal (x,y)

private theorem dualV (x y : ℤ) : dualEdge (V x y) = H (x-1) y :=
  dual_vertical (x,y)

/-- One horizontal ray on row 2, with two teeth down to the upper corners
of the primal box at radius one. All other primal edges are closed. -/
noncomputable def nonalternatingEnvironment : Environment := fun e =>
  @decide (e = V (-1) 1 ∨ e = V 1 1 ∨ ∃ x : ℤ, -1 ≤ x ∧ e = H x 2)
    (Classical.propDecidable _)

private theorem envH (x y : ℤ) :
    nonalternatingEnvironment (H x y) = true ↔ -1 ≤ x ∧ y = 2 := by
  simp only [nonalternatingEnvironment, decide_eq_true_eq, H_ne_V, false_or]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨rfl,rfl⟩ := H_eq_H h
    exact ⟨hu,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨x,h,rfl⟩

private theorem envV (x y : ℤ) :
    nonalternatingEnvironment (V x y) = true ↔ (x = -1 ∨ x = 1) ∧ y = 1 := by
  simp only [nonalternatingEnvironment, decide_eq_true_eq]
  constructor
  · rintro (h | h | ⟨u,_,h⟩)
    · obtain ⟨rfl,rfl⟩ := V_eq_V h
      exact ⟨Or.inl rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := V_eq_V h
      exact ⟨Or.inr rfl,rfl⟩
    · exact (H_ne_V u 2 x y h.symm).elim
  · rintro ⟨rfl | rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem dualH_open (x y : ℤ) (h : y ≠ 1) :
    dualEnvironment nonalternatingEnvironment (H x y) = true := by
  have he : dualEdgeEquiv (V (x+1) y) = H x y := by
    change dualEdge (V (x+1) y) = H x y
    rw [dualV, show x+1-1=x by omega]
  rw [← he]
  simp only [dualEnvironment, Equiv.symm_apply_apply, Bool.not_eq_true']
  have hh : nonalternatingEnvironment (V (x+1) y) ≠ true := fun h' => h ((envV _ _).1 h').2
  simpa using hh

private theorem dualV_open (x y : ℤ) (h : x < -1 ∨ y ≠ 1) :
    dualEnvironment nonalternatingEnvironment (V x y) = true := by
  have he : dualEdgeEquiv (H x (y+1)) = V x y := by
    change dualEdge (H x (y+1)) = V x y
    rw [dualH, show y+1-1=y by omega]
  rw [← he]
  simp only [dualEnvironment, Equiv.symm_apply_apply, Bool.not_eq_true']
  have hh : nonalternatingEnvironment (H x (y+1)) ≠ true := fun h' => by
    have hh := (envH _ _).1 h'
    rcases h with hx | hy
    · omega
    · omega
  simpa using hh

private theorem openH {ω : Environment} (x y : ℤ) (h : ω (H x y) = true) :
    openAdj ω (x,y) (x+1,y) :=
  ⟨by simp [latticeAdj, show x-(x+1) = -1 by omega], h⟩

private theorem openV {ω : Environment} (x y : ℤ) (h : ω (V x y) = true) :
    openAdj ω (x,y) (x,y+1) :=
  ⟨by simp [latticeAdj, show y-(y+1) = -1 by omega], h⟩

private theorem openSymm {ω : Environment} {x y : Vertex} :
    openAdj ω x y → openAdj ω y x := by
  rintro ⟨ha,ho⟩
  have hs : latticeAdj y x := by
    unfold latticeAdj at ha ⊢
    rw [show y.1-x.1 = -(x.1-y.1) by omega, show y.2-x.2 = -(x.2-y.2) by omega]
    simpa only [Int.natAbs_neg] using ha
  refine ⟨hs, ?_⟩
  have he : edgeOfAdjacent y x hs = edgeOfAdjacent x y ha := Subtype.ext Sym2.eq_swap
  rwa [he]

private theorem walkMono {r s : Vertex → Vertex → Prop} {x y : Vertex}
    (h : Relation.ReflTransGen r x y) (hm : ∀ a b, r a b → s a b) :
    Relation.ReflTransGen s x y := by
  induction h with
  | refl => exact .refl
  | tail _ hh ih => exact .tail ih (hm _ _ hh)

private theorem walkSymm {r : Vertex → Vertex → Prop}
    (hr : ∀ a b, r a b → r b a) {x y : Vertex} (h : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ hh ih => exact (Relation.ReflTransGen.single (hr _ _ hh)).trans ih

private theorem intWalk {r : Vertex → Vertex → Prop} (f : ℤ → Vertex) {a b : ℤ}
    (hab : a ≤ b) (h : ∀ x, a ≤ x → x < b → r (f x) (f (x+1))) :
    Relation.ReflTransGen r (f a) (f b) := by
  have aux (n : ℕ) (hn : a + (n : ℤ) ≤ b) :
      Relation.ReflTransGen r (f a) (f (a + (n : ℤ))) := by
    induction n with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen r (f a) (f a))
    | succ n ih =>
      have hp := ih (by omega)
      have hs := h (a + (n : ℤ)) (by omega) (by omega)
      have he : a + (n : ℤ) + 1 = a + ((n+1 : ℕ) : ℤ) := by omega
      rw [he] at hs
      exact .tail hp hs
  have he : a + (Int.toNat (b-a) : ℤ) = b := by omega
  simpa only [he] using aux (Int.toNat (b-a)) (by omega)

private theorem intWalkBoth {r : Vertex → Vertex → Prop} (f : ℤ → Vertex)
    (hr : ∀ a b, r a b → r b a) {a b : ℤ}
    (h : ∀ x, min a b ≤ x → x < max a b → r (f x) (f (x+1))) :
    Relation.ReflTransGen r (f a) (f b) := by
  by_cases hab : a ≤ b
  · exact intWalk f hab (by simpa [min_eq_left hab, max_eq_right hab] using h)
  · have hba : b ≤ a := by omega
    apply walkSymm hr
    exact intWalk f hba (by simpa [min_eq_right hba, max_eq_left hba] using h)

private theorem primalRay {x y : ℤ} (hx : -1 ≤ x) (hy : -1 ≤ y) :
    Relation.ReflTransGen (openAdj nonalternatingEnvironment) (x,2) (y,2) :=
  intWalkBoth (fun i => (i,2)) (fun _ _ => openSymm) fun i hi _ =>
    openH i 2 ((envH i 2).2 ⟨by omega,rfl⟩)

private theorem dualLineH (y : ℤ) (hy : y ≠ 1) (a b : ℤ) :
    Relation.ReflTransGen (openAdj (dualEnvironment nonalternatingEnvironment)) (a,y) (b,y) :=
  intWalkBoth (fun x => (x,y)) (fun _ _ => openSymm) fun x _ _ => openH x y (dualH_open x y hy)

private theorem dualLineV (x : ℤ) (a b : ℤ) (hv : x < -1 ∨ max a b ≤ 1) :
    Relation.ReflTransGen (openAdj (dualEnvironment nonalternatingEnvironment)) (x,a) (x,b) :=
  intWalkBoth (fun y => (x,y)) (fun _ _ => openSymm) fun y _ hy =>
    openV x y (dualV_open x y (hv.imp_right (by omega)))

private theorem dualToZero (x y : ℤ) :
    Relation.ReflTransGen (openAdj (dualEnvironment nonalternatingEnvironment)) (x,y) (0,0) := by
  by_cases h : y ≤ 1
  · exact (dualLineV x y 0 (Or.inr (by omega))).trans (dualLineH 0 (by omega) x 0)
  · exact (dualLineH y (by omega) x (-2)).trans
      ((dualLineV (-2) y 0 (Or.inl (by omega))).trans (dualLineH 0 (by omega) (-2) 0))

theorem nonalternating_dual_unique : UniqueInfinite (dualEnvironment nonalternatingEnvironment) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ _ _
  exact (dualToZero x y).trans (walkSymm (fun _ _ => openSymm) (dualToZero u v))

private def onRay (v : Vertex) : Prop :=
  (v = (-1,1) ∨ v = (1,1)) ∨ (v.2 = 2 ∧ -1 ≤ v.1)

private theorem rayEnd {x y : Vertex} (h : openAdj nonalternatingEnvironment x y) :
    onRay x := by
  obtain ⟨ha,ho⟩ := h
  change nonalternatingEnvironment (E x y ha) = true at ho
  simp only [nonalternatingEnvironment, decide_eq_true_eq] at ho
  rcases ho with hh | hh | ⟨u,hu,hh⟩
  · have h' := congrArg Subtype.val hh
    change s(x,y) = s(((-1 : ℤ), (1 : ℤ)), ((-1 : ℤ), (1 : ℤ)+1)) at h'
    rcases Sym2.eq_iff.mp h' with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [onRay]
  · have h' := congrArg Subtype.val hh
    change s(x,y) = s(((1 : ℤ), (1 : ℤ)), ((1 : ℤ), (1 : ℤ)+1)) at h'
    rcases Sym2.eq_iff.mp h' with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [onRay]
  · have h' := congrArg Subtype.val hh
    change s(x,y) = s((u,2),(u+1,2)) at h'
    rcases Sym2.eq_iff.mp h' with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [onRay] <;> omega

private theorem infinite_onRay (v : Vertex) (h : inInfiniteCluster nonalternatingEnvironment v) :
    onRay v := by
  by_contra hn
  apply h
  apply Set.Finite.subset (Set.finite_singleton v)
  intro w hw
  change Relation.ReflTransGen (openAdj nonalternatingEnvironment) v w at hw
  induction hw with
  | refl => exact Set.mem_singleton v
  | @tail b c _ hc hb =>
    have he : b = v := hb
    subst b
    exact (hn (rayEnd hc)).elim

private theorem primalToRay {v : Vertex} (h : onRay v) :
    Relation.ReflTransGen (openAdj nonalternatingEnvironment) v (-1,2) := by
  rcases h with (rfl | rfl) | ⟨hy,hx⟩
  · exact .single (openV (-1) 1 ((envV _ _).2 ⟨Or.inl rfl,rfl⟩))
  · exact (Relation.ReflTransGen.single (openV 1 1 ((envV _ _).2 ⟨Or.inr rfl,rfl⟩))).trans
      (primalRay (by omega) (by omega))
  · obtain ⟨x,y⟩ := v
    change y = 2 at hy
    subst y
    exact primalRay hx (by omega)

theorem nonalternating_primal_unique : UniqueInfinite nonalternatingEnvironment := by
  intro v w hv hw
  exact (primalToRay (infinite_onRay v hv)).trans
    (walkSymm (fun _ _ => openSymm) (primalToRay (infinite_onRay w hw)))

private theorem exteriorSymm {ω : Environment} {lo hi : ℤ} (x y : Vertex)
    (h : squareExteriorAdj lo hi ω x y) : squareExteriorAdj lo hi ω y x :=
  ⟨openSymm h.1, fun hn => h.2 ⟨hn.2,hn.1⟩⟩

private theorem primalArm (x : ℤ) (hx : x = -1 ∨ x = 1) :
    (squareExteriorCluster (-1) 1 nonalternatingEnvironment (x,1)).Infinite := by
  let r := squareExteriorAdj (-1) 1 nonalternatingEnvironment
  have hy : r (x,1) (x,2) :=
    ⟨openV x 1 ((envV _ _).2 ⟨hx,rfl⟩), fun h => by
      have h₂ := h.2
      simp [square] at h₂⟩
  let f : ℕ → Vertex := fun k => (k,2)
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg Prod.fst hij
    change (i : ℤ) = (j : ℤ) at h
    omega
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨k,rfl⟩
  apply (Relation.ReflTransGen.single hy).trans
  apply intWalkBoth (fun j => (j,2)) exteriorSymm
  intro j hj hj'
  have hh : -1 ≤ j := by rcases hx with hx | hx <;> omega
  exact ⟨openH j 2 ((envH _ _).2 ⟨hh,rfl⟩), fun h => by
    have h₁ := h.1
    simp [square] at h₁⟩

private theorem dualTopArm :
    (squareExteriorCluster (-1) 0 (dualEnvironment nonalternatingEnvironment) (-1,0)).Infinite := by
  let f : ℕ → Vertex := fun k => (-1-(k : ℤ),0)
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg Prod.fst hij
    change -1-(i : ℤ) = -1-(j : ℤ) at h
    omega
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨k,rfl⟩
  apply intWalkBoth (fun j => (j,0)) exteriorSymm
  intro j hj hj'
  have hj'' : j < -1 := by omega
  exact ⟨openH j 0 (dualH_open _ _ (by omega)), fun h => by
    have h₁ := h.1
    change -1 ≤ j ∧ _ at h₁
    omega⟩

private theorem dualBottomArm :
    (squareExteriorCluster (-1) 0 (dualEnvironment nonalternatingEnvironment) (-1,-1)).Infinite := by
  let f : ℕ → Vertex := fun k => (-1,-1-(k : ℤ))
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg Prod.snd hij
    change -1-(i : ℤ) = -1-(j : ℤ) at h
    omega
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨k,rfl⟩
  apply intWalkBoth (fun j => (-1,j)) exteriorSymm
  intro j hj hj'
  have hj'' : j < -1 := by omega
  exact ⟨openV (-1) j (dualV_open _ _ (Or.inr (by omega))), fun h => by
    have h₁ := h.1
    change -1 ≤ (-1 : ℤ) ∧ (-1 : ℤ) ≤ 0 ∧ -1 ≤ j ∧ j ≤ 0 at h₁
    omega⟩

theorem nonalternating_mem_ZhangEvent :
    nonalternatingEnvironment ∈ ZhangEvent 1 := by
  refine ⟨⟨⟨⟨(-1,1), by norm_num [squareSide, square], primalArm (-1) (Or.inl rfl)⟩,
    ⟨(1,1), by norm_num [squareSide, square], primalArm 1 (Or.inr rfl)⟩⟩,
    ⟨(-1,0), by norm_num [squareSide, square]; decide, dualTopArm⟩⟩,
    ⟨(-1,-1), by norm_num [squareSide, square]; decide, dualBottomArm⟩⟩

/-- The existing hypotheses do not imply a physical crossing. In particular
neither box's corner can merely be assigned one side while leaving free its
exit direction. This is a counterexample to the unchanged finite reduction. -/
theorem nonalternating_counterexample :
    ∃ ω : Environment, ∃ n : ℕ, 0 < n ∧ ω ∈ ZhangEvent n ∧
      UniqueInfinite ω ∧ UniqueInfinite (dualEnvironment ω) ∧
      ¬ Nonempty (OpenDualCrossingWitness ω) :=
  ⟨nonalternatingEnvironment, 1, by omega, nonalternating_mem_ZhangEvent,
    nonalternating_primal_unique, nonalternating_dual_unique, no_open_dual_crossing _⟩

/-- The exact universally quantified statement of the original gap is false.
This proof imports the definitions and no copy of the original placeholder. -/
theorem not_finite_alternating_crossing :
    ¬ (∀ (ω : Environment) (n : ℕ), 0 < n → ω ∈ ZhangEvent n →
      UniqueInfinite ω → UniqueInfinite (dualEnvironment ω) →
      Nonempty (OpenDualCrossingWitness ω)) := by
  intro h
  obtain ⟨ω,n,hn,ha,hu,hd,hno⟩ := nonalternating_counterexample
  exact hno (h ω n hn ha hu hd)

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.nonalternating_counterexample
#print axioms Q23.RepairPercolation.Harris.not_finite_alternating_crossing
