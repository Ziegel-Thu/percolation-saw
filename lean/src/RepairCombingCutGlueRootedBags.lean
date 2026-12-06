import RepairCombingCutTwoForestBags

open Set
namespace Q23.Repair

/-- The rooted node order of two branch-free band decompositions, attached
by an edge between their roots. In particular, a nonroot node of the
left tree is not made an ancestor of the whole right tree. -/
structure RootNode (J : Type*) [PartialOrder J] where
  root : J
  least : ∀ j, root ≤ j

inductive JoinedBandNode (J K : Type*) [PartialOrder J] (L : RootNode J) where
  | left : J → JoinedBandNode J K L
  | right : K → JoinedBandNode J K L

namespace JoinedBandNode
variable {J K : Type*} [PartialOrder J] [PartialOrder K] {L : RootNode J}

def le : JoinedBandNode J K L → JoinedBandNode J K L → Prop
  | left j, left k => j ≤ k
  | left j, right _ => j = L.root
  | right _, left _ => False
  | right j, right k => j ≤ k

instance : PartialOrder (JoinedBandNode J K L) where
  le := le
  le_refl a := by cases a <;> exact le_rfl
  le_trans a b c h h' := by
    cases a <;> cases b <;> cases c
    all_goals change le _ _ at h h' ⊢
    all_goals simp only [le] at h h' ⊢
    all_goals first | contradiction | assumption | exact h.trans h' |
      exact le_antisymm (h'.symm ▸ h) (L.least _)

  le_antisymm a b h h' := by
    cases a <;> cases b
    all_goals change le _ _ at h h'
    all_goals simp only [le] at h h'
    all_goals first | contradiction | exact congrArg left (le_antisymm h h') |
      exact congrArg right (le_antisymm h h')


@[simp] theorem left_le_left (x y : J) :
    (left x : JoinedBandNode J K L) ≤ left y ↔ x ≤ y := Iff.rfl
@[simp] theorem right_le_right (x y : K) :
    (right x : JoinedBandNode J K L) ≤ right y ↔ x ≤ y := Iff.rfl
@[simp] theorem left_le_right (x : J) (y : K) :
    (left x : JoinedBandNode J K L) ≤ right y ↔ x = L.root := Iff.rfl
@[simp] theorem not_right_le_left (x : K) (y : J) :
    ¬ (right x : JoinedBandNode J K L) ≤ left y := id

theorem root_le (x : JoinedBandNode J K L) : left L.root ≤ x := by
  cases x with
  | left j => exact L.least j
  | right k => rfl

theorem ancestors_comparable (hj : AncestorsComparable J) (hk : AncestorsComparable K) :
    AncestorsComparable (JoinedBandNode J K L) := by
  intro x y z hx hy
  cases x <;> cases y <;> cases z <;> simp_all only [left_le_left,right_le_right,left_le_right,not_right_le_left]
  all_goals first | trivial | exact Or.inl le_rfl | exact hj hx hy | exact hk hx hy | exact Or.inl hx | exact Or.inr hy

def depth (dj : J → ℕ) (dk : K → ℕ) (offset : ℕ) : JoinedBandNode J K L → ℕ
  | left x => dj x
  | right x => offset+dk x

theorem depth_strict (dj : J → ℕ) (dk : K → ℕ) (offset : ℕ)
    (djS : StrictMono dj) (dkS : StrictMono dk) (hoff : ∀ x, dj x < offset) :
    StrictMono (depth (L := L) dj dk offset) := by
  intro x y h
  have he := h.le
  cases x <;> cases y
  · apply djS
    exact lt_of_le_of_ne he (fun h' => h.ne (congrArg left h'))
  · exact lt_of_lt_of_le (hoff _) (Nat.le_add_right _ _)
  · exact (not_right_le_left _ _ he).elim
  · have he' := dkS (lt_of_le_of_ne he (fun h' => h.ne (congrArg right h')))
    dsimp [depth]
    omega

def trace (U : Set J) (V : Set K) : Set (JoinedBandNode J K L) :=
  fun j => match j with
  | left x => x ∈ U
  | right x => x ∈ V

@[simp] theorem left_mem_trace {U : Set J} {V : Set K} {x : J} :
    left x ∈ trace (L := L) U V ↔ x ∈ U := Iff.rfl

@[simp] theorem right_mem_trace {U : Set J} {V : Set K} {x : K} :
    right x ∈ trace (L := L) U V ↔ x ∈ V := Iff.rfl

theorem root_normalize {J : Type*} [PartialOrder J] {L : RootNode J}
    {U : Set J} (hU : RootedBagSubtree U) (hL : L.root ∈ U) :
    ∀ x ∈ U, ∀ j, j ≤ x → j ∈ U := by
  obtain ⟨r,hr,hl,hs⟩ := hU
  have he : r = L.root := le_antisymm (hl L.root hL) (L.least r)
  subst r
  exact fun x hx j hj => hs x hx j (L.least j) hj

/-- The essential-curve glue step for one vertex's occurrence subtree.
When a vertex occurs on both sides it belongs to the adhesion and hence
to both attachment bags. When it occurs on just one side, the old
occurrence subtree is unchanged. -/
theorem rooted_trace {R : RootNode K} {U : Set J} {V : Set K}
    (hU : U = ∅ ∨ RootedBagSubtree U) (hV : V = ∅ ∨ RootedBagSubtree V)
    (hBoth : U.Nonempty → V.Nonempty → L.root ∈ U ∧ R.root ∈ V)
    (hSome : U.Nonempty ∨ V.Nonempty) : RootedBagSubtree (trace (L := L) U V) := by
  rcases hU with rfl | hU
  · rcases hV with rfl | hV
    · simpa using hSome
    · obtain ⟨r,hr,hl,hs⟩ := hV
      refine ⟨right r,right_mem_trace.mpr hr,?_,?_⟩
      · intro u hu
        cases u with
        | left j => exact (notMem_empty _ (left_mem_trace.mp hu)).elim
        | right k => exact (right_le_right (L := L) r k).mpr (hl k (right_mem_trace.mp hu))
      · intro u hu z hrz hzu
        cases u with
        | left j => exact (notMem_empty _ (left_mem_trace.mp hu)).elim
        | right k =>
          cases z with
          | left l => exact (not_right_le_left _ _ hrz).elim
          | right l => exact right_mem_trace.mpr (hs k (right_mem_trace.mp hu) l hrz hzu)
  · rcases hV with rfl | hV
    · obtain ⟨r,hr,hl,hs⟩ := hU
      refine ⟨left r,left_mem_trace.mpr hr,?_,?_⟩
      · intro u hu
        cases u with
        | left j => exact (left_le_left (L := L) r j).mpr (hl j (left_mem_trace.mp hu))
        | right k => exact (notMem_empty _ (right_mem_trace.mp hu)).elim
      · intro u hu z hrz hzu
        cases u with
        | left j =>
          cases z with
          | left l => exact left_mem_trace.mpr (hs j (left_mem_trace.mp hu) l hrz hzu)
          | right k => exact (not_right_le_left _ _ hzu).elim
        | right k => exact (notMem_empty _ (right_mem_trace.mp hu)).elim
    · have hUs := hU
      have hVs := hV
      obtain ⟨a,ha,_,_⟩ := hUs
      obtain ⟨b,hb,_,_⟩ := hVs
      obtain ⟨hL,hR⟩ := hBoth ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨left L.root,left_mem_trace.mpr hL,fun x _ => root_le x,?_⟩
      intro u hu z _ hzu
      cases u with
      | left j =>
        cases z with
        | left l => exact left_mem_trace.mpr (root_normalize hU hL j (left_mem_trace.mp hu) l hzu)
        | right k => exact (not_right_le_left _ _ hzu).elim
      | right j =>
        cases z with
        | left l =>
          have he : l = L.root := (left_le_right (L := L) l j).mp hzu
          exact left_mem_trace.mpr (he.symm ▸ hL)
        | right k => exact right_mem_trace.mpr (root_normalize hV hR j (right_mem_trace.mp hu) k hzu)

end JoinedBandNode
end Q23.Repair
#print axioms Q23.Repair.JoinedBandNode.ancestors_comparable
#print axioms Q23.Repair.JoinedBandNode.depth_strict

#print axioms Q23.Repair.JoinedBandNode.rooted_trace
