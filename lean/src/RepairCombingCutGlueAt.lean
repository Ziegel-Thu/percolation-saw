import RepairCombingCutGlueAdhesions

open Set
namespace Q23.Repair

/-- Attach the right tree's root below any chosen node of the left
tree. Its ancestors on the left are exactly the ancestors of that node. -/
inductive AttachedBandNode (J K : Type*) [PartialOrder J] (atNode : J) where
  | left : J → AttachedBandNode J K atNode
  | right : K → AttachedBandNode J K atNode

namespace AttachedBandNode
variable {J K : Type*} [PartialOrder J] [PartialOrder K] {atNode : J}

def le : AttachedBandNode J K atNode → AttachedBandNode J K atNode → Prop
  | left j, left k => j ≤ k
  | left j, right _ => j ≤ atNode
  | right _, left _ => False
  | right j, right k => j ≤ k

instance : PartialOrder (AttachedBandNode J K atNode) where
  le := le
  le_refl a := by cases a <;> exact le_rfl
  le_trans a b c h h' := by
    cases a <;> cases b <;> cases c
    all_goals change le _ _ at h h' ⊢
    all_goals simp only [le] at h h' ⊢
    all_goals first | contradiction | assumption | exact h.trans h'
  le_antisymm a b h h' := by
    cases a <;> cases b
    all_goals change le _ _ at h h'
    all_goals simp only [le] at h h'
    all_goals first | contradiction | exact congrArg left (le_antisymm h h') |
      exact congrArg right (le_antisymm h h')


@[simp] theorem left_le_left (x y : J) :
    (left x : AttachedBandNode J K atNode) ≤ left y ↔ x ≤ y := Iff.rfl
@[simp] theorem right_le_right (x y : K) :
    (right x : AttachedBandNode J K atNode) ≤ right y ↔ x ≤ y := Iff.rfl
@[simp] theorem left_le_right (x : J) (y : K) :
    (left x : AttachedBandNode J K atNode) ≤ right y ↔ x ≤ atNode := Iff.rfl
@[simp] theorem not_right_le_left (x : K) (y : J) :
    ¬ (right x : AttachedBandNode J K atNode) ≤ left y := id

theorem root_le (L : RootNode J) (x : AttachedBandNode J K atNode) :
    left L.root ≤ x := by
  cases x with
  | left j => exact L.least j
  | right _ => exact L.least atNode

theorem ancestors_comparable (hj : AncestorsComparable J) (hk : AncestorsComparable K) :
    AncestorsComparable (AttachedBandNode J K atNode) := by
  intro x y z hx hy
  cases x <;> cases y <;> cases z <;>
    simp_all only [left_le_left,right_le_right,left_le_right,not_right_le_left]
  all_goals first | exact hj hx hy | exact hk hx hy | tauto

def depth (dj : J → ℕ) (dk : K → ℕ) (offset : ℕ) : AttachedBandNode J K atNode → ℕ
  | left x => dj x
  | right x => offset+dk x

theorem depth_strict (dj : J → ℕ) (dk : K → ℕ) (offset : ℕ)
    (djS : StrictMono dj) (dkS : StrictMono dk) (hoff : ∀ x, dj x < offset) :
    StrictMono (depth (atNode := atNode) dj dk offset) := by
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

def trace (U : Set J) (V : Set K) : Set (AttachedBandNode J K atNode) :=
  fun j => match j with
  | left x => x ∈ U
  | right x => x ∈ V

@[simp] theorem left_mem_trace {U : Set J} {V : Set K} {x : J} :
    left x ∈ trace (atNode := atNode) U V ↔ x ∈ U := Iff.rfl

@[simp] theorem right_mem_trace {U : Set J} {V : Set K} {x : K} :
    right x ∈ trace (atNode := atNode) U V ↔ x ∈ V := Iff.rfl

/-- The essential-curve glue step for one vertex's occurrence subtree.
When a vertex occurs on both sides it belongs to the adhesion and hence
to both attachment bags. When it occurs on just one side, the old
occurrence subtree is unchanged. -/
theorem rooted_trace {R : RootNode K} {U : Set J} {V : Set K}
    (hU : U = ∅ ∨ RootedBagSubtree U) (hV : V = ∅ ∨ RootedBagSubtree V)
    (hBoth : U.Nonempty → V.Nonempty → atNode ∈ U ∧ R.root ∈ V)
    (hSome : U.Nonempty ∨ V.Nonempty) : RootedBagSubtree (trace (atNode := atNode) U V) := by
  rcases hU with rfl | hU
  · rcases hV with rfl | hV
    · simpa using hSome
    · obtain ⟨r,hr,hl,hs⟩ := hV
      refine ⟨right r,right_mem_trace.mpr hr,?_,?_⟩
      · intro u hu
        cases u with
        | left j => exact (notMem_empty _ (left_mem_trace.mp hu)).elim
        | right k => exact (right_le_right (atNode := atNode) r k).mpr (hl k (right_mem_trace.mp hu))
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
        | left j => exact (left_le_left (atNode := atNode) r j).mpr (hl j (left_mem_trace.mp hu))
        | right k => exact (notMem_empty _ (right_mem_trace.mp hu)).elim
      · intro u hu z hrz hzu
        cases u with
        | left j =>
          cases z with
          | left l => exact left_mem_trace.mpr (hs j (left_mem_trace.mp hu) l hrz hzu)
          | right k => exact (not_right_le_left _ _ hzu).elim
        | right k => exact (notMem_empty _ (right_mem_trace.mp hu)).elim
    · obtain ⟨u,hu,huLe,huConv⟩ := hU
      obtain ⟨v,hv,hvLe,hvConv⟩ := hV
      obtain ⟨hAt,hRoot⟩ := hBoth ⟨u,hu⟩ ⟨v,hv⟩
      refine ⟨left u,left_mem_trace.mpr hu,?_,?_⟩
      · intro x hx
        cases x with
        | left j => exact huLe j (left_mem_trace.mp hx)
        | right j => exact huLe atNode hAt
      · intro x hx z huz hzx
        cases x with
        | left j =>
          cases z with
          | left l => exact left_mem_trace.mpr (huConv j (left_mem_trace.mp hx) l huz hzx)
          | right l => exact (not_right_le_left _ _ hzx).elim
        | right j =>
          cases z with
          | left l => exact left_mem_trace.mpr (huConv atNode hAt l huz hzx)
          | right l =>
            have he : v = R.root := le_antisymm (hvLe _ hRoot) (R.least v)
            exact right_mem_trace.mpr (hvConv j (right_mem_trace.mp hx) l
              (he.symm ▸ R.least l) hzx)

end AttachedBandNode

namespace PlacedBandBags
variable {G : FiniteMultigraph} {E E' : Set G.Edge} {k : ℕ}
    {J K : Type*} [PartialOrder J] [PartialOrder K]

/-- Glue across one real adhesion without any increase of the capacity.
Only vertices genuinely shared by the two parts must occur in the attachment and the right root. -/
def joinAt (A : PlacedBandBags G E k J) (B : PlacedBandBags G E' k K) (j₀ : J)
    (hSeam : ∀ v, {j | v ∈ A.bag j}.Nonempty → {j | v ∈ B.bag j}.Nonempty →
      v ∈ A.bag j₀ ∧ v ∈ B.bag B.root.root) :
    PlacedBandBags G (E ∪ E') k (AttachedBandNode J K j₀) where
  root := ⟨AttachedBandNode.left A.root.root, AttachedBandNode.root_le A.root⟩
  offset := A.offset+B.offset
  depth := AttachedBandNode.depth A.depth B.depth A.offset
  depth_strict := AttachedBandNode.depth_strict _ _ _ A.depth_strict B.depth_strict A.depth_lt
  depth_lt := by
    intro j
    cases j with
    | left i =>
      change A.depth i < A.offset+B.offset
      have := A.depth_lt i
      omega
    | right i =>
      change A.offset+B.depth i < A.offset+B.offset
      have := B.depth_lt i
      omega
  ancestors := AttachedBandNode.ancestors_comparable A.ancestors B.ancestors
  bag := fun j => match j with
    | .left i => A.bag i
    | .right i => B.bag i
  size := by
    intro j
    cases j with
    | left i => exact A.size i
    | right i => exact B.size i
  trace := by
    intro v hv
    let U : Set J := {j | v ∈ A.bag j}
    let V : Set K := {j | v ∈ B.bag j}
    have hTrace : {j : AttachedBandNode J K j₀ | v ∈
        (match j with | .left i => A.bag i | .right i => B.bag i)} =
        AttachedBandNode.trace (atNode := j₀) U V := by
      ext j
      cases j <;> rfl
    rw [hTrace] at hv ⊢
    have hu : U = ∅ ∨ RootedBagSubtree U := by
      by_cases h : U.Nonempty
      · exact Or.inr (A.trace v h)
      · exact Or.inl (not_nonempty_iff_eq_empty.mp h)
    have hw : V = ∅ ∨ RootedBagSubtree V := by
      by_cases h : V.Nonempty
      · exact Or.inr (B.trace v h)
      · exact Or.inl (not_nonempty_iff_eq_empty.mp h)
    obtain ⟨j,hj⟩ := hv
    apply AttachedBandNode.rooted_trace (R := B.root) hu hw (hSeam v)
    cases j with
    | left i => exact Or.inl ⟨i,hj⟩
    | right i => exact Or.inr ⟨i,hj⟩
  edge_support := by
    intro e he
    rcases he with he | he
    · obtain ⟨j,hs,ht⟩ := A.edge_support e he
      exact ⟨AttachedBandNode.left j,hs,ht⟩
    · obtain ⟨j,hs,ht⟩ := B.edge_support e he
      exact ⟨AttachedBandNode.right j,hs,ht⟩

end PlacedBandBags
end Q23.Repair
#print axioms Q23.Repair.AttachedBandNode.rooted_trace
#print axioms Q23.Repair.PlacedBandBags.joinAt
