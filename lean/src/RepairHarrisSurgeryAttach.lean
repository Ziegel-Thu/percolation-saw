import RepairHarrisSurgeryPortSpec

open Set
namespace Q23.RepairPercolation.Harris

private theorem exterior_left_boundary {n : ℕ} {ω : Environment} {x y : Vertex}
    (h : exteriorAdj n ω x y) (hx : x ∈ diamond n) : x ∈ diamondBoundary n :=
  diamond_exit_boundary n x y hx (fun hy => h.2 ⟨hx,hy⟩) (h.1.choose)

private theorem exterior_right_boundary {n : ℕ} {ω : Environment} {x y : Vertex}
    (h : exteriorAdj n ω x y) (hy : y ∈ diamond n) : y ∈ diamondBoundary n :=
  exterior_left_boundary (y := x) ⟨openAdj_symmetric ω h.1, fun q => h.2 q.symm⟩ hy

private theorem exterior_cluster_inside_boundary {n : ℕ} {ω : Environment}
    {a x : Vertex} (ha : a ∈ diamondBoundary n)
    (h : x ∈ exteriorCluster n ω a) (hx : x ∈ diamond n) : x ∈ diamondBoundary n := by
  cases h with
  | refl => exact ha
  | tail _ hh => exact exterior_right_boundary hh hx

theorem actual_diamond_surgery_attach : DiamondSurgeryFanAttach := by
  intro n a F ω ω' ha hdis hex
  let R : Vertex → Vertex → Prop := fun x y => F.adj x y ∧ x ≠ F.v ∧ y ≠ F.v
  let W (i : Fin 3) : Set Vertex := {x | Relation.ReflTransGen R (a i) x}
  let C (i : Fin 3) : Set Vertex := exteriorCluster n ω (a i)
  have hin : F.v ∈ diamond n := Nat.le_of_lt F.v_interior
  have nbd : F.v ∉ diamondBoundary n := Nat.ne_of_lt F.v_interior
  have clearly (i : Fin 3) : a i ∈ diamond n := le_of_eq (ha i).1
  have wire_in (i : Fin 3) {x : Vertex} (hx : x ∈ W i) : x ∈ diamond n := by
    cases hx with
    | refl => exact clearly i
    | tail _ h => exact (F.internal h.1).2.2
  have wire_bp (i : Fin 3) {x : Vertex} (hx : x ∈ W i)
      (hb : x ∈ diamondBoundary n) : x = a i := by
    have hexport : ∃ j, a j = x := by
      cases hx with
      | refl => exact ⟨i,rfl⟩
      | tail _ hh => exact F.ports (F.symm hh.1) hb
    obtain ⟨j,rfl⟩ := hexport
    by_contra he
    exact F.separates i j (fun hij => he (congrArg a hij.symm)) hx
  have old_bp (i : Fin 3) {x : Vertex} (hx : x ∈ C i)
      (hy : x ∈ diamond n) : x ∈ diamondBoundary n :=
    exterior_cluster_inside_boundary (ha i).1 hx hy
  have exterior_deleted {x y : Vertex} (h : exteriorAdj n ω x y) :
      deletedAdj ω' F.v x y := by
    refine ⟨(hex x y).mpr (Or.inr h),?_,?_⟩
    · intro he
      subst x
      exact nbd (exterior_left_boundary h hin)
    · intro he
      subst y
      exact nbd (exterior_right_boundary h hin)
  have stable (i : Fin 3) {x y : Vertex} (hx : x ∈ W i ∪ C i)
      (step : deletedAdj ω' F.v x y) : y ∈ W i ∪ C i := by
    rcases hx with hw | hc
    · rcases (hex x y).mp step.1 with hh | he
      · exact Or.inl ((show Relation.ReflTransGen R (a i) x from hw).tail ⟨hh,step.2⟩)
      · have eq := wire_bp i hw (exterior_left_boundary he (wire_in i hw))
        subst x
        exact Or.inr (Relation.ReflTransGen.single he)
    · rcases (hex x y).mp step.1 with hh | he
      · obtain ⟨j,hj⟩ := F.ports hh (old_bp i hc (F.internal hh).2.1)
        have eq : i = j := by
          by_contra hne
          exact hdis i j hne (hj.symm ▸ hc)
        subst j
        subst x
        exact Or.inl (Relation.ReflTransGen.single ⟨hh,step.2⟩)
      · exact Or.inr ((show Relation.ReflTransGen (exteriorAdj n ω) (a i) x from hc).tail he)
  have closed (i : Fin 3) {x : Vertex} (h : x ∈ deletedCluster ω' F.v (a i)) :
      x ∈ W i ∪ C i := by
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ step ih => exact stable i ih step
  refine ⟨a,fun i => ⟨?_,?_⟩,?_⟩
  · exact Relation.ReflTransGen.mono (fun x y h => (hex x y).mpr (Or.inl h))
      _ _ (F.connects i)
  · exact (ha i).2.mono (fun x h => Relation.ReflTransGen.mono
      (fun _ _ step => exterior_deleted step) _ _ h)
  · intro i j hn h
    rcases closed i h with hw | hc
    · exact F.separates i j hn hw
    · exact hdis i j hn hc

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_diamond_surgery_attach
