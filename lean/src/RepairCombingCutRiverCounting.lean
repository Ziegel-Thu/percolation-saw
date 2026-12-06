import RepairCombingCutTwoMarks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Set
namespace Q23.Repair

/-- In the ancestor order of a rooted tree, the ancestors of every node
form a chain. We use only this property of the ambient tree. -/
def AncestorsComparable (N : Type*) [PartialOrder N] : Prop :=
  ∀ ⦃x y z : N⦄, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x

/-- A nonempty connected node set in a rooted tree, represented by its
highest node and the closed ancestor intervals to all other nodes. -/
def RootedBagSubtree {N : Type*} [PartialOrder N] (U : Set N) : Prop :=
  ∃ r ∈ U, (∀ u ∈ U, r ≤ u) ∧
    ∀ u ∈ U, ∀ z, r ≤ z → z ≤ u → z ∈ U

theorem RootedBagSubtree.union_of_inter {N : Type*} [PartialOrder N]
    {U V : Set N} (ha : AncestorsComparable N)
    (hU : RootedBagSubtree U) (hV : RootedBagSubtree V) (hUV : (U ∩ V).Nonempty) :
    RootedBagSubtree (U ∪ V) := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := hU
  obtain ⟨v,hv,hv₁,hv₂⟩ := hV
  obtain ⟨w,hwU,hwV⟩ := hUV
  rcases ha (hu₁ w hwU) (hv₁ w hwV) with huv | hvu
  · refine ⟨u,Or.inl hu,?_ ,?_⟩
    · rintro x (hx | hx)
      · exact hu₁ x hx
      · exact huv.trans (hv₁ x hx)
    · rintro x (hx | hx) z huz hzx
      · exact Or.inl (hu₂ x hx z huz hzx)
      · rcases ha hzx (hv₁ x hx) with hzv | hvz
        · exact Or.inl (hu₂ w hwU z huz (hzv.trans (hv₁ w hwV)))
        · exact Or.inr (hv₂ x hx z hvz hzx)
  · refine ⟨v,Or.inr hv,?_ ,?_⟩
    · rintro x (hx | hx)
      · exact hvu.trans (hu₁ x hx)
      · exact hv₁ x hx
    · rintro x (hx | hx) z hvz hzx
      · rcases ha hzx (hu₁ x hx) with hzu | huz
        · exact Or.inr (hv₂ w hwV z hvz (hzu.trans (hu₁ w hwU)))
        · exact Or.inl (hu₂ x hx z huz hzx)
      · exact Or.inr (hv₂ x hx z hvz hzx)

theorem rootedSubtree_pairwise_helly {N ι : Type*} [PartialOrder N] [Fintype ι] [Nonempty ι]
    (depth : N → ℕ) (hd : StrictMono depth) (ha : AncestorsComparable N)
    (U : ι → Set N) (hU : ∀ i, RootedBagSubtree (U i))
    (hpair : ∀ i j, (U i ∩ U j).Nonempty) :
    ∃ x, ∀ i, x ∈ U i := by
  classical
  choose root hroot hle hint using hU
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => depth (root j))
    Finset.univ_nonempty
  refine ⟨root i,fun j => ?_⟩
  obtain ⟨w,hwi,hwj⟩ := hpair i j
  have hiw := hle i w hwi
  have hjw := hle j w hwj
  rcases ha hiw hjw with hij | hji
  · have hEq : root i = root j := (hij.eq_or_lt).resolve_right
      (fun hh => (not_lt_of_ge (hmax j (Finset.mem_univ _))) (hd hh))
    exact hEq.symm ▸ hroot j
  · exact hint j w hwj (root i) hji hiw

/-- Only elementary tree-decomposition data is needed for the river lower
bound: ancestor order, vertex bag traces, and a bag for each physical edge.
No min-max or treewidth/bramble duality is assumed. -/
structure AnnularSectionBags (G : FiniteMultigraph) (k : ℕ) (N : Type*) [PartialOrder N] where
  depth : N → ℕ
  depth_strict : StrictMono depth
  ancestors : AncestorsComparable N
  bags : N → Finset G.Vertex
  capacity : ∀ n, (bags n).card ≤ k
  vertex_support : ∀ v, RootedBagSubtree {n | v ∈ bags n}
  edge_support : ∀ e, ∃ n, G.src e ∈ bags n ∧ G.dst e ∈ bags n

namespace AnnularSectionBags
variable {G : FiniteMultigraph} {k : ℕ} {N : Type*} [PartialOrder N]

def trace (D : AnnularSectionBags G k N) (U : Set G.Vertex) : Set N :=
  {n | ∃ v ∈ U, v ∈ D.bags n}

theorem trace_union (D : AnnularSectionBags G k N) (U V : Set G.Vertex) :
    D.trace (U ∪ V) = D.trace U ∪ D.trace V := by
  ext n
  constructor
  · rintro ⟨v,hv|hv,h⟩
    · exact Or.inl ⟨v,hv,h⟩
    · exact Or.inr ⟨v,hv,h⟩
  · rintro (⟨v,hv,h⟩ | ⟨v,hv,h⟩)
    · exact ⟨v,Or.inl hv,h⟩
    · exact ⟨v,Or.inr hv,h⟩

theorem trace_nonempty_inter (D : AnnularSectionBags G k N) {U V : Set G.Vertex}
    (h : (U ∩ V).Nonempty) : (D.trace U ∩ D.trace V).Nonempty := by
  obtain ⟨v,hv,hw⟩ := h
  obtain ⟨n,hn,_,_⟩ := D.vertex_support v
  exact ⟨n,⟨v,hv,hn⟩,⟨v,hw,hn⟩⟩

theorem trace_of_incident_seq (D : AnnularSectionBags G k N) (m : ℕ)
    (v : Fin (m+1) → G.Vertex) (e : Fin m → G.Edge)
    (h : ∀ j, G.Incident (e j) (v j.castSucc) (v j.succ)) :
    RootedBagSubtree (D.trace (range v)) := by
  induction m with
  | zero =>
    have he : range v = {v 0} := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact mem_singleton_iff.mpr (congrArg v (Fin.ext (by have := j.isLt; change j.val = 0; omega)))
      · rintro rfl
        exact ⟨0,rfl⟩
    rw [he]
    have hh : D.trace {v 0} = {n | v 0 ∈ D.bags n} := by
      ext n
      constructor
      · rintro ⟨_,rfl,hn⟩
        exact hn
      · exact fun hn => ⟨v 0,rfl,hn⟩
    rw [hh]
    exact D.vertex_support _
  | succ m ih =>
    let v' : Fin (m+1) → G.Vertex := fun i => v i.castSucc
    let e' : Fin m → G.Edge := fun i => e i.castSucc
    have h' (j : Fin m) : G.Incident (e' j) (v' j.castSucc) (v' j.succ) := by
      have he : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      unfold v' e'
      rw [he]
      exact h j.castSucc
    have hU := ih v' e' h'
    let x := v (Fin.last (m+1))
    have hconvert : range v = range v' ∪ {x} := by
      ext y
      constructor
      · rintro ⟨j,rfl⟩
        by_cases he : j.val < m+1
        · exact Or.inl ⟨⟨j.val,he⟩,rfl⟩
        · exact Or.inr (mem_singleton_iff.mpr (congrArg v (Fin.ext (by have := j.isLt; simp; omega))))
      · rintro (⟨j,rfl⟩ | h)
        · exact ⟨j.castSucc,rfl⟩
        · exact ⟨Fin.last (m+1),(mem_singleton_iff.mp h).symm⟩
    rw [hconvert,D.trace_union]
    have hV : D.trace {x} = {n | x ∈ D.bags n} := by
      ext n
      constructor
      · rintro ⟨_,rfl,hn⟩
        exact hn
      · exact fun hn => ⟨x,rfl,hn⟩
    rw [hV]
    apply hU.union_of_inter D.ancestors (D.vertex_support x)
    let j := Fin.last m
    obtain ⟨n,h₁,h₂⟩ := D.edge_support (e j)
    rcases h j with h₁' | h₂'
    · refine ⟨n,⟨v' j,⟨j,rfl⟩,?_⟩,?_⟩
      · change v j.castSucc ∈ D.bags n
        rwa [← h₁'.1]
      · change v j.succ ∈ D.bags n
        rwa [← h₁'.2]
    · refine ⟨n,⟨v' j,⟨j,rfl⟩,?_⟩,?_⟩
      · change v j.castSucc ∈ D.bags n
        rwa [← h₂'.2]
      · change v j.succ ∈ D.bags n
        rwa [← h₂'.1]

theorem trace_path (D : AnnularSectionBags G k N) (P : GraphPath G) :
    RootedBagSubtree (D.trace P.vertexSet) :=
  D.trace_of_incident_seq P.length P.vertex P.edge P.incidence

theorem trace_cycle (D : AnnularSectionBags G k N) (S : GraphCycle G) :
    RootedBagSubtree (D.trace S.vertexSet) := by
  let m := S.length-1
  have hm : m+1 = S.length := by have := S.length_ge_two; dsimp [m]; omega
  let v : Fin (m+1) → G.Vertex := fun j => S.vertex ⟨j.val,by rw [← hm]; exact j.isLt⟩
  let e : Fin m → G.Edge := fun j => S.edge ⟨j.val,by have := j.isLt; omega⟩
  have hv : range v = S.vertexSet := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨⟨j.val,hm.symm ▸ j.isLt⟩,rfl⟩
  rw [← hv]
  apply D.trace_of_incident_seq m v e
  intro j
  have hj : j.val+1 < S.length := by rw [← hm]; have := j.isLt; omega
  have hEq : cycleNext S.length (by have := S.length_ge_two; omega) ⟨j.val,by omega⟩ =
      ⟨j.val+1,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
  simpa only [v,e,Fin.val_castSucc,Fin.val_succ,hEq] using S.incidence ⟨j.val,by omega⟩

end AnnularSectionBags

/-- If every pair intersects and no vertex hits three different family
members, a capacity-k tree decomposition allows at most 2k members. -/
theorem annular_bramble_member_count_le_double_bag
    {G : FiniteMultigraph} {N : Type*} [PartialOrder N] {k m : ℕ}
    (D : AnnularSectionBags G k N) (B : Fin m → Set G.Vertex)
    (htrace : ∀ i, RootedBagSubtree (D.trace (B i)))
    (hpair : ∀ i j, (B i ∩ B j).Nonempty)
    (hinc : ∀ v : G.Vertex, ∀ i j q : Fin m, v ∈ B i → v ∈ B j → v ∈ B q →
      i = j ∨ i = q ∨ j = q) :
    m ≤ 2*k := by
  classical
  by_cases hm : m = 0
  · simp [hm]
  letI : Nonempty (Fin m) := ⟨⟨0,Nat.pos_of_ne_zero hm⟩⟩
  obtain ⟨n,hn⟩ := rootedSubtree_pairwise_helly D.depth D.depth_strict D.ancestors
    (fun i => D.trace (B i)) htrace (fun i j => D.trace_nonempty_inter (hpair i j))
  choose f hf hbag using hn
  have hmult (v : G.Vertex) (hv : v ∈ D.bags n) :
      ((Finset.univ : Finset (Fin m)).filter (fun i => f i = v)).card ≤ 2 := by
    let F := (Finset.univ : Finset (Fin m)).filter (fun i => f i = v)
    have hmem (i : Fin m) : i ∈ F ↔ f i = v := by simp [F]
    by_cases hne : ∃ i ∈ F, ∃ j ∈ F, i ≠ j
    · obtain ⟨i,hi,j,hj,hij⟩ := hne
      have hsub : F ⊆ {i,j} := by
        intro q hq
        have H := hinc v i j q ((hmem i).1 hi ▸ hf i)
          ((hmem j).1 hj ▸ hf j) ((hmem q).1 hq ▸ hf q)
        rcases H with hEq | hEq | hEq
        · exact (hij hEq).elim
        · exact Finset.mem_insert.mpr (Or.inl hEq.symm)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hEq.symm)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · by_cases hempty : F.Nonempty
      · obtain ⟨i,hi⟩ := hempty
        have hsub : F ⊆ {i} := by
          intro q hq
          exact Finset.mem_singleton.mpr (by by_contra h; exact hne ⟨q,hq,i,hi,h⟩)
        exact (Finset.card_le_card hsub).trans (by simp)
      · change F.card ≤ 2
        simp [Finset.not_nonempty_iff_eq_empty.mp hempty]
  have hcount := Finset.card_le_mul_card_image_of_maps_to
    (f := f) (s := Finset.univ) (t := D.bags n)
    (fun i _ => hbag i) 2 hmult
  rw [Finset.card_univ,Fintype.card_fin] at hcount
  exact hcount.trans (Nat.mul_le_mul_left _ (D.capacity n))

/-- The paired row/river connected supports give the claimed local lower
bound, once supplied with their actual physical contacts and multiplicity
at most two. No external paths participate in the tree-decomposition bags. -/
theorem annular_row_river_count_le_double_bag
    {G : FiniteMultigraph} {N : Type*} [PartialOrder N] {k m : ℕ}
    (D : AnnularSectionBags G k N) (R : Fin m → GraphPath G) (C : Fin m → GraphCycle G)
    (hmeet : ∀ i j, ((R i).vertexSet ∩ (C j).vertexSet).Nonempty)
    (hinc : ∀ v : G.Vertex, ∀ i j q : Fin m,
      v ∈ (R i).vertexSet ∪ (C i).vertexSet →
      v ∈ (R j).vertexSet ∪ (C j).vertexSet →
      v ∈ (R q).vertexSet ∪ (C q).vertexSet → i = j ∨ i = q ∨ j = q) :
    m ≤ 2*k := by
  let B := fun i => (R i).vertexSet ∪ (C i).vertexSet
  apply annular_bramble_member_count_le_double_bag D B _ _ hinc
  · intro i
    rw [show B i = _ from rfl,D.trace_union]
    exact (D.trace_path (R i)).union_of_inter D.ancestors (D.trace_cycle (C i))
      (D.trace_nonempty_inter (hmeet i i))
  · intro i j
    obtain ⟨v,hv,hw⟩ := hmeet i j
    exact ⟨v,Or.inl hv,Or.inr hw⟩

#print axioms rootedSubtree_pairwise_helly
#print axioms AnnularSectionBags.trace_path
#print axioms AnnularSectionBags.trace_cycle
#print axioms annular_bramble_member_count_le_double_bag
#print axioms annular_row_river_count_le_double_bag
end Q23.Repair
