import RepairHarrisMarkedTreePrune
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Set SimpleGraph
namespace Q23.RepairPercolation.Harris

private theorem reach_via_neighbor {V : Type} {G : SimpleGraph V} {v a : V}
    (h : Relation.ReflTransGen G.Adj v a) (hn : a ≠ v) :
    ∃ u, G.Adj v u ∧ Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v) u a := by
  induction h with
  | refl => exact (hn rfl).elim
  | @tail y z hpre hz ih =>
    by_cases hy : y = v
    · subst y
      exact ⟨z,hz,Relation.ReflTransGen.refl⟩
    · obtain ⟨u,hu,hpath⟩ := ih hy
      exact ⟨u,hu,hpath.tail ⟨hz,hy,hn⟩⟩

private theorem separator_three_neighbors {V : Type} {G : SimpleGraph V}
    {B : Finset V} {v : V} (h : MarkedThreeSeparator G B v) :
    ∃ a : Fin 3 → V, Function.Injective a ∧ ∀ i, G.Adj v (a i) := by
  let R : V → V → Prop := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v
  letI : Std.Symm R := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  obtain ⟨hv,a,ha,hs⟩ := h
  have ne (i : Fin 3) : a i ≠ v := fun h => hv (h ▸ (ha i).1)
  choose u hu hp using (fun i => reach_via_neighbor (ha i).2 (ne i))
  refine ⟨u,?_,hu⟩
  intro i j he
  by_contra hij
  have p : Relation.ReflTransGen R (a i) (u i) := symm (hp i)
  have q : Relation.ReflTransGen R (u i) (a j) := he.symm ▸ hp j
  exact hs i j hij (p.trans q)

theorem marker_prune_preserves_separator {V : Type} {G : SimpleGraph V}
    {B : Finset V} (P : MarkedTreePruning G B) [Fintype P.carrier]
    [DecidablePred (fun x : P.carrier => x.val ∈ B)] {v : V}
    (h : MarkedThreeSeparator G B v) :
    ∃ hv : v ∈ P.carrier, MarkedThreeSeparator P.T
      ((Finset.univ : Finset P.carrier).filter (fun x => x.val ∈ B)) ⟨v,hv⟩ := by
  classical
  obtain ⟨hv,a,ha,hdis⟩ := h
  let a' (i : Fin 3) : P.carrier := ⟨a i,P.marks _ (ha i).1⟩
  have on : v ∈ P.carrier := by
    by_contra off
    have walk := (P.T.reachable_iff_reflTransGen (a' 0) (a' 1)).mp (P.tree.connected _ _)
    apply hdis 0 1 (by decide)
    exact Relation.ReflTransGen.lift Subtype.val (fun x y step =>
      ⟨P.edge step,fun eq => off (eq ▸ x.property),fun eq => off (eq ▸ y.property)⟩) _ _ walk
  refine ⟨on,?_,a',?_,?_⟩
  · intro h
    exact hv (Finset.mem_filter.mp h).2
  · intro i
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ha i).1⟩,
      (P.T.reachable_iff_reflTransGen _ _).mp (P.tree.connected _ _)⟩
  · intro i j hij h
    exact hdis i j hij (Relation.ReflTransGen.lift Subtype.val (fun _ _ step =>
      ⟨P.edge step.1,fun eq => step.2.1 (Subtype.ext eq),
       fun eq => step.2.2 (Subtype.ext eq)⟩) _ _ h)

theorem actual_marked_connected_separator_bound : MarkedConnectedSeparatorBound := by
  classical
  intro V _ G hG B
  let S := markedThreeSeparators G B
  by_cases hS : S.Nonempty
  · obtain ⟨s,hs⟩ := hS
    obtain ⟨_,a,ha,_⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨P⟩ := actual_marked_tree_pruning G hG B ⟨a 0,(ha 0).1⟩
    letI : Fintype P.carrier := Fintype.ofFinite _
    letI : DecidableRel P.T.Adj := Classical.decRel _
    let S' : Finset P.carrier := Finset.univ.filter (fun x => MarkedThreeSeparator G B x.val)
    let B' : Finset P.carrier := Finset.univ.filter (fun x => x.val ∈ B)
    have vP {v : V} (h : v ∈ S) : v ∈ P.carrier :=
      (marker_prune_preserves_separator P (Finset.mem_filter.mp h).2).choose
    let f (x : S) : S' := ⟨⟨x.val,vP x.property⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.property).2⟩⟩
    have cf : S.card ≤ S'.card := Finset.card_le_card_of_injective
      (f := f) (fun _ _ hh => Subtype.ext (congrArg (fun z : S' => z.val.val) hh))
    let g (x : B') : B := ⟨x.val.val,(Finset.mem_filter.mp x.property).2⟩
    have cg : B'.card ≤ B.card := Finset.card_le_card_of_injective
      (f := g) (fun _ _ hh => Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) hh)))
    have three (x : P.carrier) (hx : x ∈ S') : 3 ≤ P.T.degree x := by
      have h := (Finset.mem_filter.mp hx).2
      obtain ⟨m,hm⟩ := marker_prune_preserves_separator P h
      obtain ⟨a,inj,ha⟩ := separator_three_neighbors hm
      let v' : P.carrier := ⟨x.val,m⟩
      have hv : v' = x := Subtype.ext rfl
      let incl (i : Fin 3) : P.T.neighborFinset x :=
        ⟨a i, P.T.mem_neighborFinset x (a i) |>.mpr (hv ▸ ha i)⟩
      have ii : Function.Injective incl := fun _ _ he =>
        inj (congrArg (fun z : P.T.neighborFinset x => z.val) he)
      have ch := Fintype.card_le_of_injective incl ii
      rw [Fintype.card_fin, Fintype.card_coe, P.T.card_neighborFinset_eq_degree] at ch
      exact ch
    have two (x : P.carrier) (hx : x.val ∉ B) : 2 ≤ P.T.degree x := by
      obtain ⟨l,r,ne,hl,hr⟩ := P.degreeTwo x hx
      have hsub : ({l,r} : Finset P.carrier) ⊆ P.T.neighborFinset x := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hh
        · exact (P.T.mem_neighborFinset x _).mpr hl
        · obtain rfl := Finset.mem_singleton.mp hh
          exact (P.T.mem_neighborFinset x _).mpr hr
      simpa [ne] using Finset.card_le_card hsub
    let s' : P.carrier := ⟨s,vP hs⟩
    have sS' : s' ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2⟩
    have spos := three s' sS'
    haveI : Nontrivial P.carrier := by
      obtain ⟨a,_,ha⟩ := separator_three_neighbors (marker_prune_preserves_separator P (Finset.mem_filter.mp hs).2).2
      exact ⟨⟨s,vP hs⟩,a 0,fun he => (P.T.loopless.irrefl _) (he.symm ▸ ha 0)⟩
    have pos (x : P.carrier) := P.tree.connected.preconnected.degree_pos_of_nontrivial x
    have per (x : P.carrier) :
        2 + (if x ∈ S' then 1 else 0) ≤ P.T.degree x + (if x ∈ B' then 1 else 0) := by
      by_cases hb : x ∈ B'
      · have hnot : x ∉ S' := fun hx =>
          (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hb).2
        simp only [if_pos hb,if_neg hnot]
        have := pos x
        omega
      · have nx : x.val ∉ B := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        by_cases hs' : x ∈ S'
        · simp only [if_pos hs',if_neg hb]
          exact three x hs'
        · simp only [if_neg hs',if_neg hb]
          exact two x nx
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset P.carrier)) (fun x _ => per x)
    have indicator (D : Finset P.carrier) :
        (∑ x : P.carrier, if x ∈ D then (1 : ℕ) else 0) = D.card := by
      rw [← Finset.sum_filter]
      simp
    simp only [Finset.sum_add_distrib, indicator, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    rw [P.T.sum_degrees_eq_twice_card_edges] at hsum
    have treecard := P.tree.card_edgeFinset
    change Fintype.card P.carrier * 2 + S'.card ≤ 2 * P.T.edgeFinset.card + B'.card at hsum
    have hcount : S'.card ≤ B'.card := by omega
    exact cf.trans (hcount.trans cg)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [show (markedThreeSeparators G B) = S by rfl,he,Finset.card_empty]
    exact Nat.zero_le _

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_marked_connected_separator_bound
