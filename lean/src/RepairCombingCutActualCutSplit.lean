import RepairCombingCutCutGate
import Mathlib.Data.Set.Card

open Set SimpleGraph
namespace Q23.Repair
variable {V : Type*} {H : SimpleGraph V}

/-- A binary split of the actual induced graph at an articulation.
No edge is lost; both strict sides contain a vertex. -/
structure ActualCutSplit (H : SimpleGraph V) (c : V) where
  left : GateSide H
  right : GateSide H
  left_gate : left.gate = c
  right_gate : right.gate = c
  covers : left.side ∪ right.side = univ
  meets : left.side ∩ right.side = {c}
  left_strict : left.side ≠ univ
  right_strict : right.side ≠ univ

namespace ActualCutSplit
variable {c : V} (S : ActualCutSplit H c)

theorem cover_vertex (x : V) : x ∈ S.left.side ∨ x ∈ S.right.side := by
  have h : x ∈ S.left.side ∪ S.right.side := S.covers.symm ▸ mem_univ x
  exact h

theorem shared_vertex {x : V} (hl : x ∈ S.left.side) (hr : x ∈ S.right.side) :
    x = c := by
  have h : x ∈ S.left.side ∩ S.right.side := ⟨hl,hr⟩
  rwa [S.meets,mem_singleton_iff] at h

theorem cover_edge {x y : V} (h : H.Adj x y) :
    (x ∈ S.left.side ∧ y ∈ S.left.side) ∨
    (x ∈ S.right.side ∧ y ∈ S.right.side) := by
  rcases S.cover_vertex x with hx|hx <;> rcases S.cover_vertex y with hy|hy
  · exact Or.inl ⟨hx,hy⟩
  · by_cases hyl : y ∈ S.left.side
    · exact Or.inl ⟨hx,hyl⟩
    · have eq := (S.left.edge_exit h hx hyl).trans S.left_gate
      exact Or.inr ⟨(eq.trans S.right_gate.symm).symm ▸ S.right.has_gate,hy⟩
  · by_cases hxl : x ∈ S.left.side
    · exact Or.inl ⟨hxl,hy⟩
    · have eq := (S.left.edge_exit h.symm hy hxl).trans S.left_gate
      exact Or.inr ⟨hx,(eq.trans S.right_gate.symm).symm ▸ S.right.has_gate⟩
  · exact Or.inr ⟨hx,hy⟩

theorem smaller [Finite V] :
    Nat.card S.left.side < Nat.card V ∧ Nat.card S.right.side < Nat.card V := by
  classical
  have one (U : Set V) (h : U ≠ univ) : Nat.card U < Nat.card V := by
    rw [Nat.card_coe_set_eq,← Set.ncard_univ]
    apply Set.ncard_lt_ncard (ht := Set.toFinite _)
    exact ssubset_of_subset_of_ne (subset_univ _) h
  exact ⟨one _ S.left_strict,one _ S.right_strict⟩

/-- Connected projected branches cannot create a new adhesion across
a split: any owner appearing on both sides must own the articulation. -/
theorem owner_of_shared {O : Type*} (owner : V → Option O) (r : O → V)
    (rootOwn : ∀ o, owner (r o) = some o)
    (star : ∀ ⦃v o⦄, owner v = some o → v = r o ∨ H.Adj (r o) v)
    {o : O} (l : ∃ v ∈ S.left.side, owner v = some o)
    (t : ∃ v ∈ S.right.side, owner v = some o) : owner c = some o := by
  obtain ⟨l,hl,hol⟩ := l
  obtain ⟨t,ht,hot⟩ := t
  rcases S.cover_vertex (r o) with hRL|hRR
  · by_cases htl : t ∈ S.left.side
    · exact S.shared_vertex htl ht ▸ hot
    · have hneq : t ≠ r o := fun e => htl (e.symm ▸ hRL)
      have e := (S.left.edge_exit ((star hot).resolve_left hneq) hRL htl).trans S.left_gate
      exact e ▸ rootOwn o
  · by_cases hlr : l ∈ S.right.side
    · exact S.shared_vertex hl hlr ▸ hol
    · have hneq : l ≠ r o := fun e => hlr (e.symm ▸ hRR)
      have e := (S.right.edge_exit ((star hol).resolve_left hneq) hRR hlr).trans S.right_gate
      exact e ▸ rootOwn o

end ActualCutSplit

/-- Build the two strict induced scopes directly from the disconnected
deleted-vertex graph, without a block decomposition oracle. -/
theorem actual_cut_split_of_deleted_not_preconnected (c : V)
    (h : ¬ (H.induce ({c}ᶜ : Set V)).Preconnected) :
    Nonempty (ActualCutSplit H c) := by
  classical
  let U : Set V := {c}ᶜ
  let D := H.induce U
  have hf : ∃ a b : U, ¬ D.Reachable a b := by
    by_contra! hc
    exact h hc
  obtain ⟨a,b,ab⟩ := hf
  let L : Set V := {x | x = c ∨ ∃ hx : x ∈ U, D.Reachable a ⟨x,hx⟩}
  let R : Set V := insert c Lᶜ
  have cg : c ∈ L := Or.inl rfl
  have cg' : c ∈ R := mem_insert _ _
  have leftExit : ∀ ⦃x y⦄, H.Adj x y → x ∈ L → y ∉ L → x = c := by
    intro x y ee hx hy
    rcases hx with rfl|⟨xx,rr⟩
    · rfl
    · have yy : y ∈ U := by
        intro el
        exact hy (Or.inl el)
      have eD : D.Adj ⟨x,xx⟩ ⟨y,yy⟩ := ee
      exact (hy (Or.inr ⟨yy,rr.trans eD.reachable⟩)).elim
  have rightExit : ∀ ⦃x y⦄, H.Adj x y → x ∈ R → y ∉ R → x = c := by
    intro x y ee hx hy
    by_contra hn
    have nx : x ∉ L := (mem_insert_iff.mp hx).resolve_left hn
    have yl : y ∈ L := by
      by_contra hyL
      exact hy (mem_insert_of_mem _ hyL)
    exact hy (leftExit ee.symm yl nx ▸ cg')
  refine ⟨⟨⟨L,c,cg,leftExit⟩,⟨R,c,cg',rightExit⟩,rfl,rfl,?_,?_,?_,?_⟩⟩
  · ext x
    change (x ∈ L ∨ x ∈ R) ↔ x ∈ univ
    by_cases hx : x ∈ L
    · simp [hx]
    · exact iff_of_true (Or.inr (mem_insert_of_mem c (show x ∈ Lᶜ from hx))) (mem_univ _)
  · ext x
    change (x ∈ L ∧ x ∈ R) ↔ x ∈ ({c} : Set V)
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨hl,hr⟩
      exact (mem_insert_iff.mp hr).resolve_right (fun hn => hn hl)
    · rintro rfl
      exact ⟨cg,cg'⟩
  · intro e
    have eqL : L = univ := e
    have bL : b.val ∈ L := eqL.symm ▸ mem_univ b.val
    rcases bL with eq|⟨hh,reach⟩
    · exact b.property eq
    · exact ab reach
  · intro e
    have aL : a.val ∈ L := Or.inr ⟨a.property,SimpleGraph.Reachable.rfl⟩
    have eqR : R = univ := e
    have aR : a.val ∈ R := eqR.symm ▸ mem_univ a.val
    rcases mem_insert_iff.mp aR with eq|hn
    · exact a.property eq
    · exact hn aL

end Q23.Repair
#print axioms Q23.Repair.ActualCutSplit.cover_edge
#print axioms Q23.Repair.ActualCutSplit.smaller
#print axioms Q23.Repair.ActualCutSplit.owner_of_shared
#print axioms Q23.Repair.actual_cut_split_of_deleted_not_preconnected
