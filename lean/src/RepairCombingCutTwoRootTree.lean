import RepairCombingCutTwoRootJoin
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Function SimpleGraph
namespace Q23.Repair

variable {V : Type*} {H : SimpleGraph V} (hc : H.Connected) (a b : V)

noncomputable def twoRootForest : SimpleGraph V where
  Adj u v := u ≠ v ∧ (twoRootParent hc a b u = v ∨ twoRootParent hc a b v = u)
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

theorem twoRootForest_adj_left {u v : V}
    (e : (twoRootForest hc a b).Adj u v)
    (hd : twoRootDistance H a b v ≤ twoRootDistance H a b u) :
    twoRootParent hc a b u = v := by
  rcases e.2 with h | h
  · exact h
  · rcases twoRootParent_spec hc a b v with ⟨_,h'⟩ | ⟨_,h'⟩
    · exact (e.1 (h.symm.trans h')).elim
    · rw [h] at h'
      omega

theorem twoRootForest_le : twoRootForest hc a b ≤ H := by
  intro u v e
  rcases e.2 with h | h
  · rcases twoRootParent_spec hc a b u with ⟨_,h'⟩ | ⟨h',_⟩
    · exact (e.1 (h'.symm.trans h)).elim
    · exact h ▸ h'
  · rcases twoRootParent_spec hc a b v with ⟨_,h'⟩ | ⟨h',_⟩
    · exact (e.1 (h.symm.trans h')).elim
    · exact (h ▸ h').symm

theorem twoRootForest_isAcyclic : (twoRootForest hc a b).IsAcyclic := by
  classical
  intro x C hC
  let δ := twoRootDistance H a b
  have hne : C.support.toFinset.Nonempty :=
    ⟨x,List.mem_toFinset.mpr C.start_mem_support⟩
  obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image C.support.toFinset δ hne
  let P := C.rotate y (List.mem_toFinset.mp hy)
  have hcy : P.IsCycle := (Walk.isCycle_rotate _).mpr hC
  have hs := P.adj_snd hcy.not_nil
  have hp := (P.adj_penultimate hcy.not_nil).symm
  have hs' : P.snd ∈ P.support := Walk.getVert_mem_support P 1
  have hp' : P.penultimate ∈ P.support := Walk.getVert_mem_support P _
  have es := twoRootForest_adj_left hc a b hs (hmax _
    (List.mem_toFinset.mpr ((C.mem_support_rotate_iff y _).mp hs')))
  have ep := twoRootForest_adj_left hc a b hp (hmax _
    (List.mem_toFinset.mpr ((C.mem_support_rotate_iff y _).mp hp')))
  exact hcy.snd_ne_penultimate (es.symm.trans ep)

theorem twoRootForest_reachable_cap (v : V) :
    (twoRootForest hc a b).Reachable v (twoRootCap hc a b v) := by
  suffices h : ∀ (n : ℕ) (v : V), twoRootDistance H a b v = n →
      (twoRootForest hc a b).Reachable v (twoRootCap hc a b v) by
    exact h _ _ rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [twoRootCap,hv]
    exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro v hv
    rcases twoRootParent_spec hc a b v with ⟨h0,_⟩|⟨ha,hd⟩
    · omega
    · have hE : (twoRootForest hc a b).Adj v (twoRootParent hc a b v) :=
        ⟨ha.ne,Or.inl rfl⟩
      rw [← twoRootCap_parent hc a b v]
      exact hE.reachable.trans (ih _ (by omega))

theorem twoRootForest_reachable_only_same_cap {u v : V}
    (hn : (twoRootForest hc a b).Reachable u v) :
    twoRootCap hc a b u = twoRootCap hc a b v := by
  obtain ⟨w⟩ := hn
  induction w with
  | nil => rfl
  | @cons x y z e p ih =>
    rcases e.2 with h | h
    · exact ((twoRootCap_parent hc a b x).symm.trans (congrArg (twoRootCap hc a b) h)).trans ih
    · exact ((congrArg (twoRootCap hc a b) h).symm.trans (twoRootCap_parent hc a b y)).trans ih

/-- The actual two shortest-parent forests plus one joining edge form a
spanning tree in the unchanged graph. The short forest chains remain
unchanged; the added edge is a single explicit seam. -/
theorem twoRootForest_join_isTree {u v : V} (e : H.Adj u v) (hab : a ≠ b)
    (hu : twoRootCap hc a b u = a) (hv : twoRootCap hc a b v = b) :
    (twoRootForest hc a b ⊔ SimpleGraph.edge u v).IsTree := by
  let T := twoRootForest hc a b ⊔ SimpleGraph.edge u v
  have hn : ¬ (twoRootForest hc a b).Reachable u v := by
    intro h
    exact hab (hu.symm.trans ((twoRootForest_reachable_only_same_cap hc a b h).trans hv))
  refine ⟨?_,(twoRootForest_isAcyclic hc a b).sup_edge_of_not_reachable hn⟩
  have reach (x : V) : T.Reachable x (twoRootCap hc a b x) :=
    (twoRootForest_reachable_cap hc a b x).mono le_sup_left
  have hab' : T.Reachable a b := by
    have hu' := reach u
    have hv' := reach v
    rw [hu] at hu'
    rw [hv] at hv'
    have huv : T.Adj u v := Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl,rfl⟩,e.ne⟩)
    exact hu'.symm.trans (huv.reachable.trans hv')
  have toA (x : V) : T.Reachable x a := by
    rcases twoRootCap_eq hc a b x with h | h
    · exact h ▸ reach x
    · have hx := reach x
      rw [h] at hx
      exact hx.trans hab'.symm
  exact (SimpleGraph.connected_iff _).2
    ⟨fun x y => (toA x).trans (toA y).symm,⟨a⟩⟩

end Q23.Repair
#print axioms Q23.Repair.twoRootForest_join_isTree
