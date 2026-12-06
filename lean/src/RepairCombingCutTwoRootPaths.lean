import RepairCombingCutTwoRootTree

open Set Function SimpleGraph
namespace Q23.Repair

variable {V : Type*} {H : SimpleGraph V} (hc : H.Connected) (a b : V)

/-- The actual selected path to a cap is supported by its one coherent
parent chain, not merely by an ambient ball of the same radius. -/
theorem twoRootForest_walk_in_chain (v : V) :
    ∃ W : (twoRootForest hc a b).Walk v (twoRootCap hc a b v),
      ∀ x ∈ W.support, x ∈ twoRootChain hc a b v := by
  have aux : ∀ n v, twoRootDistance H a b v = n →
      ∃ W : (twoRootForest hc a b).Walk v (twoRootCap hc a b v),
        ∀ x ∈ W.support, x ∈ twoRootChain hc a b v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have hcap : twoRootCap hc a b v = v := by rw [twoRootCap,hv]; rfl
      rw [hcap]
      refine ⟨.nil,?_⟩
      intro x hx
      obtain rfl : x = v := by simpa using hx
      exact twoRootChain_self _ _ _ _
    | succ n ih =>
      intro v hv
      let p := twoRootParent hc a b v
      rcases twoRootParent_spec hc a b v with ⟨h0,_⟩|⟨ha,hd⟩
      · omega
      · have hp : twoRootDistance H a b p = n := by dsimp [p]; omega
        have hE : (twoRootForest hc a b).Adj v p := ⟨ha.ne,Or.inl rfl⟩
        obtain ⟨W,hW⟩ := ih p hp
        have hcap : twoRootCap hc a b p = twoRootCap hc a b v := twoRootCap_parent hc a b v
        let W' := W.copy rfl hcap
        refine ⟨.cons hE W',?_⟩
        intro x hx
        rw [Walk.support_cons,Walk.support_copy,List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact twoRootChain_self _ _ _ _
        · have hp' : p ∈ twoRootChain hc a b v :=
            (twoRootChain_mem_iff hc a b).2 ⟨1,by omega,rfl⟩
          exact twoRootChain_trans hc a b (hW _ hx) hp'
  exact aux _ v rfl

/-- In the true joined tree, the exact simple primal path of any
extra edge is supported on its two short chains plus the two fixed
chains of the join. This bound is on the original primal vertices,
not on a separately chosen path of the same length. -/
theorem twoRootForest_tree_path_support
    {u v : V} (edge : H.Adj u v) (hab : a ≠ b)
    (hu : twoRootCap hc a b u = a) (hv : twoRootCap hc a b v = b)
    {x y : V} (P : (twoRootForest hc a b ⊔ SimpleGraph.edge u v).Path x y) :
    ∀ z ∈ P.val.support, z ∈ twoRootChain hc a b x ∨ z ∈ twoRootChain hc a b y ∨
      z ∈ twoRootChain hc a b u ∨ z ∈ twoRootChain hc a b v := by
  classical
  let F := twoRootForest hc a b
  let T := F ⊔ SimpleGraph.edge u v
  have hT : T.IsTree := twoRootForest_join_isTree hc a b edge hab hu hv
  let m : F →g T := SimpleGraph.Hom.ofLE le_sup_left
  have along (z : V) :
      ∃ W : T.Walk z (twoRootCap hc a b z), ∀ w ∈ W.support, w ∈ twoRootChain hc a b z := by
    obtain ⟨W,hW⟩ := twoRootForest_walk_in_chain hc a b z
    refine ⟨W.map m,?_⟩
    intro w hw
    apply hW w
    have hwMap : w ∈ (W.map m).support := hw
    rw [Walk.support_map] at hwMap
    obtain ⟨w',hw',hw⟩ := List.mem_map.mp hwMap
    have eq : w' = w := hw
    exact eq ▸ hw'
  obtain ⟨X,hX⟩ := along x
  obtain ⟨Y,hY⟩ := along y
  obtain ⟨U,hU⟩ := along u
  obtain ⟨V',hV⟩ := along v
  let U' := U.copy rfl hu
  let V'' := V'.copy rfl hv
  have he : T.Adj u v := Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl,rfl⟩,edge.ne⟩)
  let seam := U'.reverse.append (he.toWalk.append V'')
  have hSeam (z : V) (hz : z ∈ seam.support) :
      z ∈ twoRootChain hc a b u ∨ z ∈ twoRootChain hc a b v := by
    simp only [seam,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse,Walk.support_copy] at hz
    rcases hz with hu' | hE | hv'
    · exact Or.inl (hU _ (by simpa only [U',Walk.support_copy] using hu'))
    · have hE' : z = u ∨ z = v := by simpa [Adj.toWalk,Walk.support] using hE
      rcases hE' with rfl|rfl
      · exact Or.inl (twoRootChain_self _ _ _ _)
      · exact Or.inr (twoRootChain_self _ _ _ _)
    · exact Or.inr (hV _ (by simpa only [V'',Walk.support_copy] using hv'))
  have middle : ∃ W : T.Walk (twoRootCap hc a b x) (twoRootCap hc a b y),
      ∀ w ∈ W.support,
        w ∈ twoRootChain hc a b x ∨ w ∈ twoRootChain hc a b y ∨
        w ∈ twoRootChain hc a b u ∨ w ∈ twoRootChain hc a b v := by
    rcases twoRootCap_eq hc a b x with hx|hx <;> rcases twoRootCap_eq hc a b y with hy|hy
    · exact ⟨Walk.nil.copy hx.symm hy.symm,fun w hw => Or.inl (hX _
        (by
          have eq : w = a := by simpa only [Walk.support_copy,Walk.support_nil,List.mem_singleton] using hw
          exact (eq.trans hx.symm).symm ▸ X.end_mem_support))⟩
    · exact ⟨seam.copy hx.symm hy.symm,fun w hw => Or.inr (Or.inr (hSeam _ (by simpa using hw)))⟩
    · exact ⟨seam.reverse.copy hx.symm hy.symm,fun w hw => Or.inr (Or.inr (hSeam _ (by simpa using hw)))⟩
    · exact ⟨Walk.nil.copy hx.symm hy.symm,fun w hw => Or.inl (hX _
        (by
          have eq : w = b := by simpa only [Walk.support_copy,Walk.support_nil,List.mem_singleton] using hw
          exact (eq.trans hx.symm).symm ▸ X.end_mem_support))⟩
  obtain ⟨M,hM⟩ := middle
  let walk := X.append (M.append Y.reverse)
  have eq : P = walk.toPath := hT.isAcyclic.path_unique _ _
  intro z hz
  have h := walk.support_toPath_subset_support (eq ▸ hz)
  simp only [walk,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at h
  rcases h with h|h|h
  · exact Or.inl (hX _ h)
  · exact hM _ h
  · exact Or.inr (Or.inl (hY _ h))

end Q23.Repair
#print axioms Q23.Repair.twoRootForest_tree_path_support
