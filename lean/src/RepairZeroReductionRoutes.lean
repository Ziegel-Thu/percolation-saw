import RepairZeroReductionBranches

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable (C : NestedJordanCycles D r) (S : GraphCycle G)

/-- Routes selected in the original graph, covering exactly the retained
edges not already assigned to zero-cost contact branches. -/
structure PhysicalRoutePartition where
  count : ℕ
  route : Fin count → GraphPath G
  positive : ∀ f, 0 < (route f).length
  allowed : ∀ f, (route f).edgeSet ⊆ retainedEdges C S
  start_on_S : ∀ f, (route f).start ∈ S.vertexSet
  finish_on_S : ∀ f, (route f).finish ∈ S.vertexSet
  interior_off_S : ∀ f j, pathInside (route f) j → (route f).vertex j ∉ S.vertexSet
  interior_disjoint : ∀ f g, f ≠ g → ∀ j, pathInside (route f) j →
    (route f).vertex j ∉ (route g).vertexSet
  no_contact_edge : ∀ f e, e ∈ (route f).edgeSet → e ∉ S.edgeSet ∩ circleEdges C
  exact_cover : ∀ e ∈ retainedEdges C S \ (S.edgeSet ∩ circleEdges C),
    ∃! f, e ∈ (route f).edgeSet

variable {C S}

/-- Lean checks exact composition with the already constructed branch
partition; the geometric quotient and cyclic orders remain separate. -/
noncomputable def PhysicalRoutePartition.withBranches (R : PhysicalRoutePartition C S)
    (B : ContactBranchPartition C S) : PhysicalPiecePartition C S :=
  B.withRoutes R.count R.route R.positive R.allowed R.start_on_S R.finish_on_S
    R.interior_off_S R.interior_disjoint R.no_contact_edge R.exact_cover

#print axioms PhysicalRoutePartition.withBranches

end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph}

private def rotateIndex (n : ℕ) (a : Fin n) (k : ℕ) : Fin n :=
  ⟨(a.val+k)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

private theorem rotateIndex_zero (n : ℕ) (a : Fin n) : rotateIndex n a 0 = a :=
  Fin.ext (by change (a.val+0)%n = a.val; rw [Nat.add_zero,Nat.mod_eq_of_lt a.isLt])

private theorem rotateIndex_close (n : ℕ) (a : Fin n) : rotateIndex n a n = a :=
  Fin.ext (by change (a.val+n)%n = a.val; rw [Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt])

private theorem rotateIndex_next (n : ℕ) (a : Fin n) (k : ℕ) :
    rotateIndex n a (k+1) = cycleNext n (Nat.zero_lt_of_lt a.isLt) (rotateIndex n a k) := by
  apply Fin.ext
  change (a.val+(k+1))%n = ((a.val+k)%n+1)%n
  rw [Nat.mod_add_mod,Nat.add_assoc]

private theorem rotateIndex_val (n : ℕ) (a : Fin n) (k : ℕ) (hk : k ≤ n) :
    (rotateIndex n a k).val = if a.val+k<n then a.val+k else a.val+k-n := by
  change (a.val+k)%n = _
  split_ifs with he
  · exact Nat.mod_eq_of_lt he
  · have ht := a.isLt
    have hsum : a.val+k=n+(a.val+k-n) := by omega
    conv_lhs => rw [hsum,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

private theorem rotateIndex_same (n : ℕ) (a : Fin n) (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (he : rotateIndex n a k = rotateIndex n a l) :
    k = l ∨ (k=0 ∧ l=n) ∨ (k=n ∧ l=0) := by
  have hh := congrArg Fin.val he
  rw [rotateIndex_val _ _ k hk,rotateIndex_val _ _ l hl] at hh
  split_ifs at hh <;> omega

private theorem rotateIndex_covers (n : ℕ) (a i : Fin n) :
    ∃ k < n, rotateIndex n a k = i := by
  have ha := a.isLt
  have hi := i.isLt
  by_cases h : a.val ≤ i.val
  · refine ⟨i.val-a.val,by omega,Fin.ext ?_⟩
    rw [rotateIndex_val _ _ _ (by omega),if_pos (by omega)]
    omega
  · refine ⟨i.val+n-a.val,by omega,Fin.ext ?_⟩
    rw [rotateIndex_val _ _ _ (by omega),if_neg (by omega)]
    omega

private def IsConsecutive (mark : ℕ → Prop) (a b : ℕ) : Prop :=
  a < b ∧ mark a ∧ mark b ∧ ∀ j, a < j → j < b → ¬ mark j

private theorem consecutive_covers_edge (mark : ℕ → Prop) (n k : ℕ)
    (h0 : mark 0) (hn : mark n) (hk : k < n) :
    ∃ a b, b ≤ n ∧ IsConsecutive mark a b ∧ a ≤ k ∧ k < b := by
  classical
  let a := Nat.findGreatest mark k
  have hA : a ≤ k := Nat.findGreatest_le _
  have hAm : mark a := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hex : ∃ b, k < b ∧ mark b := ⟨n,hk,hn⟩
  let b := Nat.find hex
  have hB : k < b ∧ mark b := Nat.find_spec hex
  have hBn : b ≤ n := Nat.find_min' hex ⟨hk,hn⟩
  refine ⟨a,b,hBn,⟨by omega,hAm,hB.2,?_⟩,hA,hB.1⟩
  intro j haj hjb hj
  by_cases hjk : j ≤ k
  · have he : j ≤ a := Nat.le_findGreatest hjk hj
    omega
  · have he : b ≤ j := Nat.find_min' hex ⟨by omega,hj⟩
    omega

private theorem consecutive_order_disjoint (mark : ℕ → Prop) {a b c d : ℕ}
    (h₁ : IsConsecutive mark a b) (h₂ : IsConsecutive mark c d) :
    (a = c ∧ b = d) ∨ b ≤ c ∨ d ≤ a := by
  by_cases he : a = c
  · subst c
    by_cases hh : b = d
    · exact Or.inl ⟨rfl,hh⟩
    · rcases lt_or_gt_of_ne hh with h | h
      · exact (h₂.2.2.2 b h₁.1 h h₁.2.2.1).elim
      · exact (h₁.2.2.2 d h₂.1 h h₂.2.2.1).elim
  · rcases lt_or_gt_of_ne he with h | h
    · exact Or.inr (Or.inl (by
        by_contra! hh
        exact h₁.2.2.2 c h hh h₂.2.1))
    · exact Or.inr (Or.inr (by
        by_contra! hh
        exact h₂.2.2.2 a h hh h₁.2.1))

private def circlePosition (J : GraphCycle G) (root : Fin J.length) (k : ℕ) : G.Vertex :=
  J.vertex (rotateIndex J.length root k)

private def circlePhysicalEdge (J : GraphCycle G) (root : Fin J.length) (k : ℕ) : G.Edge :=
  J.edge (rotateIndex J.length root k)

/-- A single oriented physical circle cut into actual intervals between
marked contact vertices. The wrap-around is represented by the final
coordinate n, which repeats coordinate 0 and is never an interior index. -/
structure CircleContactOrder (S J : GraphCycle G) where
  root : Fin J.length
  root_contact : J.vertex root ∈ S.vertexSet
  other_contact : ∃ k, 0 < k ∧ k < J.length ∧ circlePosition J root k ∈ S.vertexSet

namespace CircleContactOrder
variable {S J : GraphCycle G} (O : CircleContactOrder S J)

def mark (k : ℕ) : Prop := circlePosition J O.root k ∈ S.vertexSet

abbrev Arc := {ab : Fin (J.length+1) × Fin (J.length+1) //
  IsConsecutive O.mark ab.1.val ab.2.val}

private theorem mark_zero : O.mark 0 := by
  simpa only [mark,circlePosition,rotateIndex_zero] using O.root_contact

private theorem mark_last : O.mark J.length := by
  simpa only [mark,circlePosition,rotateIndex_close] using O.root_contact

private theorem arc_length_lt (z : O.Arc) : z.val.2.val-z.val.1.val < J.length := by
  have ha := z.val.1.isLt
  have hb := z.val.2.isLt
  have h₁ := z.property.1
  by_contra! h
  obtain ⟨k,hk,hkn,hm⟩ := O.other_contact
  exact z.property.2.2.2 k (by omega) (by omega) hm

/-- The paths carry the original edge IDs, not just mapped endpoint pairs. -/
def arcPath (z : O.Arc) : GraphPath G where
  length := z.val.2.val-z.val.1.val
  vertex i := circlePosition J O.root (z.val.1.val+i.val)
  edge i := circlePhysicalEdge J O.root (z.val.1.val+i.val)
  vertex_injective := by
    intro i j h
    apply Fin.ext
    have he := J.vertex_injective h
    have hh₁ := i.isLt
    have hh₂ := j.isLt
    have h₁ := z.property.1
    have h₂ := z.val.2.isLt
    have h₃ := O.arc_length_lt z
    rcases rotateIndex_same J.length O.root _ _ (by omega) (by omega) he with h | h | h <;> omega
  incidence := by
    intro i
    change G.Incident (J.edge (rotateIndex _ O.root (z.val.1.val+i.val)))
      (J.vertex (rotateIndex _ O.root (z.val.1.val+i.val)))
      (J.vertex (rotateIndex _ O.root (z.val.1.val+(i.val+1))))
    rw [← Nat.add_assoc,rotateIndex_next]
    exact J.incidence _

theorem arcPath_vertices (z : O.Arc) :
    (O.arcPath z).vertexSet =
      {u | ∃ k, z.val.1.val ≤ k ∧ k ≤ z.val.2.val ∧ circlePosition J O.root k = u} := by
  ext u
  have h₁ := z.property.1
  constructor
  · rintro ⟨i,rfl⟩
    have h := i.isLt
    change i.val < z.val.2.val-z.val.1.val+1 at h
    exact ⟨_,by omega,by omega,rfl⟩
  · rintro ⟨k,hk,hk',rfl⟩
    let j : Fin ((O.arcPath z).length+1) := ⟨k-z.val.1.val,by
      change k-z.val.1.val < z.val.2.val-z.val.1.val+1; omega⟩
    refine ⟨j,?_⟩
    change circlePosition J O.root (z.val.1.val+(k-z.val.1.val)) = circlePosition J O.root k
    rw [Nat.add_sub_of_le hk]

theorem arcPath_edges (z : O.Arc) :
    (O.arcPath z).edgeSet =
      {e | ∃ k, z.val.1.val ≤ k ∧ k < z.val.2.val ∧ circlePhysicalEdge J O.root k = e} := by
  ext e
  have h₁ := z.property.1
  constructor
  · rintro ⟨i,rfl⟩
    have h := i.isLt
    change i.val < z.val.2.val-z.val.1.val at h
    exact ⟨_,by omega,by omega,rfl⟩
  · rintro ⟨k,hk,hk',rfl⟩
    let j : Fin (O.arcPath z).length := ⟨k-z.val.1.val,by
      change k-z.val.1.val < z.val.2.val-z.val.1.val; omega⟩
    refine ⟨j,?_⟩
    change circlePhysicalEdge J O.root (z.val.1.val+(k-z.val.1.val)) = circlePhysicalEdge J O.root k
    rw [Nat.add_sub_of_le hk]

theorem arcPath_pos (z : O.Arc) : 0 < (O.arcPath z).length := Nat.sub_pos_of_lt z.property.1

theorem arcPath_start (z : O.Arc) : (O.arcPath z).start = circlePosition J O.root z.val.1.val := by
  change circlePosition J O.root (z.val.1.val + 0) = _
  rw [Nat.add_zero]

theorem arcPath_finish (z : O.Arc) : (O.arcPath z).finish = circlePosition J O.root z.val.2.val := by
  change circlePosition J O.root (z.val.1.val + (z.val.2.val-z.val.1.val)) = _
  rw [Nat.add_sub_of_le z.property.1.le]

theorem arcPath_inner_off_S (z : O.Arc) (j : Fin ((O.arcPath z).length+1))
    (hj : pathInside (O.arcPath z) j) : (O.arcPath z).vertex j ∉ S.vertexSet := by
  have hj₀ := hj.1
  have hj₁ := hj.2
  change j.val < z.val.2.val-z.val.1.val at hj₁
  exact z.property.2.2.2 _ (by omega) (by omega)

theorem arcPath_inner_disjoint (z w : O.Arc) (hne : z ≠ w)
    (j : Fin ((O.arcPath z).length+1)) (hj : pathInside (O.arcPath z) j) :
    (O.arcPath z).vertex j ∉ (O.arcPath w).vertexSet := by
  let k := z.val.1.val+j.val
  have hj₀ := hj.1
  have hj₁ := hj.2
  change j.val < z.val.2.val-z.val.1.val at hj₁
  have hZ₀ : z.val.1.val < k := by dsimp [k]; omega
  have hZ₁ : k < z.val.2.val := by dsimp [k]; omega
  have hzN := z.val.2.isLt
  have hwN := w.val.2.isLt
  rw [O.arcPath_vertices]
  rintro ⟨l,hl₀,hl₁,he⟩
  have hEq := J.vertex_injective he
  have hkl := rotateIndex_same J.length O.root l k (by omega) (by omega) hEq
  have hel : l = k := by omega
  subst l
  rcases consecutive_order_disjoint O.mark z.property w.property with h | h | h
  · exact hne (Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
  · omega
  · omega

theorem arcPath_exact_one (e : G.Edge) (he : e ∈ J.edgeSet) :
    ∃! z : O.Arc, e ∈ (O.arcPath z).edgeSet := by
  obtain ⟨i,rfl⟩ := he
  obtain ⟨k,hk,hki⟩ := rotateIndex_covers J.length O.root i
  obtain ⟨a,b,hbn,hab,hak,hkb⟩ := consecutive_covers_edge O.mark J.length k
    O.mark_zero O.mark_last hk
  let z : O.Arc := ⟨(⟨a,by omega⟩,⟨b,by omega⟩),hab⟩
  refine ⟨z,?_,?_⟩
  · change J.edge i ∈ (O.arcPath z).edgeSet
    rw [O.arcPath_edges]
    exact ⟨k,hak,hkb,congrArg J.edge hki⟩
  · intro w hw
    change J.edge i ∈ (O.arcPath w).edgeSet at hw
    rw [O.arcPath_edges] at hw
    obtain ⟨l,hL₀,hL₁,hli⟩ := hw
    have hwN := w.val.2.isLt
    have hEq := J.edge_injective (hli.trans (congrArg J.edge hki).symm)
    have hkl := rotateIndex_same J.length O.root l k (by omega) (by omega) hEq
    have hel : l = k := by omega
    subst l
    rcases consecutive_order_disjoint O.mark w.property hab with h | h | h
    · exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    · omega
    · omega

theorem arcPath_in_circle (z : O.Arc) :
    (O.arcPath z).vertexSet ⊆ J.vertexSet ∧ (O.arcPath z).edgeSet ⊆ J.edgeSet := by
  constructor
  · rw [O.arcPath_vertices]
    rintro u ⟨k,_,_,rfl⟩
    exact ⟨_,rfl⟩
  · rw [O.arcPath_edges]
    rintro e ⟨k,_,_,rfl⟩
    exact ⟨_,rfl⟩

#print axioms arcPath_pos
#print axioms arcPath_inner_disjoint
#print axioms arcPath_exact_one
end CircleContactOrder
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}

private theorem edge_endpoints (J : GraphCycle G) (e : G.Edge) (he : e ∈ J.edgeSet) :
    G.src e ∈ J.vertexSet ∧ G.dst e ∈ J.vertexSet ∧ G.src e ≠ G.dst e := by
  obtain ⟨i,rfl⟩ := he
  let j := cycleNext J.length (by have := J.length_ge_two; omega) i
  have hneq : i ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = (i.val+1)%J.length at hv
    have hn := J.length_ge_two
    have hi := i.isLt
    by_cases h : i.val+1<J.length
    · rw [Nat.mod_eq_of_lt h] at hv
      omega
    · have hI : i.val+1=J.length := by omega
      rw [hI,Nat.mod_self] at hv
      omega
  rcases J.incidence i with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact ⟨⟨i,h₀.symm⟩,⟨j,h₁.symm⟩,fun h => hneq (J.vertex_injective (h₀.symm.trans (h.trans h₁)))⟩
  · exact ⟨⟨j,h₀.symm⟩,⟨i,h₁.symm⟩,fun h => hneq (J.vertex_injective (h₁.symm.trans (h.symm.trans h₀)))⟩

private def singletonRoute (e : G.Edge) (hn : G.src e ≠ G.dst e) : GraphPath G where
  length := 1
  vertex i := if i.val = 0 then G.src e else G.dst e
  edge _ := e
  vertex_injective := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    by_cases h₀ : i.val = 0 <;> by_cases h₁ : j.val = 0 <;>
      simp only [h₀,h₁,if_true,if_false] at he
    · apply Fin.ext; omega
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · apply Fin.ext; omega
  incidence := by
    intro i
    exact Or.inl ⟨by simp,by simp⟩

private theorem singletonRoute_vertices (e : G.Edge) (hn : G.src e ≠ G.dst e) :
    (singletonRoute e hn).vertexSet ⊆ {u | u = G.src e ∨ u = G.dst e} := by
  rintro u ⟨i,rfl⟩
  change (if i.val = 0 then G.src e else G.dst e) = G.src e ∨
    (if i.val = 0 then G.src e else G.dst e) = G.dst e
  split <;> simp

private theorem singletonRoute_edges (e : G.Edge) (hn : G.src e ≠ G.dst e) :
    (singletonRoute e hn).edgeSet = {e} := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    exact rfl
  · rintro rfl
    exact ⟨⟨0,Nat.zero_lt_one⟩,rfl⟩

private theorem path_singleton_if_contains_S_edge (Q : GraphPath G)
    (hOff : ∀ j, pathInside Q j → Q.vertex j ∉ S.vertexSet)
    (e : G.Edge) (heS : e ∈ S.edgeSet) (heQ : e ∈ Q.edgeSet) : Q.edgeSet = {e} := by
  obtain ⟨i,hi⟩ := heQ
  have hEnds := edge_endpoints S e heS
  have hV : Q.vertex i.castSucc ∈ S.vertexSet ∧ Q.vertex i.succ ∈ S.vertexSet := by
    have hinc := Q.incidence i
    rw [hi] at hinc
    rcases hinc with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact ⟨h₀ ▸ hEnds.1,h₁ ▸ hEnds.2.1⟩
    · exact ⟨h₁ ▸ hEnds.2.1,h₀ ▸ hEnds.1⟩
  have h₀ : i.val = 0 := by
    by_contra hn
    exact hOff i.castSucc ⟨by change 0 < i.val; omega,i.isLt⟩ hV.1
  have h₁ : i.val+1 = Q.length := by
    by_contra hn
    have hi := i.isLt
    exact hOff i.succ ⟨by change 0 < i.val+1; omega,by change i.val+1<Q.length; omega⟩ hV.2
  ext f
  constructor
  · rintro ⟨j,rfl⟩
    have hj : j = i := by
      apply Fin.ext
      have hj := j.isLt
      omega
    exact Set.mem_singleton_iff.mpr (hj ▸ hi)
  · rintro rfl
    exact ⟨i,hi⟩

private theorem contact_order_exists (J : GraphCycle G)
    (h : ∃ x ∈ S.vertexSet ∩ J.vertexSet, ∃ y ∈ S.vertexSet ∩ J.vertexSet, x ≠ y) :
    Nonempty (CircleContactOrder S J) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  obtain ⟨a,ha⟩ := hx.2
  obtain ⟨b,hb⟩ := hy.2
  obtain ⟨k,hk,hkb⟩ := rotateIndex_covers J.length a b
  have hpos : 0 < k := by
    by_contra! hle
    have he : k = 0 := by omega
    subst k
    rw [rotateIndex_zero] at hkb
    exact hxy (ha.symm.trans ((congrArg J.vertex hkb).trans hb))
  refine ⟨⟨a,ha.symm ▸ hx.1, k,hpos,hk,?_⟩⟩
  rw [circlePosition,hkb,hb]
  exact hy.1

private abbrev PositiveKey (C : NestedJordanCycles D r) (S : GraphCycle G) :=
  {e : G.Edge // e ∈ S.edgeSet ∧ e ∉ circleEdges C}

private abbrev CircleKey (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle) :=
  Σ i : Fin r, {a : (O i).Arc // ∀ e ∈ ((O i).arcPath a).edgeSet, e ∉ S.edgeSet}

private abbrev RouteKey (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle) :=
  Sum (PositiveKey C S) (CircleKey O)

private def keyedRoute (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle) :
    RouteKey O → GraphPath G
  | .inl e => singletonRoute e.val (edge_endpoints S e.val e.property.1).2.2
  | .inr ⟨i,z⟩ => (O i).arcPath z.val

private theorem keyed_singleton_edges (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (e : PositiveKey C S) :
    (keyedRoute O (.inl e)).edgeSet = {e.val} :=
  singletonRoute_edges e.val (edge_endpoints S e.val e.property.1).2.2

private theorem keyed_circle_subsets (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (z : CircleKey O) :
    (keyedRoute O (.inr z)).vertexSet ⊆ (C.circle z.1).cycle.vertexSet ∧
    (keyedRoute O (.inr z)).edgeSet ⊆ (C.circle z.1).cycle.edgeSet :=
  (O z.1).arcPath_in_circle z.2.val

private theorem circle_edge_unique {e : G.Edge} {i j : Fin r}
    (hi : e ∈ (C.circle i).cycle.edgeSet) (hj : e ∈ (C.circle j).cycle.edgeSet) : i = j := by
  by_contra h
  exact Set.disjoint_left.mp (C.vertices_disjoint i j h)
    (edge_endpoints (C.circle i).cycle e hi).1 (edge_endpoints (C.circle j).cycle e hj).1

private theorem keyedRoute_exact_cover (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (e : G.Edge) (he : e ∈ retainedEdges C S \ (S.edgeSet ∩ circleEdges C)) :
    ∃! f : RouteKey O, e ∈ (keyedRoute O f).edgeSet := by
  classical
  by_cases heS : e ∈ S.edgeSet
  · have heC : e ∉ circleEdges C := fun h => he.2 ⟨heS,h⟩
    let p : PositiveKey C S := ⟨e,heS,heC⟩
    refine ⟨Sum.inl p,?_ ,?_⟩
    · change e ∈ (keyedRoute O (.inl p)).edgeSet
      rw [keyed_singleton_edges]
      exact rfl
    · intro f hf
      cases f with
      | inl p' =>
        change e ∈ (keyedRoute O (.inl p')).edgeSet at hf
        rw [keyed_singleton_edges] at hf
        exact congrArg Sum.inl (Subtype.ext (Set.mem_singleton_iff.mp hf).symm)
      | inr z => exact (z.2.property e hf heS).elim
  · have heC : e ∈ circleEdges C := he.1.resolve_left heS
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp heC
    obtain ⟨a,ha,huniq⟩ := (O i).arcPath_exact_one e hi
    have hactive (f : G.Edge) (hf : f ∈ ((O i).arcPath a).edgeSet) : f ∉ S.edgeSet := by
      intro hS
      have heq := path_singleton_if_contains_S_edge ((O i).arcPath a)
        ((O i).arcPath_inner_off_S a) f hS hf
      change e ∈ ((O i).arcPath a).edgeSet at ha
      rw [heq] at ha
      exact heS ((Set.mem_singleton_iff.mp ha).symm ▸ hS)
    let z : CircleKey O := ⟨i,⟨a,hactive⟩⟩
    refine ⟨Sum.inr z,ha,?_⟩
    intro f hf
    cases f with
    | inl p =>
      change e ∈ (keyedRoute O (.inl p)).edgeSet at hf
      rw [keyed_singleton_edges] at hf
      exact (heS ((Set.mem_singleton_iff.mp hf).symm ▸ p.property.1)).elim
    | inr y =>
      obtain ⟨j,b⟩ := y
      have hj : e ∈ (C.circle j).cycle.edgeSet := (keyed_circle_subsets O ⟨j,b⟩).2 hf
      have heq := circle_edge_unique hi hj
      subst j
      have hba : b.val = a := huniq b.val hf
      exact congrArg Sum.inr (congrArg (Sigma.mk i) (Subtype.ext hba))

private theorem keyedRoute_positive (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (f : RouteKey O) : 0 < (keyedRoute O f).length := by
  rcases f with p | ⟨i,z⟩
  · exact Nat.zero_lt_one
  · exact (O i).arcPath_pos z.val

private theorem keyedRoute_allowed (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (f : RouteKey O) : (keyedRoute O f).edgeSet ⊆ retainedEdges C S := by
  rcases f with p | z
  · rw [keyed_singleton_edges]
    rintro _ rfl
    exact Or.inl p.property.1
  · intro e he
    exact Or.inr (Set.mem_iUnion.mpr ⟨z.1,(keyed_circle_subsets O z).2 he⟩)

private theorem keyedRoute_endpoints (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (f : RouteKey O) :
    (keyedRoute O f).start ∈ S.vertexSet ∧ (keyedRoute O f).finish ∈ S.vertexSet := by
  rcases f with p | ⟨i,z⟩
  · exact ⟨(edge_endpoints S p.val p.property.1).1,(edge_endpoints S p.val p.property.1).2.1⟩
  · change ((O i).arcPath z.val).start ∈ S.vertexSet ∧ ((O i).arcPath z.val).finish ∈ S.vertexSet
    rw [(O i).arcPath_start,(O i).arcPath_finish]
    exact ⟨z.val.property.2.1,z.val.property.2.2.1⟩

private theorem keyedRoute_inner_off (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (f : RouteKey O) (j : Fin ((keyedRoute O f).length+1)) (hj : pathInside (keyedRoute O f) j) :
    (keyedRoute O f).vertex j ∉ S.vertexSet := by
  rcases f with p | ⟨i,z⟩
  · have h₀ := hj.1
    have h₁ := hj.2
    change j.val < 1 at h₁
    omega
  · exact (O i).arcPath_inner_off_S z.val j hj

private theorem keyedRoute_inner_disjoint (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (f g : RouteKey O) (hne : f ≠ g) (k : Fin ((keyedRoute O f).length+1))
    (hk : pathInside (keyedRoute O f) k) :
    (keyedRoute O f).vertex k ∉ (keyedRoute O g).vertexSet := by
  rcases g with p | ⟨j,w⟩
  · intro hm
    have hEnds := edge_endpoints S p.val p.property.1
    have hv := singletonRoute_vertices p.val hEnds.2.2 hm
    change (keyedRoute O f).vertex k = G.src p.val ∨ (keyedRoute O f).vertex k = G.dst p.val at hv
    exact keyedRoute_inner_off O f k hk (hv.elim (fun h => h.symm ▸ hEnds.1) (fun h => h.symm ▸ hEnds.2.1))
  · rcases f with p | ⟨i,z⟩
    · have h₀ := hk.1
      have h₁ := hk.2
      change k.val < 1 at h₁
      omega
    · by_cases h : i = j
      · subst j
        exact (O i).arcPath_inner_disjoint z.val w.val
          (fun h => hne (congrArg Sum.inr (congrArg (Sigma.mk i) (Subtype.ext h)))) k hk
      · intro hv
        exact Set.disjoint_left.mp (C.vertices_disjoint i j h)
          ((keyed_circle_subsets O ⟨i,z⟩).1 ⟨k,rfl⟩)
          ((keyed_circle_subsets O ⟨j,w⟩).1 hv)

private theorem keyedRoute_no_contact (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle)
    (f : RouteKey O) (e : G.Edge) (he : e ∈ (keyedRoute O f).edgeSet) :
    e ∉ S.edgeSet ∩ circleEdges C := by
  rcases f with p | z
  · have hp : e = p.val := Set.mem_singleton_iff.mp (keyed_singleton_edges O p ▸ he)
    intro hz
    exact p.property.2 (hp ▸ hz.2)
  · exact fun hz => z.2.property e he hz.1

/-- Actual route construction from genuine circle-contact orders. These
orders need only two contact witnesses apiece; all consecutive intervals and
exactly-one edge ownership are computed above. -/
noncomputable def routesOfCircleContactOrders
    (O : ∀ i : Fin r, CircleContactOrder S (C.circle i).cycle) :
    PhysicalRoutePartition C S := by
  classical
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  letI : Fintype (PositiveKey C S) := Fintype.ofFinite _
  letI : ∀ i : Fin r, Fintype {a : (O i).Arc // ∀ e ∈ ((O i).arcPath a).edgeSet, e ∉ S.edgeSet} :=
    fun _ => Fintype.ofFinite _
  letI : Fintype (CircleKey O) := inferInstanceAs
    (Fintype (Σ i : Fin r, {a : (O i).Arc // ∀ e ∈ ((O i).arcPath a).edgeSet, e ∉ S.edgeSet}))
  letI : Fintype (RouteKey O) := inferInstanceAs (Fintype (Sum (PositiveKey C S) (CircleKey O)))
  let E : Fin (Fintype.card (RouteKey O)) ≃ RouteKey O := (Fintype.equivFin _).symm
  refine ⟨_,fun f => keyedRoute O (E f),
    fun f => keyedRoute_positive O (E f),
    fun f => keyedRoute_allowed O (E f),
    fun f => (keyedRoute_endpoints O (E f)).1,
    fun f => (keyedRoute_endpoints O (E f)).2,
    fun f => keyedRoute_inner_off O (E f),
    fun f g h => keyedRoute_inner_disjoint O (E f) (E g) (fun he => h (E.injective he)),
    fun f => keyedRoute_no_contact O (E f),?_⟩
  intro e he
  obtain ⟨f,hf,huniq⟩ := keyedRoute_exact_cover O e he
  refine ⟨E.symm f,by simpa only [Equiv.apply_symm_apply] using hf,?_⟩
  intro g hg
  exact E.injective ((huniq (E g) hg).trans (E.apply_symm_apply f).symm)

/-- The original local zero-cost reduction inputs produce the complete
physical branch-and-route partition, without assuming any quotient
drawing, output cycle, image equation or preservation claim. -/
theorem physical_piece_partition_of_reduction_inputs (T : Set G.Vertex) (v : G.Vertex)
    (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet) :
    Nonempty (PhysicalPiecePartition C S) := by
  classical
  obtain ⟨B⟩ := contact_branch_partition_of_reduction_inputs C S T hT hTout hS
  have hO (i : Fin r) : Nonempty (CircleContactOrder S (C.circle i).cycle) := by
    obtain ⟨x,hx,y,hy,hxy,_⟩ :=
      local_zero_reduction_two_contacts D T r C S v hT hTout hr hvinside hS hvS i
    exact contact_order_exists _ ⟨x,hx,y,hy,hxy⟩
  let O := fun i => Classical.choice (hO i)
  exact ⟨(routesOfCircleContactOrders O).withBranches B⟩

#print axioms keyedRoute_exact_cover
#print axioms routesOfCircleContactOrders
#print axioms physical_piece_partition_of_reduction_inputs
end Q23.Repair.Normalization
