import RepairPositiveRiverMenger
import RepairPathOps
import RepairCycleCutArc

open Set
namespace Q23.Repair

private theorem annular_carrier_reach {G : FiniteMultigraph} (P : GraphPath G)
    (E : Set G.Edge) (Z : Finset G.Vertex)
    (hE : P.edgeSet ⊆ E) (hZ : Disjoint P.vertexSet (↑Z : Set G.Vertex))
    {x y : G.Vertex} (hx : x ∈ P.vertexSet) (hy : y ∈ P.vertexSet) :
    positiveRiver_reachable E Z x y := by
  have h (j : Fin (P.length+1)) : positiveRiver_reachable E Z P.start (P.vertex j) := by
    induction j using Fin.induction with
    | zero => exact Relation.EqvGen.refl _
    | succ j ih =>
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ⟨P.edge j,hE ⟨j,rfl⟩,
        P.incidence j,fun hz => Set.disjoint_left.mp hZ ⟨j.castSucc,rfl⟩ hz,
        fun hz => Set.disjoint_left.mp hZ ⟨j.succ,rfl⟩ hz⟩)
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h i)) (h j)

private theorem annular_path_edge_ends {G : FiniteMultigraph} (p : GraphPath G)
    {e : G.Edge} (he : e ∈ p.edgeSet) :
    G.src e ∈ p.vertexSet ∧ G.dst e ∈ p.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases p.incidence i with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact ⟨⟨i.castSucc,hs.symm⟩,⟨i.succ,ht.symm⟩⟩
  · exact ⟨⟨i.succ,hs.symm⟩,⟨i.castSucc,ht.symm⟩⟩

/-- The finite graph after the pinning step: the outer and inner circles are
already physically punctured at their unique contacts with L. All five types
are actual paths with original edge identities. -/
structure AnnularPinnedCarriers {G : FiniteMultigraph} (L : GraphPath G) (n : ℕ) where
  outerStem : Fin n → GraphPath G
  outerRemainder : Fin n → GraphPath G
  bridge : Fin n → GraphPath G
  innerRemainder : Fin n → GraphPath G
  innerStem : Fin n → GraphPath G
  prefix_disjoint : ∀ i j, i ≠ j → Disjoint (outerStem i).vertexSet (outerStem j).vertexSet
  outer_disjoint : ∀ i j, i ≠ j → Disjoint (outerRemainder i).vertexSet (outerRemainder j).vertexSet
  bridge_disjoint : ∀ i j, i ≠ j → Disjoint (bridge i).vertexSet (bridge j).vertexSet
  inner_disjoint : ∀ i j, i ≠ j → Disjoint (innerRemainder i).vertexSet (innerRemainder j).vertexSet
  suffix_disjoint : ∀ i j, i ≠ j → Disjoint (innerStem i).vertexSet (innerStem j).vertexSet
  prefix_avoids_pinned : ∀ i, Disjoint (outerStem i).vertexSet L.vertexSet
  outer_avoids_pinned : ∀ i, Disjoint (outerRemainder i).vertexSet L.vertexSet
  bridge_avoids_pinned : ∀ i, Disjoint (bridge i).vertexSet L.vertexSet
  inner_avoids_pinned : ∀ i, Disjoint (innerRemainder i).vertexSet L.vertexSet
  suffix_avoids_pinned : ∀ i, Disjoint (innerStem i).vertexSet L.vertexSet
  prefix_hits_outer : ∀ i j, ((outerStem i).vertexSet ∩ (outerRemainder j).vertexSet).Nonempty
  outer_hits_bridge : ∀ i j, ((outerRemainder i).vertexSet ∩ (bridge j).vertexSet).Nonempty
  bridge_hits_inner : ∀ i j, ((bridge i).vertexSet ∩ (innerRemainder j).vertexSet).Nonempty
  inner_hits_suffix : ∀ i j, ((innerRemainder i).vertexSet ∩ (innerStem j).vertexSet).Nonempty

abbrev AnnularPinnedCarriers.edgeSupport {G : FiniteMultigraph} {L : GraphPath G} {n : ℕ}
    (F : AnnularPinnedCarriers L n) : Set G.Edge :=
  (⋃ i, (F.outerStem i).edgeSet) ∪ (⋃ i, (F.outerRemainder i).edgeSet) ∪
    (⋃ i, (F.bridge i).edgeSet) ∪ (⋃ i, (F.innerRemainder i).edgeSet) ∪
    ⋃ i, (F.innerStem i).edgeSet

/-- Five surviving objects witness the precise strict-edge nonseparation
statement consumed by finite vertex Menger. -/
theorem annular_pinned_no_small_separator {G : FiniteMultigraph} {L : GraphPath G} {n : ℕ}
    (F : AnnularPinnedCarriers L n) (Z : Finset G.Vertex) (hZ : Z.card < n) :
    ∃ i j, (F.outerStem i).start ∉ Z ∧ (F.innerStem j).finish ∉ Z ∧
      positiveRiver_reachable F.edgeSupport Z (F.outerStem i).start (F.innerStem j).finish := by
  obtain ⟨i,hi⟩ := positiveRiver_object_missed Z (fun i => (F.outerStem i).vertexSet) F.prefix_disjoint hZ
  obtain ⟨j,hj⟩ := positiveRiver_object_missed Z (fun i => (F.outerRemainder i).vertexSet) F.outer_disjoint hZ
  obtain ⟨k,hk⟩ := positiveRiver_object_missed Z (fun i => (F.bridge i).vertexSet) F.bridge_disjoint hZ
  obtain ⟨l,hl⟩ := positiveRiver_object_missed Z (fun i => (F.innerRemainder i).vertexSet) F.inner_disjoint hZ
  obtain ⟨m,hm⟩ := positiveRiver_object_missed Z (fun i => (F.innerStem i).vertexSet) F.suffix_disjoint hZ
  obtain ⟨v₁,hv₁,hv₂⟩ := F.prefix_hits_outer i j
  obtain ⟨v₂,hv₃,hv₄⟩ := F.outer_hits_bridge j k
  obtain ⟨v₃,hv₅,hv₆⟩ := F.bridge_hits_inner k l
  obtain ⟨v₄,hv₇,hv₈⟩ := F.inner_hits_suffix l m
  have h₁ : (F.outerStem i).edgeSet ⊆ F.edgeSupport :=
    fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩))))
  have h₂ : (F.outerRemainder j).edgeSet ⊆ F.edgeSupport :=
    fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))))
  have h₃ : (F.bridge k).edgeSet ⊆ F.edgeSupport :=
    fun _ h => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k,h⟩)))
  have h₄ : (F.innerRemainder l).edgeSet ⊆ F.edgeSupport :=
    fun _ h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,h⟩))
  have h₅ : (F.innerStem m).edgeSet ⊆ F.edgeSupport :=
    fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨m,h⟩)
  refine ⟨i,m,fun h => Set.disjoint_left.mp hi ⟨0,rfl⟩ h,
    fun h => Set.disjoint_left.mp hm ⟨Fin.last _,rfl⟩ h,?_⟩
  exact Relation.EqvGen.trans _ _ _ (annular_carrier_reach _ _ _ h₁ hi ⟨0,rfl⟩ hv₁)
    (Relation.EqvGen.trans _ _ _ (annular_carrier_reach _ _ _ h₂ hj hv₂ hv₃)
      (Relation.EqvGen.trans _ _ _ (annular_carrier_reach _ _ _ h₃ hk hv₄ hv₅)
        (Relation.EqvGen.trans _ _ _ (annular_carrier_reach _ _ _ h₄ hl hv₆ hv₇)
          (annular_carrier_reach _ _ _ h₅ hm hv₈ ⟨Fin.last _,rfl⟩))))

/-- The pinned first route plus the remaining Menger paths. The exact
remaining permutation is returned, rather than asserted to be prescribed
until the slit/linear-order geometry identifies it. -/
theorem annular_pinned_remaining_menger {G : FiniteMultigraph} {L : GraphPath G} {n : ℕ}
    (F : AnnularPinnedCarriers L n) :
    ∃ (out : Fin n ≃ Fin n) (P : Fin n → GraphPath G),
      (∀ i, (P i).start = (F.outerStem i).start ∧ (P i).finish = (F.innerStem (out i)).finish ∧
        (P i).edgeSet ⊆ F.edgeSupport ∧ Disjoint (P i).vertexSet L.vertexSet) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  classical
  let x : Fin n ↪ G.Vertex := ⟨(fun i => (F.outerStem i).start),by
    intro i j h
    by_contra hh
    exact Set.disjoint_left.mp (F.prefix_disjoint i j hh) ⟨0,rfl⟩ ⟨0,h.symm⟩⟩
  let y : Fin n ↪ G.Vertex := ⟨(fun i => (F.innerStem i).finish),by
    intro i j h
    by_contra hh
    exact Set.disjoint_left.mp (F.suffix_disjoint i j hh) ⟨Fin.last _,rfl⟩ ⟨Fin.last _,h.symm⟩⟩
  obtain ⟨out,P,hP,hPd⟩ := positiveRiver_finite_menger F.edgeSupport x y
    (annular_pinned_no_small_separator F)
  let perm := Equiv.ofBijective out ⟨out.injective,Finite.surjective_of_injective out.injective⟩
  refine ⟨perm,P,?_,hPd⟩
  intro i
  refine ⟨(hP i).1,(hP i).2.1,(hP i).2.2,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨j,rfl⟩ hL
  by_cases hj : j = 0
  · subst j
    have hh := (hP i).1
    change (P i).vertex 0 = (F.outerStem i).start at hh
    rw [hh] at hL
    exact Set.disjoint_left.mp (F.prefix_avoids_pinned i) ⟨0,rfl⟩ hL
  · have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    let k : Fin (P i).length := ⟨j.val-1,by have := j.isLt; omega⟩
    have hk : k.succ = j := Fin.ext (by change j.val-1+1 = j.val; omega)
    have hh := (P i).incidence k
    rw [hk] at hh
    let e := (P i).edge k
    have he : e ∈ F.edgeSupport := (hP i).2.2 ⟨k,rfl⟩
    have hn (Q : GraphPath G) (heQ : e ∈ Q.edgeSet)
        (hQ : Disjoint Q.vertexSet L.vertexSet) : False := by
      have hend := annular_path_edge_ends Q heQ
      exact Set.disjoint_left.mp hQ
        (hh.elim (fun h => h.2 ▸ hend.2) (fun h => h.1 ▸ hend.1)) hL
    rcases he with (((ha | hb) | hc) | hd) | he
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp ha
      exact hn _ ht (F.prefix_avoids_pinned t)
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hb
      exact hn _ ht (F.outer_avoids_pinned t)
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hc
      exact hn _ ht (F.bridge_avoids_pinned t)
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hd
      exact hn _ ht (F.inner_avoids_pinned t)
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp he
      exact hn _ ht (F.suffix_avoids_pinned t)

end Q23.Repair

#print axioms Q23.Repair.annular_pinned_no_small_separator
#print axioms Q23.Repair.annular_pinned_remaining_menger

namespace Q23.Repair

/-- A physical simple cycle minus one vertex is an actual path, including
the length-two multigraph case. The remaining edges are precisely the
original edges whose two ends survive. -/
theorem annular_cycle_puncture {G : FiniteMultigraph} (C : GraphCycle G) (k : Fin C.length) :
    ∃ P : GraphPath G,
      P.vertexSet = C.vertexSet \ {C.vertex k} ∧
      P.edgeSet = {e ∈ C.edgeSet | G.src e ≠ C.vertex k ∧ G.dst e ≠ C.vertex k} := by
  let N := C.length
  have hN : 2 ≤ N := C.length_ge_two
  let j (t : ℕ) : Fin N := ⟨(k.val+1+t) % N,Nat.mod_lt _ (by omega)⟩
  have hj (t : ℕ) (ht : t+1 < N) :
      (j t).val = if k.val+1+t < N then k.val+1+t else k.val+1+t-N := by
    change (k.val+1+t) % N = _
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rename_i h
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt]
      have := k.isLt
      change k.val < N at this
      omega
  have hstep (t : ℕ) : cycleNext N (by omega) (j t) = j (t+1) := by
    apply Fin.ext
    change ((k.val+1+t)%N+1)%N = (k.val+1+(t+1))%N
    rw [Nat.mod_add_mod, Nat.add_assoc (k.val+1) t 1]
  have hno (t : ℕ) (ht : t+1 < N) : j t ≠ k := by
    intro he
    have h := congrArg Fin.val he
    rw [hj t ht] at h
    split at h <;> omega
  have hji (t u : ℕ) (ht : t+1 < N) (hu : u+1 < N) (he : j t = j u) : t = u := by
    have h := congrArg Fin.val he
    rw [hj t ht,hj u hu] at h
    split at h <;> split at h <;> omega
  have hback (l : Fin N) (hl : l ≠ k) : ∃ t, t+1 < N ∧ j t = l := by
    have hk : k.val < N := k.isLt
    have hL : l.val < N := l.isLt
    rcases lt_or_gt_of_ne (fun h => hl (Fin.ext h)) with h | h
    · let t := l.val+N-(k.val+1)
      have ht : t+1 < N := by dsimp [t]; omega
      refine ⟨t,ht,Fin.ext ?_⟩
      rw [hj t ht,if_neg (by dsimp [t]; omega)]
      dsimp [t]
      omega
    · let t := l.val-(k.val+1)
      have ht : t+1 < N := by dsimp [t]; omega
      refine ⟨t,ht,Fin.ext ?_⟩
      rw [hj t ht,if_pos (by dsimp [t]; omega)]
      dsimp [t]
      omega
  have hlast : j (N-1) = k := by
    apply Fin.ext
    change (k.val+1+(N-1)) % N = k.val
    rw [show k.val+1+(N-1) = k.val+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show k.val < N from k.isLt)]
  let P : GraphPath G :=
    { length := N-2
      vertex := fun i => C.vertex (j i.val)
      edge := fun i => C.edge (j i.val)
      vertex_injective := by
        intro i l h
        apply Fin.ext
        have hi := i.isLt
        have hl := l.isLt
        exact hji _ _ (by omega) (by omega) (C.vertex_injective h)
      incidence := by
        intro i
        have h := C.incidence (j i.val)
        rw [hstep i.val] at h
        exact h }
  refine ⟨P,?_,?_⟩
  · ext v
    constructor
    · rintro ⟨i,rfl⟩
      have hi : i.val < N-2+1 := i.isLt
      exact ⟨⟨_,rfl⟩,fun h => hno i.val (by omega) (C.vertex_injective h)⟩
    · rintro ⟨⟨l,rfl⟩,hl⟩
      obtain ⟨t,ht,hj⟩ := hback l (fun he => hl (congrArg C.vertex he))
      exact ⟨⟨t,by change t < N-2+1; omega⟩,congrArg C.vertex hj⟩
  · ext e
    constructor
    · rintro ⟨i,rfl⟩
      have hi : i.val < N-2 := i.isLt
      have h₁ : C.vertex (j i.val) ≠ C.vertex k :=
        fun h => hno i.val (by omega) (C.vertex_injective h)
      have h₂ : C.vertex (j (i.val+1)) ≠ C.vertex k :=
        fun h => hno (i.val+1) (by omega) (C.vertex_injective h)
      have h := C.incidence (j i.val)
      rw [hstep i.val] at h
      rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨⟨_,rfl⟩,ha.symm ▸ h₁,hb.symm ▸ h₂⟩
      · exact ⟨⟨_,rfl⟩,ha.symm ▸ h₂,hb.symm ▸ h₁⟩
    · rintro ⟨⟨l,rfl⟩,hs,htd⟩
      have hh := C.incidence l
      have hne : l ≠ k := fun he =>
        hh.elim (fun h => hs (h.1.trans (congrArg C.vertex he)))
          (fun h => htd (h.2.trans (congrArg C.vertex he)))
      obtain ⟨t,ht,hj⟩ := hback l hne
      have ht' : t < N-2 := by
        by_contra! h
        have he : t+1 = N-1 := by omega
        have hnext : cycleNext N (by omega) l = k := by
          rw [← hj,hstep,he,hlast]
        exact hh.elim (fun h => htd (h.2.trans (congrArg C.vertex hnext)))
          (fun h => hs (h.1.trans (congrArg C.vertex hnext)))
      exact ⟨⟨t,ht'⟩,congrArg C.edge hj⟩

end Q23.Repair

#print axioms Q23.Repair.annular_cycle_puncture

namespace Q23.Repair

/-- The pre-deletion carriers. Circle intersections with the actual pinned
path are specified at the two removed vertex indices; no path avoiding
those circles, and no solution linkage, is part of this input. -/
structure AnnularPinnedRows {G : FiniteMultigraph} (L : GraphPath G) (n : ℕ) where
  outerStem : Fin n → GraphPath G
  outerCircle : Fin n → GraphCycle G
  bridge : Fin n → GraphPath G
  innerCircle : Fin n → GraphCycle G
  innerStem : Fin n → GraphPath G
  outerPuncture : ∀ i, Fin (outerCircle i).length
  innerPuncture : ∀ i, Fin (innerCircle i).length
  outer_hit_exact : ∀ i, (outerCircle i).vertexSet ∩ L.vertexSet =
    {(outerCircle i).vertex (outerPuncture i)}
  inner_hit_exact : ∀ i, (innerCircle i).vertexSet ∩ L.vertexSet =
    {(innerCircle i).vertex (innerPuncture i)}
  prefix_disjoint : ∀ i j, i ≠ j → Disjoint (outerStem i).vertexSet (outerStem j).vertexSet
  outer_disjoint : ∀ i j, i ≠ j → Disjoint (outerCircle i).vertexSet (outerCircle j).vertexSet
  bridge_disjoint : ∀ i j, i ≠ j → Disjoint (bridge i).vertexSet (bridge j).vertexSet
  inner_disjoint : ∀ i j, i ≠ j → Disjoint (innerCircle i).vertexSet (innerCircle j).vertexSet
  suffix_disjoint : ∀ i j, i ≠ j → Disjoint (innerStem i).vertexSet (innerStem j).vertexSet
  prefix_avoids_pinned : ∀ i, Disjoint (outerStem i).vertexSet L.vertexSet
  bridge_avoids_pinned : ∀ i, Disjoint (bridge i).vertexSet L.vertexSet
  suffix_avoids_pinned : ∀ i, Disjoint (innerStem i).vertexSet L.vertexSet
  prefix_hits_outer : ∀ i j, ((outerStem i).vertexSet ∩ (outerCircle j).vertexSet).Nonempty
  outer_hits_bridge : ∀ i j, ((outerCircle i).vertexSet ∩ (bridge j).vertexSet).Nonempty
  bridge_hits_inner : ∀ i j, ((bridge i).vertexSet ∩ (innerCircle j).vertexSet).Nonempty
  inner_hits_suffix : ∀ i j, ((innerCircle i).vertexSet ∩ (innerStem j).vertexSet).Nonempty

/-- Delete exactly the pinned vertex on each row. The concrete punctured
paths retain every intersection needed by the five-carrier argument. -/
theorem annular_build_pinned_carriers {G : FiniteMultigraph} {L : GraphPath G} {n : ℕ}
    (F : AnnularPinnedRows L n) :
    ∃ K : AnnularPinnedCarriers L n,
      K.outerStem = F.outerStem ∧ K.bridge = F.bridge ∧ K.innerStem = F.innerStem ∧
      (∀ i, (K.outerRemainder i).vertexSet = (F.outerCircle i).vertexSet \ L.vertexSet ∧
        (K.outerRemainder i).edgeSet = {e ∈ (F.outerCircle i).edgeSet |
          G.src e ∉ L.vertexSet ∧ G.dst e ∉ L.vertexSet}) ∧
      (∀ i, (K.innerRemainder i).vertexSet = (F.innerCircle i).vertexSet \ L.vertexSet ∧
        (K.innerRemainder i).edgeSet = {e ∈ (F.innerCircle i).edgeSet |
          G.src e ∉ L.vertexSet ∧ G.dst e ∉ L.vertexSet}) := by
  classical
  have puncture (C : GraphCycle G) (k : Fin C.length)
      (hc : C.vertexSet ∩ L.vertexSet = {C.vertex k}) :
      ∃ P : GraphPath G, P.vertexSet = C.vertexSet \ L.vertexSet ∧
        P.edgeSet = {e ∈ C.edgeSet | G.src e ∉ L.vertexSet ∧ G.dst e ∉ L.vertexSet} := by
    obtain ⟨P,hV,hE⟩ := annular_cycle_puncture C k
    have hh {v : G.Vertex} (hv : v ∈ C.vertexSet) : v ∈ L.vertexSet ↔ v = C.vertex k := by
      constructor
      · intro h
        have he : v ∈ C.vertexSet ∩ L.vertexSet := ⟨hv,h⟩
        rw [hc] at he
        exact he
      · intro h
        have he : v ∈ ({C.vertex k} : Set G.Vertex) := h
        rw [← hc] at he
        exact he.2
    refine ⟨P,?_,?_⟩
    · rw [hV]
      ext v
      constructor
      · rintro ⟨hv,hne⟩
        exact ⟨hv,fun h => hne ((hh hv).mp h)⟩
      · rintro ⟨hv,hL⟩
        exact ⟨hv,fun h => hL ((hh hv).mpr h)⟩
    · rw [hE]
      ext e
      have hEnds (he : e ∈ C.edgeSet) : G.src e ∈ C.vertexSet ∧ G.dst e ∈ C.vertexSet := by
        obtain ⟨i,rfl⟩ := he
        rcases C.incidence i with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact ⟨⟨i,ha.symm⟩,⟨_,hb.symm⟩⟩
        · exact ⟨⟨_,ha.symm⟩,⟨i,hb.symm⟩⟩
      constructor
      · rintro ⟨he,hs,ht⟩
        exact ⟨he,(hh (hEnds he).1).not.mpr hs,(hh (hEnds he).2).not.mpr ht⟩
      · rintro ⟨he,hs,ht⟩
        exact ⟨he,(hh (hEnds he).1).not.mp hs,(hh (hEnds he).2).not.mp ht⟩
  choose U hU hUE using fun i => puncture (F.outerCircle i) (F.outerPuncture i) (F.outer_hit_exact i)
  choose V hV hVE using fun i => puncture (F.innerCircle i) (F.innerPuncture i) (F.inner_hit_exact i)
  have hUs (i) : (U i).vertexSet ⊆ (F.outerCircle i).vertexSet := by rw [hU]; exact Set.sdiff_subset
  have hVs (i) : (V i).vertexSet ⊆ (F.innerCircle i).vertexSet := by rw [hV]; exact Set.sdiff_subset
  let K : AnnularPinnedCarriers L n :=
    ⟨F.outerStem,U,F.bridge,V,F.innerStem,F.prefix_disjoint,
      (fun i j h => Disjoint.mono (hUs i) (hUs j) (F.outer_disjoint i j h)),
      F.bridge_disjoint,(fun i j h => Disjoint.mono (hVs i) (hVs j) (F.inner_disjoint i j h)),
      F.suffix_disjoint,F.prefix_avoids_pinned,
      (fun i => by rw [hU]; exact Set.disjoint_sdiff_left),
      F.bridge_avoids_pinned,(fun i => by rw [hV]; exact Set.disjoint_sdiff_left),
      F.suffix_avoids_pinned,?_,?_,?_,?_⟩
  · exact ⟨K,rfl,rfl,rfl,(fun i => ⟨hU i,hUE i⟩),(fun i => ⟨hV i,hVE i⟩)⟩
  · intro i j
    obtain ⟨v,h₁,h₂⟩ := F.prefix_hits_outer i j
    exact ⟨v,h₁,(hU j).symm ▸ ⟨h₂,fun h => Set.disjoint_left.mp (F.prefix_avoids_pinned i) h₁ h⟩⟩
  · intro i j
    obtain ⟨v,h₁,h₂⟩ := F.outer_hits_bridge i j
    exact ⟨v,(hU i).symm ▸ ⟨h₁,fun h => Set.disjoint_left.mp (F.bridge_avoids_pinned j) h₂ h⟩,h₂⟩
  · intro i j
    obtain ⟨v,h₁,h₂⟩ := F.bridge_hits_inner i j
    exact ⟨v,h₁,(hV j).symm ▸ ⟨h₂,fun h => Set.disjoint_left.mp (F.bridge_avoids_pinned i) h₁ h⟩⟩
  · intro i j
    obtain ⟨v,h₁,h₂⟩ := F.inner_hits_suffix i j
    exact ⟨v,(hV i).symm ▸ ⟨h₁,fun h => Set.disjoint_left.mp (F.suffix_avoids_pinned j) h₂ h⟩,h₂⟩

/-- The first pair is pinned at the actual path L and no other route touches
it. The other endpoints are exhausted by Menger. This is exactly the
pre-slit conclusion, with the non-prescribed tail permutation explicit. -/
theorem annular_pinned_linkage_before_slit {G : FiniteMultigraph}
    {L : GraphPath G} {n : ℕ} (F : AnnularPinnedRows L n) :
    ∃ (K : AnnularPinnedCarriers L n) (out : Fin n ≃ Fin n) (P : Fin (n+1) → GraphPath G),
      P 0 = L ∧ (∀ i, (P i.succ).start = (F.outerStem i).start ∧
        (P i.succ).finish = (F.innerStem (out i)).finish ∧ (P i.succ).edgeSet ⊆ K.edgeSupport) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  obtain ⟨K,hK₁,_,hK₂,_,_⟩ := annular_build_pinned_carriers F
  obtain ⟨out,P,hP,hD⟩ := annular_pinned_remaining_menger K
  let Q : Fin (n+1) → GraphPath G := Fin.cases L P
  refine ⟨K,out,Q,rfl,?_,?_⟩
  · intro i
    have h := hP i
    rw [hK₁,hK₂] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
      exact (hP j).2.2.2.symm
    · intro j
      refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
      · exact (hP i).2.2.2
      · exact hD i j (fun he => h (congrArg Fin.succ he))

end Q23.Repair

#print axioms Q23.Repair.annular_build_pinned_carriers
#print axioms Q23.Repair.annular_pinned_linkage_before_slit

namespace Q23.Repair

private theorem annular_circle_distance (L : ℕ) (a b : Fin L) :
    cycleForwardDistance L a b = if a.val ≤ b.val then b.val-a.val else b.val+L-a.val := by
  unfold cycleForwardDistance
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i h
    rw [show b.val+L-a.val = b.val-a.val+L by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · rename_i h
    exact Nat.mod_eq_of_lt (by omega)

private theorem annular_cycle_two_arcs_meet_only_ends (L : ℕ) (a b x : Fin L)
    (ha : x ≠ a) (hb : x ≠ b)
    (hx : cycleForwardDistance L a x ≤ cycleForwardDistance L a b)
    (hy : cycleForwardDistance L b x ≤ cycleForwardDistance L b a) : False := by
  have ha' : x.val ≠ a.val := fun h => ha (Fin.ext h)
  have hb' : x.val ≠ b.val := fun h => hb (Fin.ext h)
  rw [annular_circle_distance,annular_circle_distance] at hx hy
  split at hx <;> split at hx <;> split at hy <;> split at hy <;> omega

/-- The actual middle row admits a joining arc that leaves n of the 2n+2
original point contacts entirely untouched. This is the finite pigeonhole
step in choosing the bridge rails, before attaching the two half-rails. -/
theorem annular_middle_arc_spare_contacts {G : FiniteMultigraph} (C : GraphCycle G) (n : ℕ)
    (contact : Fin (2*n+2) ↪ Fin C.length) (a b : Fin (2*n+2)) (hab : a ≠ b) :
    ∃ (J : GraphPath G) (spare : Finset (Fin (2*n+2))),
      J.start = C.vertex (contact a) ∧ J.finish = C.vertex (contact b) ∧
      J.vertexSet ⊆ C.vertexSet ∧ J.edgeSet ⊆ C.edgeSet ∧
      n ≤ spare.card ∧ ∀ i ∈ spare, C.vertex (contact i) ∉ J.vertexSet := by
  classical
  obtain ⟨P,_,_,hPs,hPt,hPV,hPE⟩ := graphCycle_forward_arc C (contact a) (contact b)
    (fun h => hab (contact.injective h))
  obtain ⟨Q,_,_,hQs,hQt,hQV,hQE⟩ := graphCycle_forward_arc C (contact b) (contact a)
    (fun h => hab (contact.injective h).symm)
  let A := Finset.univ.filter (fun i => C.vertex (contact i) ∉ P.vertexSet)
  let B := Finset.univ.filter (fun i => C.vertex (contact i) ∉ Q.vertexSet)
  let F : Finset (Fin (2*n+2)) := Finset.univ \ {a,b}
  have hCover : F ⊆ A ∪ B := by
    intro i hi
    have hi' := (Finset.mem_sdiff.mp hi).2
    have hiA : i ≠ a := fun h => hi' (h.symm ▸ Finset.mem_insert_self _ _)
    have hiB : i ≠ b := fun h => hi' (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    by_contra! h
    have h₁ : C.vertex (contact i) ∈ P.vertexSet := by
      by_contra hn
      exact h (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))
    have h₂ : C.vertex (contact i) ∈ Q.vertexSet := by
      by_contra hn
      exact h (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))
    rw [hPV] at h₁
    rw [hQV] at h₂
    obtain ⟨u,hu,hd₁⟩ := h₁
    obtain ⟨v,hv,hd₂⟩ := h₂
    rw [← C.vertex_injective hu] at hd₁
    rw [← C.vertex_injective hv] at hd₂
    exact annular_cycle_two_arcs_meet_only_ends C.length (contact a) (contact b) (contact i)
      (fun h => hiA (contact.injective h)) (fun h => hiB (contact.injective h)) hd₁ hd₂
  have hCard : F.card = 2*n := by
    change (Finset.univ \ ({a,b} : Finset (Fin (2*n+2)))).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hab]
  have hSum : F.card ≤ A.card+B.card :=
    (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
  by_cases hA : n ≤ A.card
  · refine ⟨P,A,hPs,hPt,?_,?_,hA,fun i h => (Finset.mem_filter.mp h).2⟩
    · rw [hPV]
      rintro _ ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · rw [hPE]
      rintro _ ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
  · obtain ⟨J,_,hs,ht,hV,hE⟩ := graphPath_reverse_exists Q
    refine ⟨J,B,hs.trans hQt,ht.trans hQs,?_,?_,by omega,?_⟩
    · rw [hV,hQV]
      rintro _ ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · rw [hE,hQE]
      rintro _ ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · intro i hi
      rw [hV]
      exact (Finset.mem_filter.mp hi).2

end Q23.Repair

#print axioms Q23.Repair.annular_middle_arc_spare_contacts
