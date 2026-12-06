import RepairCombedProtectedGraphCore
import RepairCombedProtectedRecoverCut
import Mathlib.Data.Finset.Sort

open Set
namespace Q23.Repair.ProtectedBuild

variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}

/-- The actual cyclic vertex order of the subdivided input SAW and its
virtual closure. Edges are required at consecutive pairs but need not yet
be selected or shown distinct. -/
structure InitialOrbitData (ω : Environment) (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) where
  len : ℕ
  ge_three : 3 ≤ len
  vertex : Fin len → (G ω A n P e).Vertex
  injective : Function.Injective vertex
  links : ∀ i, ∃ f : (G ω A n P e).Edge, (G ω A n P e).Incident f
    (vertex i) (vertex (cycleNext len (by omega) i))
  marker_visits : ∀ k : ExteriorWalkStep A n P e, gV (mV k) ∈ range vertex
  closure_visits : gV zV ∈ range vertex

/-- Typed composition gate for the initial terminal cycle. -/
theorem initial_cycle_of_order (h : Nonempty (InitialOrbitData ω A n P e))
    (unique : ∀ (L : InitialOrbitData ω A n P e) (edge : Fin L.len → (G ω A n P e).Edge),
      (∀ i, (G ω A n P e).Incident (edge i)
        (L.vertex i) (L.vertex (cycleNext L.len (by have := L.ge_three; omega) i))) →
      Function.Injective edge) :
    ∃ s : GraphCycle (G ω A n P e),
      (∀ k : ExteriorWalkStep A n P e, gV (mV k) ∈ s.vertexSet) ∧ gV zV ∈ s.vertexSet := by
  classical
  obtain ⟨L⟩ := h
  let edge : Fin L.len → (G ω A n P e).Edge := fun i => Classical.choose (L.links i)
  have hInc := fun i => Classical.choose_spec (L.links i)
  let s : GraphCycle (G ω A n P e) := {
    length := L.len
    length_ge_two := by have := L.ge_three; omega
    vertex := L.vertex
    edge := edge
    vertex_injective := L.injective
    edge_injective := unique L edge hInc
    incidence := hInc }
  exact ⟨s,L.marker_visits,L.closure_visits⟩

private theorem cycle_edge_unique (L : InitialOrbitData ω A n P e)
    (edge : Fin L.len → (G ω A n P e).Edge)
    (hEdge : ∀ i, (G ω A n P e).Incident (edge i)
      (L.vertex i) (L.vertex (cycleNext L.len (by have := L.ge_three; omega) i))) :
    Function.Injective edge := by
  intro i j eq
  let nxt := cycleNext L.len (by have := L.ge_three; omega)
  have h₁ : (G ω A n P e).Incident (edge i) (L.vertex i) (L.vertex (nxt i)) := hEdge i
  have h₂ : (G ω A n P e).Incident (edge i) (L.vertex j) (L.vertex (nxt j)) := eq ▸ hEdge j
  have hcontra (hij : i = nxt j) (hji : j = nxt i) : i = j := by
    exfalso
    have h₁ := congrArg Fin.val hij
    have h₂ := congrArg Fin.val hji
    change i.val = (j.val+1) % L.len at h₁
    change j.val = (i.val+1) % L.len at h₂
    have hi := i.isLt
    have hj := j.isLt
    have h₃ := L.ge_three
    by_cases hi' : i.val+1 < L.len <;> by_cases hj' : j.val+1 < L.len
    · rw [Nat.mod_eq_of_lt hi'] at h₂
      rw [Nat.mod_eq_of_lt hj'] at h₁
      omega
    · rw [Nat.mod_eq_of_lt hi'] at h₂
      rw [show j.val+1=L.len by omega, Nat.mod_self] at h₁
      omega
    · rw [Nat.mod_eq_of_lt hj'] at h₁
      rw [show i.val+1=L.len by omega, Nat.mod_self] at h₂
      omega
    · rw [show i.val+1=L.len by omega, Nat.mod_self] at h₂
      omega
  rcases h₁ with h|h <;> rcases h₂ with k|k
  · exact L.injective (h.1.symm.trans k.1)
  · exact hcontra (L.injective (h.1.symm.trans k.1)) (L.injective (k.2.symm.trans h.2))
  · exact hcontra (L.injective (h.2.symm.trans k.2)) (L.injective (k.1.symm.trans h.1))
  · exact L.injective (h.2.symm.trans k.2)

private abbrev PathKey (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) :=
  Fin (P.1+1) ⊕ (ExteriorWalkStep A n P e ⊕ Unit)

private def keyRank : PathKey A n P e → ℕ
  | .inl i => 2*i.val
  | .inr (.inl k) => 2*k.val.val+1
  | .inr (.inr _) => 2*P.1+1

private theorem rank_injective : Function.Injective (@keyRank A n v P e) := by
  rintro (i|⟨k|z⟩) (j|⟨l|w⟩) h <;> simp only [keyRank] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  · omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Fin.ext (by omega)))
  · have := k.val.isLt; omega
  · omega
  · have := l.val.isLt; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim z w)

private noncomputable def realizeKey : PathKey A n P e → (G ω A n P e).Vertex
  | .inl i => gV (pV i)
  | .inr (.inl k) => gV (mV k)
  | .inr (.inr _) => gV zV

private theorem realizeKey_injective : Function.Injective (@realizeKey ω A n v P e) := by
  rintro (i|⟨k|z⟩) (j|⟨l|w⟩) h
  all_goals have h' := vFin.injective h
  all_goals simp only [pV,mV,zV,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h'
  · exact congrArg Sum.inl (P.2.injective (congrArg Subtype.val h'))
  · exact congrArg (Sum.inr ∘ Sum.inl) h'
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim z w)

private noncomputable def nextKey (x : PathKey A n P e) : PathKey A n P e := by
  classical
  rcases x with i|⟨k|_⟩
  · exact if h : i.val < P.1 then
      if hn : protectedWalkBond P ⟨i.val,h⟩ ∉ innerEdges (protectedBox A n e) then
        .inr (.inl ⟨⟨i.val,h⟩,hn⟩)
      else .inl (Fin.succ ⟨i.val,h⟩)
    else .inr (.inr ())
  · exact .inl k.val.succ
  · exact .inl 0

private theorem ordinary_walk_link (k : Fin P.1)
    (hk : protectedWalkBond P k ∈ innerEdges (protectedBox A n e)) :
    ∃ f : (G ω A n P e).Edge, (G ω A n P e).Incident f (gV (pV k.castSucc)) (gV (pV k.succ)) := by
  classical
  let f : ordinary ω A n P e := ⟨protectedWalkBond P k,hk,Or.inl (by
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)⟩
  let j : EL ω A n P e := pE f
  have hh : (protectedWalkBond P k).val = s(pointL (sL j),pointL (dL j)) :=
    labelL_endpoint (show labelL j = some (protectedWalkBond P k) from rfl)
  have hphys : ∃ x y : phys A n P e, sL j = .inl x ∧ dL j = .inl y := by
    exact ⟨_,_,rfl,rfl⟩
  obtain ⟨x,y,hx,hy⟩ := hphys
  rw [hx,hy] at hh
  change s(P.2.vertices k.castSucc,P.2.vertices k.succ) = s(x.val,y.val) at hh
  refine ⟨gE j,?_⟩
  unfold FiniteMultigraph.Incident
  rw [src_gE,dst_gE,hx,hy]
  rcases Sym2.eq_iff.mp hh with h|h
  · exact Or.inl ⟨congrArg (gV ∘ Sum.inl) (Subtype.ext h.1.symm),
      congrArg (gV ∘ Sum.inl) (Subtype.ext h.2.symm)⟩
  · exact Or.inr ⟨congrArg (gV ∘ Sum.inl) (Subtype.ext h.2.symm),
      congrArg (gV ∘ Sum.inl) (Subtype.ext h.1.symm)⟩

private theorem consecutive_key_link (x : PathKey A n P e) :
    ∃ f : (G ω A n P e).Edge, (G ω A n P e).Incident f
      (realizeKey x) (realizeKey (nextKey x)) := by
  classical
  rcases x with i|⟨k|z⟩
  · by_cases hi : i.val < P.1
    · let k : Fin P.1 := ⟨i.val,hi⟩
      have hki : k.castSucc = i := Fin.ext rfl
      by_cases hk : protectedWalkBond P k ∉ innerEdges (protectedBox A n e)
      · let m : ExteriorWalkStep A n P e := ⟨k,hk⟩
        refine ⟨gE (mE m false),?_⟩
        have hh : nextKey (.inl i : PathKey A n P e) = .inr (.inl m) := by simp [nextKey,hi,k,hk,m]
        rw [hh]
        left
        simp [src_gE,dst_gE,mE,sL,dL,m,realizeKey,hki]
      · have hh : nextKey (.inl i : PathKey A n P e) = .inl k.succ := by simp [nextKey,hi,k,hk]
        rw [hh, ← hki]
        exact ordinary_walk_link k (Classical.not_not.mp hk)
    · have hli : i = Fin.last P.1 := Fin.ext (by have := i.isLt; simp; omega)
      have hh : nextKey (.inl i : PathKey A n P e) = .inr (.inr ()) := by simp [nextKey,hi]
      rw [hh,hli]
      refine ⟨gE (zE false),Or.inl ?_⟩
      simp [src_gE,dst_gE,zE,sL,dL,realizeKey]
  · refine ⟨gE (mE k true),Or.inl ?_⟩
    simp [src_gE,dst_gE,mE,sL,dL,realizeKey,nextKey]
  · refine ⟨gE (zE true),Or.inl ?_⟩
    simp [src_gE,dst_gE,zE,sL,dL,realizeKey,nextKey]

private theorem rank_at_most (x : PathKey A n P e) : keyRank x ≤ 2*P.1+1 := by
  rcases x with i|⟨k|z⟩
  · simp only [keyRank]
    have := i.isLt
    omega
  · simp only [keyRank]
    have := k.val.isLt
    omega
  · exact le_rfl

private theorem next_key_rank (x : PathKey A n P e)
    (hx : x ≠ .inr (.inr ())) :
    keyRank x < keyRank (nextKey x) ∧
      ∀ y : PathKey A n P e, ¬(keyRank x < keyRank y ∧ keyRank y < keyRank (nextKey x)) := by
  classical
  rcases x with i|⟨k|z⟩
  · by_cases hi : i.val < P.1
    · let j : Fin P.1 := ⟨i.val,hi⟩
      by_cases hj : protectedWalkBond P j ∉ innerEdges (protectedBox A n e)
      · let m : ExteriorWalkStep A n P e := ⟨j,hj⟩
        have hh : nextKey (.inl i : PathKey A n P e) = .inr (.inl m) := by simp [nextKey,hi,j,hj,m]
        rw [hh]
        change 2*i.val < 2*i.val+1 ∧ ∀ y : PathKey A n P e,
          ¬(2*i.val < keyRank y ∧ keyRank y < 2*i.val+1)
        exact ⟨by omega, by intro y; omega⟩
      · have hh : nextKey (.inl i : PathKey A n P e) = .inl j.succ := by simp [nextKey,hi,j,hj]
        rw [hh]
        change 2*i.val < 2*(i.val+1) ∧ ∀ y : PathKey A n P e,
          ¬(2*i.val < keyRank y ∧ keyRank y < 2*(i.val+1))
        refine ⟨by omega,?_⟩
        rintro (l|⟨k|z⟩) hh
        · simp only [keyRank] at hh; omega
        · simp only [keyRank] at hh
          have hkj : k.val = j := Fin.ext (by change k.val.val = i.val; omega)
          exact hj (hkj ▸ k.property)
        · simp only [keyRank] at hh; omega
    · have hli : i.val = P.1 := by have := i.isLt; omega
      have hh : nextKey (.inl i : PathKey A n P e) = .inr (.inr ()) := by simp [nextKey,hi]
      rw [hh]
      change 2*i.val < 2*P.1+1 ∧ ∀ y : PathKey A n P e,
        ¬(2*i.val < keyRank y ∧ keyRank y < 2*P.1+1)
      exact ⟨by omega, by intro y; omega⟩
  · change 2*k.val.val+1 < 2*(k.val.val+1) ∧ ∀ y : PathKey A n P e,
      ¬(2*k.val.val+1 < keyRank y ∧ keyRank y < 2*(k.val.val+1))
    exact ⟨by omega, by intro y; omega⟩
  · exact (hx (congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim z ()))).elim

private theorem initial_order_exists (hpos : 0 < P.1) :
    Nonempty (InitialOrbitData ω A n P e) := by
  classical
  let X := PathKey A n P e
  letI : Fintype (ExteriorWalkStep A n P e) := Fintype.ofFinite _
  letI : Fintype X := inferInstanceAs (Fintype (PathKey A n P e))
  let ranks : Finset ℕ := Finset.univ.image (@keyRank A n v P e)
  let identify : X ≃ ↥ranks :=
    Equiv.ofBijective (fun x => ⟨keyRank x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩)
      ⟨fun _ _ h => rank_injective (congrArg Subtype.val h),
        fun y => by
          obtain ⟨x,_,hx⟩ := Finset.mem_image.mp y.property
          exact ⟨x,Subtype.ext hx⟩⟩
  let sort : Fin ranks.card ≃o ↥ranks := ranks.orderIsoOfFin rfl
  let key : Fin ranks.card ≃ X := sort.toEquiv.trans identify.symm
  have sort_key (i : Fin ranks.card) : (sort i).val = keyRank (key i) := by
    exact (congrArg Subtype.val (identify.apply_symm_apply (sort i))).symm
  have strict_order : StrictMono (fun i => keyRank (key i)) := by
    intro i j hij
    change keyRank (key i) < keyRank (key j)
    rw [← sort_key, ← sort_key]
    exact sort.strictMono hij
  have rank_min : keyRank (Sum.inl (0 : Fin (P.1+1)) : X) = 0 := rfl
  have rank_max : keyRank (.inr (.inr ()) : X) = 2*P.1+1 := rfl
  have ge3 : 3 ≤ ranks.card := by
    have hz : 0 ∈ ranks := (identify (.inl 0)).property
    have hm : 2*P.1 ∈ ranks := (identify (.inl (Fin.last _))).property
    have he : 2*P.1+1 ∈ ranks := (identify (.inr (.inr ()))).property
    have hh : ({0,2*P.1,2*P.1+1} : Finset ℕ) ⊆ ranks := by
      intro f hf
      simp only [Finset.mem_insert,Finset.mem_singleton] at hf
      rcases hf with (rfl | rfl | rfl)
      · exact hz
      · exact hm
      · exact he
    have hcard : ({0,2*P.1,2*P.1+1} : Finset ℕ).card = 3 := by
      simp [show 0 ≠ 2*P.1 by omega, show 0 ≠ 2*P.1+1 by omega]
    exact hcard ▸ Finset.card_le_card hh
  let z : Fin ranks.card := ⟨0,by omega⟩
  have key_index (i : Fin ranks.card) :
      key (cycleNext ranks.card (by omega) i) = nextKey (key i) := by
    by_cases hg : key i = .inr (.inr ())
    · have hi : i.val+1 = ranks.card := by
        by_contra! hb
        have hi : i.val+1 < ranks.card := by have := i.isLt; omega
        let j : Fin ranks.card := ⟨i.val+1, hi⟩
        have h := strict_order (show i < j from Nat.lt_succ_self _)
        change keyRank (key i) < keyRank (key j) at h
        rw [hg, rank_max] at h
        exact (not_lt_of_ge (rank_at_most (key j))) h
      have hs : cycleNext ranks.card (by omega) i = z := Fin.ext (by
        change (i.val+1)%ranks.card = 0
        rw [hi,Nat.mod_self])
      let first : X := .inl 0
      obtain ⟨j,hj⟩ := key.surjective first
      have hzero : j = z := by
        by_contra hjne
        have hjpos : z < j := by
          change 0 < j.val
          by_contra! h
          exact hjne (Fin.ext (by change j.val = 0; omega))
        have hh := strict_order hjpos
        change keyRank (key z) < keyRank (key j) at hh
        rw [hj] at hh
        change keyRank (key z) < 0 at hh
        omega
      rw [hs,hg,← hzero]
      exact hj
    · obtain ⟨j,hj⟩ := key.surjective (nextKey (key i))
      have hh := next_key_rank (key i) hg
      have hij : i < j := strict_order.lt_iff_lt.mp (hj.symm ▸ hh.1)
      have he : j.val = i.val+1 := by
        by_contra hn
        have hsmall : i.val+1 < j.val := by omega
        let k : Fin ranks.card := ⟨i.val+1, hsmall.trans j.isLt⟩
        exact hh.2 (key k) ⟨strict_order (show i < k from Nat.lt_succ_self _),
          hj ▸ strict_order (show k < j from hsmall)⟩
      have hs : cycleNext ranks.card (by omega) i = j := Fin.ext (by
        change (i.val+1)%ranks.card = j.val
        rw [← he,Nat.mod_eq_of_lt j.isLt])
      rwa [hs]
  exact ⟨{
    len := ranks.card
    ge_three := ge3
    vertex := realizeKey ∘ key
    injective := realizeKey_injective.comp key.injective
    links := by
      intro i
      change ∃ f, (G ω A n P e).Incident f (realizeKey (key i))
        (realizeKey (key (cycleNext ranks.card (by omega) i)))
      rw [key_index]
      exact consecutive_key_link (key i)
    marker_visits := by
      intro k
      obtain ⟨i,hi⟩ := key.surjective (.inr (.inl k))
      exact ⟨i,congrArg realizeKey hi⟩
    closure_visits := by
      obtain ⟨i,hi⟩ := key.surjective (.inr (.inr ()))
      exact ⟨i,congrArg realizeKey hi⟩
  }⟩

theorem initial_cycle (hpos : 0 < P.1) :
    ∃ s : GraphCycle (G ω A n P e),
      (∀ k : ExteriorWalkStep A n P e, gV (mV k) ∈ s.vertexSet) ∧ gV zV ∈ s.vertexSet :=
  initial_cycle_of_order (initial_order_exists hpos) cycle_edge_unique

end Q23.Repair.ProtectedBuild
#print axioms Q23.Repair.ProtectedBuild.initial_cycle_of_order
#print axioms Q23.Repair.ProtectedBuild.initial_cycle
