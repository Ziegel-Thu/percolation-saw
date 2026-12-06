import RepairUniformSupplyRingRailContactPositive

open Set
namespace Q23.Repair

private theorem endpoint_saw_concat_order {s t : Vertex} {m k : ℕ} (p : SAW s m)
    (q : SAW t k) (hj : p.vertices (Fin.last m) = t)
    (hi : Set.range p.vertices ∩ Set.range q.vertices = {p.vertices (Fin.last m)}) :
    ∃ r : SAW s (m + k),
      r.vertices (Fin.last (m + k)) = q.vertices (Fin.last k) ∧
      Set.range r.vertices = Set.range p.vertices ∪ Set.range q.vertices ∧
      walkEdges r = walkEdges p ∪ walkEdges q ∧
      (∀ i : Fin (m+1), r.vertices (i.castLE (by omega)) = p.vertices i) ∧
      (∀ i : Fin (k+1), r.vertices (Fin.natAdd m i) = q.vertices i) := by
  let v : Fin (m + k + 1) → Vertex :=
    Fin.append (m := m) (n := k + 1)
      (fun i : Fin m => p.vertices i.castSucc) q.vertices
  have vl (i : Fin (m + 1)) :
      v (i.castLE (by omega)) = p.vertices i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change v (Fin.natAdd m (0 : Fin (k + 1))) = p.vertices (Fin.last m)
      simpa [v, hj] using q.start
    · change v (Fin.castAdd (k + 1) j) = p.vertices j.castSucc
      simp [v]
  have vr (i : Fin (k + 1)) : v (Fin.natAdd m i) = q.vertices i := by
    simp [v]
  have vinj : Function.Injective v := by
    apply (Fin.append_injective_iff (m := m) (n := k + 1)).mpr
    refine ⟨?_, q.injective, ?_⟩
    · intro a b h
      exact Fin.castSucc_injective _ (p.injective h)
    · intro i j h
      have hm : p.vertices i.castSucc ∈ Set.range p.vertices ∩ Set.range q.vertices :=
        ⟨⟨i.castSucc, rfl⟩, ⟨j, h.symm⟩⟩
      have he : p.vertices i.castSucc = p.vertices (Fin.last m) := by simpa [hi] using hm
      have hn := congrArg Fin.val (p.injective he)
      simp only [Fin.val_castSucc, Fin.val_last] at hn
      omega
  have vadj : ∀ i : Fin (m + k), latticeAdj (v i.castSucc) (v i.succ) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have h0 : (Fin.castAdd k j).castSucc = j.castSucc.castLE (by omega) := Fin.ext rfl
      have h1 : (Fin.castAdd k j).succ = j.succ.castLE (by omega) := Fin.ext rfl
      rw [h0, h1, vl, vl]
      exact p.adjacent j
    · intro j
      have h0 : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
      have h1 : (Fin.natAdd m j).succ = Fin.natAdd m j.succ := Fin.ext (by simp; omega)
      rw [h0, h1, vr, vr]
      exact q.adjacent j
  let r : SAW s (m + k) := ⟨v, by simpa using (vl 0).trans p.start, vadj, vinj⟩
  refine ⟨r, ?_, ?_, ?_, vl, vr⟩
  · change v (Fin.last (m + k)) = q.vertices (Fin.last k)
    simpa using vr (Fin.last k)
  · change Set.range v = Set.range p.vertices ∪ Set.range q.vertices
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (m := m) (n := k + 1) ?_ ?_ i
      · intro j; exact Or.inl ⟨j.castSucc, by simp [v]⟩
      · intro j; exact Or.inr ⟨j, (vr j).symm⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i.castLE (by omega), (vl i).trans hi⟩
      · exact ⟨Fin.natAdd m i, (vr i).trans hi⟩
  · classical
    ext e
    simp only [walkEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, he⟩
      revert he
      refine Fin.addCases ?_ ?_ i
      · intro j he
        left
        refine ⟨j, ?_⟩
        apply Eq.trans _ he
        apply Subtype.ext
        simp only [edgeOfAdjacent]
        change s(p.vertices j.castSucc, p.vertices j.succ) =
          s(v (Fin.castAdd k j).castSucc, v (Fin.castAdd k j).succ)
        have h0 : (Fin.castAdd k j).castSucc = j.castSucc.castLE (by omega) := Fin.ext rfl
        have h1 : (Fin.castAdd k j).succ = j.succ.castLE (by omega) := Fin.ext rfl
        rw [h0, h1, vl, vl]
      · intro j he
        right
        refine ⟨j, ?_⟩
        apply Eq.trans _ he
        apply Subtype.ext
        simp only [edgeOfAdjacent]
        change s(q.vertices j.castSucc, q.vertices j.succ) =
          s(v (Fin.natAdd m j).castSucc, v (Fin.natAdd m j).succ)
        have h0 : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
        have h1 : (Fin.natAdd m j).succ = Fin.natAdd m j.succ := Fin.ext (by simp; omega)
        rw [h0, h1, vr, vr]
    · rintro (⟨j, he⟩ | ⟨j, he⟩)
      · refine ⟨Fin.castAdd k j, ?_⟩
        apply Eq.trans _ he
        apply Subtype.ext
        simp only [edgeOfAdjacent]
        change s(v (Fin.castAdd k j).castSucc, v (Fin.castAdd k j).succ) =
          s(p.vertices j.castSucc, p.vertices j.succ)
        have h0 : (Fin.castAdd k j).castSucc = j.castSucc.castLE (by omega) := Fin.ext rfl
        have h1 : (Fin.castAdd k j).succ = j.succ.castLE (by omega) := Fin.ext rfl
        rw [h0, h1, vl, vl]
      · refine ⟨Fin.natAdd m j, ?_⟩
        apply Eq.trans _ he
        apply Subtype.ext
        simp only [edgeOfAdjacent]
        change s(v (Fin.natAdd m j).castSucc, v (Fin.natAdd m j).succ) =
          s(q.vertices j.castSucc, q.vertices j.succ)
        have h0 : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
        have h1 : (Fin.natAdd m j).succ = Fin.natAdd m j.succ := Fin.ext (by simp; omega)
        rw [h0, h1, vr, vr]


theorem uniformSupply_ordered_concat {ω : Environment} {s t : Vertex} {m k : ℕ}
    (P : SAW s m) (Q : SAW t k)
    (hP : isOpenWalk ω P) (hQ : isOpenWalk ω Q)
    (hfinish : P.vertices (Fin.last m) = t)
    (hinter : endpointWalkTrace P ∩ endpointWalkTrace Q ⊆ {endpointVertexPoint t}) :
    ∃ R : SAW s (m+k), isOpenWalk ω R ∧
      R.vertices (Fin.last _) = Q.vertices (Fin.last _) ∧
      endpointWalkTrace R = endpointWalkTrace P ∪ endpointWalkTrace Q ∧
      (∀ i : Fin (m+1), R.vertices (i.castLE (by omega)) = P.vertices i) ∧
      (∀ i : Fin (k+1), R.vertices (Fin.natAdd m i) = Q.vertices i) := by
  have hV (r : Vertex) : r ∈ range P.vertices ∩ range Q.vertices → r = t := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have hpa : endpointVertexPoint r ∈ endpointWalkTrace P :=
      Or.inl ⟨a,by omega,by have := a.isLt; omega,congrArg endpointVertexPoint ha.symm⟩
    have hpb : endpointVertexPoint r ∈ endpointWalkTrace Q :=
      Or.inl ⟨b,by omega,by have := b.isLt; omega,congrArg endpointVertexPoint hb.symm⟩
    have h : endpointVertexPoint r = endpointVertexPoint t := hinter ⟨hpa,hpb⟩
    have h₁ : (r.1:ℝ) = t.1 := congrArg Prod.fst h
    have h₂ : (r.2:ℝ) = t.2 := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have hV' : range P.vertices ∩ range Q.vertices = {P.vertices (Fin.last m)} := by
    rw [hfinish]
    ext r
    exact ⟨hV r,fun h => by have h' : r = t := h; subst r; exact ⟨⟨_,hfinish⟩,⟨0,Q.start⟩⟩⟩
  obtain ⟨R,hr,hRV,hRE,hl,ht⟩ := endpoint_saw_concat_order P Q hfinish hV'
  refine ⟨R,?_,hr,?_,hl,ht⟩
  · intro e he
    rw [hRE] at he
    exact (Finset.mem_union.mp he).elim (hP e) (hQ e)
  · rw [uniformSupply_trace_eq_physical_support R,uniformSupply_trace_eq_physical_support P,
      uniformSupply_trace_eq_physical_support Q,hRV,hRE]
    ext p
    simp only [image_union,mem_union,mem_iUnion,Finset.mem_union,exists_prop]
    aesop

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_ordered_concat
