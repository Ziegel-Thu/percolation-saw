import RepairPathOps

open Set
namespace Q23.Repair

/-- Positive original-edge intervals forming a partition of a linear path.
Each interval is replaced by one actual path, with the original endpoint
order. The certificate never demands disjointness from interiors that are
being removed by the other replacements. -/
structure LinearReplacementPieces {G : FiniteMultigraph} (B : GraphPath G)
    (I : Type) where
  lo : I → Fin (B.length+1)
  hi : I → Fin (B.length+1)
  path : I → GraphPath G
  increasing : ∀ i, (lo i).val < (hi i).val
  separated : ∀ i j, i ≠ j → (hi i).val ≤ (lo j).val ∨ (hi j).val ≤ (lo i).val
  covers : ∀ t < B.length, ∃ i, (lo i).val ≤ t ∧ t < (hi i).val
  start_eq : ∀ i, (path i).start = B.vertex (lo i)
  finish_eq : ∀ i, (path i).finish = B.vertex (hi i)
  contacts : ∀ i j, i ≠ j →
    (path i).vertexSet ∩ (path j).vertexSet ⊆
      ({(path i).start,(path i).finish} : Set G.Vertex) ∩
        {(path j).start,(path j).finish}
  last_contact : ∀ i, B.finish ∈ (path i).vertexSet →
    B.finish = (path i).finish

private def singleVertexPath {G : FiniteMultigraph} (v : G.Vertex) : GraphPath G where
  length := 0
  vertex := fun _ => v
  edge := Fin.elim0
  vertex_injective := by
    intro a b _
    apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega
  incidence := fun i => i.elim0

/-- Simultaneous exact splice along a finite linear path. Zero gaps are
allowed: when adjacent replaced intervals meet, their paths are joined
at their common endpoint without the creation of any extra path edges. -/
theorem LinearReplacementPieces.assemble {G : FiniteMultigraph} {B : GraphPath G} {I : Type}
    (F : LinearReplacementPieces B I) :
    ∃ P : GraphPath G, P.start = B.start ∧ P.finish = B.finish ∧
      P.vertexSet = {B.finish} ∪ {x | ∃ i, x ∈ (F.path i).vertexSet} ∧
      P.edgeSet = {e | ∃ i, e ∈ (F.path i).edgeSet} := by
  let valid := fun n : ℕ => ∀ i, ¬ ((F.lo i).val < n ∧ n < (F.hi i).val)
  have bound (i : I) : (F.hi i).val ≤ B.length := Nat.le_of_lt_succ (F.hi i).isLt
  have vHi (i : I) : valid (F.hi i).val := by
    intro j h
    by_cases e : j = i
    · subst j
      omega
    · rcases F.separated i j (Ne.symm e) with hh|hh
      · omega
      · have := F.increasing i
        omega
  have main (n : ℕ) (hn : n ≤ B.length) (hvalid : valid n) :
      ∃ P : GraphPath G, P.start = B.vertex ⟨n,by omega⟩ ∧ P.finish = B.finish ∧
        P.vertexSet = {B.finish} ∪ {x | ∃ i, n ≤ (F.lo i).val ∧ x ∈ (F.path i).vertexSet} ∧
        P.edgeSet = {e | ∃ i, n ≤ (F.lo i).val ∧ e ∈ (F.path i).edgeSet} := by
    induction hN : B.length-n using Nat.strong_induction_on generalizing n with
    | h d ih =>
      by_cases hlast : n = B.length
      · let P := singleVertexPath B.finish
        have hno (i : I) : ¬ n ≤ (F.lo i).val := by
          have := F.increasing i
          have := bound i
          omega
        have he : B.vertex ⟨n,by omega⟩ = B.finish :=
          congrArg B.vertex (Fin.ext hlast)
        refine ⟨P,he.symm,rfl,?_,?_⟩
        · ext x
          change (∃ _ : Fin 1, B.finish = x) ↔ x ∈ ({B.finish} : Set G.Vertex) ∪ _
          constructor
          · rintro ⟨_,rfl⟩
            exact Or.inl rfl
          · rintro (h|⟨i,hi,_⟩)
            · exact ⟨0,(mem_singleton_iff.mp h).symm⟩
            · exact (hno i hi).elim
        · ext e
          change (∃ i : Fin 0, ((Fin.elim0 i : G.Edge) = e)) ↔ ∃ i, n ≤ (F.lo i).val ∧ _
          constructor
          · rintro ⟨i,_⟩
            exact Fin.elim0 i
          · rintro ⟨i,hi,_⟩
            exact (hno i hi).elim
      · have hlt : n < B.length := by omega
        obtain ⟨i,hi₀,hi₁⟩ := F.covers n hlt
        have hni : n = (F.lo i).val := by
          by_contra hn
          exact hvalid i ⟨by omega,hi₁⟩
        have hfBound := bound i
        obtain ⟨Q,hQs,hQf,hQV,hQE⟩ :=
          ih (B.length-(F.hi i).val) (by omega) (F.hi i).val hfBound (vHi i) rfl
        have hjoin : (F.path i).finish = Q.start := (F.finish_eq i).trans
          ((congrArg B.vertex (Fin.ext rfl)).trans hQs.symm)
        have hInter : (F.path i).vertexSet ∩ Q.vertexSet = {(F.path i).finish} := by
          apply Subset.antisymm
          · intro x hx
            have hx' := hx.2
            rw [hQV] at hx'
            rcases hx' with hx'|⟨j,hj,hx'⟩
            · obtain rfl := mem_singleton_iff.mp hx'
              exact F.last_contact i hx.1
            · have hij : i ≠ j := by
                intro he
                subst j
                have := F.increasing i
                omega
              have hh := F.contacts i j hij ⟨hx.1,hx'⟩
              rcases hh.1 with hx₀|hx₁
              · have he : x = B.vertex (F.lo i) := hx₀.trans (F.start_eq i)
                have hxJ : (F.lo i).val ≥ (F.lo j).val := by
                  rcases hh.2 with h|h
                  · exact le_of_eq (congrArg Fin.val (B.vertex_injective (he.symm.trans (h.trans (F.start_eq j)))).symm)
                  · have h := congrArg Fin.val (B.vertex_injective (he.symm.trans (h.trans (F.finish_eq j))))
                    have := F.increasing j
                    omega
                have := F.increasing i
                omega
              · exact hx₁
          · rintro x rfl
            exact ⟨⟨Fin.last _,rfl⟩,⟨0,hjoin.symm⟩⟩
        obtain ⟨P,_,hs,hf,hV,hE⟩ := graphPath_concat_exists (F.path i) Q hjoin hInter
        have hsorted (j : I) (hj : n ≤ (F.lo j).val) : i = j ∨ (F.hi i).val ≤ (F.lo j).val := by
          by_cases hij : i = j
          · exact Or.inl hij
          · rcases F.separated i j hij with h|h
            · exact Or.inr h
            · have := F.increasing j
              omega
        refine ⟨P,hs.trans ((F.start_eq i).trans (congrArg B.vertex (Fin.ext hni.symm))),hf.trans hQf,?_,?_⟩
        · rw [hV,hQV]
          ext x
          constructor
          · rintro (h|h|⟨j,hj,h⟩)
            · exact Or.inr ⟨i,hni.le,h⟩
            · exact Or.inl h
            · exact Or.inr ⟨j,hi₁.le.trans hj,h⟩
          · rintro (h|⟨j,hj,h⟩)
            · exact Or.inr (Or.inl h)
            · rcases hsorted j hj with rfl|h'
              · exact Or.inl h
              · exact Or.inr (Or.inr ⟨j,h',h⟩)
        · rw [hE,hQE]
          ext e
          constructor
          · rintro (h|⟨j,hj,h⟩)
            · exact ⟨i,hni.le,h⟩
            · exact ⟨j,hi₁.le.trans hj,h⟩
          · rintro ⟨j,hj,h⟩
            rcases hsorted j hj with rfl|h'
            · exact Or.inl h
            · exact Or.inr ⟨j,h',h⟩
  obtain ⟨P,hs,hf,hv,he⟩ := main 0 (by omega) (fun i hi => by omega)
  refine ⟨P,hs,hf,?_,?_⟩
  · simpa only [Nat.zero_le,true_and] using hv
  · simpa only [Nat.zero_le,true_and] using he

#print axioms LinearReplacementPieces.assemble
end Q23.Repair
