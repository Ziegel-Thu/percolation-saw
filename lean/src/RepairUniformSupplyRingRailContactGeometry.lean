import RepairUniformSupplyRingRailContact
import RepairUniformSupplyCoherentTrees
import RepairUniformSupplyDrawing

open Set
namespace Q23.Repair

private theorem section_le {v : Vertex} {n : ℕ} (P : SAW v n)
    {a b c d : ℕ} (ha : a ≤ c) (hb : d ≤ b) :
    endpointWalkSection P c d ⊆ endpointWalkSection P a b := by
  rintro p (⟨i,h₁,h₂,h₃⟩ | ⟨i,h₁,h₂,h₃⟩)
  · exact Or.inl ⟨i,ha.trans h₁,h₂.trans hb,h₃⟩
  · exact Or.inr ⟨i,ha.trans h₁,h₂.trans_le hb,h₃⟩

/-- If two sections of one actual lattice path share just one admissible
index, their common point is exactly that lattice vertex. -/
theorem uniformSupply_sections_single_contact {v : Vertex} {m : ℕ}
    (P : SAW v m) {a b c d : ℕ} (k : Fin (m+1))
    (hk₀ : max a c = k.val) (hk₁ : min b d = k.val) :
    endpointWalkSection P a b ∩ endpointWalkSection P c d =
      {endpointVertexPoint (P.vertices k)} := by
  have hidx (i j : Fin (m+1)) (hi₀ : a ≤ i.val) (hi₁ : i.val ≤ b)
      (hj₀ : c ≤ j.val) (hj₁ : j.val ≤ d)
      (h : P.vertices i = P.vertices j) : i = k := by
    have he := P.injective h
    subst j
    exact Fin.ext (by omega)
  ext p
  constructor
  · rintro ⟨h₁,h₂⟩
    change p = _
    rcases h₁ with ⟨i,hi₀,hi₁,rfl⟩ | ⟨i,hi₀,hi₁,hi⟩ <;>
      rcases h₂ with ⟨j,hj₀,hj₁,hj⟩ | ⟨j,hj₀,hj₁,hj⟩
    · have hf : Function.Injective endpointVertexPoint := by
        intro u v hh
        have h₁ : (u.1:ℝ) = v.1 := congrArg Prod.fst hh
        have h₂ : (u.2:ℝ) = v.2 := congrArg Prod.snd hh
        exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
      rw [hidx i j hi₀ hi₁ hj₀ hj₁ (hf hj)]
    · rcases lattice_vertex_on_segment_endpoint _ _ _ (P.adjacent j) hj with h | h
      · rw [hidx i j.castSucc hi₀ hi₁ hj₀ hj₁.le h]
      · rw [hidx i j.succ hi₀ hi₁ (by simpa using hj₀.trans (Nat.le_succ _))
          (by simpa using hj₁) h]
    · rw [hj] at hi ⊢
      rcases lattice_vertex_on_segment_endpoint _ _ _ (P.adjacent i) hi with h | h
      · rw [h, hidx i.castSucc j hi₀ hi₁.le hj₀ hj₁ h.symm]
      · rw [h, hidx i.succ j (by simpa using hi₀.trans (Nat.le_succ _))
          (by simpa using hi₁) hj₀ hj₁ h.symm]
    · have hne : i ≠ j := by
        intro he
        subst j
        omega
      have hEdge : edgeOfAdjacent _ _ (P.adjacent i) ≠ edgeOfAdjacent _ _ (P.adjacent j) := by
        intro he
        have he' := congrArg Subtype.val he
        change s(P.vertices i.castSucc, P.vertices i.succ) =
          s(P.vertices j.castSucc, P.vertices j.succ) at he'
        rcases Sym2.eq_iff.mp he' with ⟨h,_⟩ | ⟨h,h'⟩
        · exact hne (Fin.castSucc_injective _ (P.injective h))
        · have q := congrArg Fin.val (P.injective h)
          have r := congrArg Fin.val (P.injective h')
          simp at q r
          omega
      have ⟨ei,ej⟩ := uniformSupply_lattice_segments_meet_at_ends (P.adjacent i)
        (P.adjacent j) hEdge hi hj
      have hai : a ≤ i.succ.val := by simpa using hi₀.trans (Nat.le_succ _)
      have hbi : i.succ.val ≤ b := by simpa using hi₁
      have hcj : c ≤ j.succ.val := by simpa using hj₀.trans (Nat.le_succ _)
      have hdj : j.succ.val ≤ d := by simpa using hj₁
      have hf : Function.Injective latticePoint := by
        intro u v hh
        have h₁ : (u.1:ℝ) = v.1 := congrArg Prod.fst hh
        have h₂ : (u.2:ℝ) = v.2 := congrArg Prod.snd hh
        exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
      change p = latticePoint (P.vertices k)
      rcases ei with ei|ei <;> rcases ej with ej|ej
      · rw [ei, hidx i.castSucc j.castSucc hi₀ hi₁.le hj₀ hj₁.le (hf (ei.symm.trans ej))]
      · rw [ei, hidx i.castSucc j.succ hi₀ hi₁.le hcj hdj (hf (ei.symm.trans ej))]
      · rw [ei, hidx i.succ j.castSucc hai hbi hj₀ hj₁.le (hf (ei.symm.trans ej))]
      · rw [ei, hidx i.succ j.succ hai hbi hcj hdj (hf (ei.symm.trans ej))]
  · intro hp
    change p = _ at hp
    subst p
    exact ⟨Or.inl ⟨k, by omega, by omega, rfl⟩,Or.inl ⟨k, by omega, by omega, rfl⟩⟩

/-- The tee and cross both reduce to a single actual open subwalk, allowing
a singleton when intervals just touch at their common port. -/
theorem UniformSupplySiteTree.overlap_subwalk {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {w : V}
    (T : UniformSupplySiteTree M w) (i j k l : Fin (T.length+1))
    (h : (uniformSupply_tree_trace T.path i j ∩ uniformSupply_tree_trace T.path k l).Nonempty) :
    ∃ a b : Fin (T.length+1), a.val ≤ b.val ∧
      ∃ P : SAW (T.path.vertices a) (b.val-a.val),
        isOpenWalk ω P ∧ endpointWalkTrace P =
          uniformSupply_tree_trace T.path i j ∩ uniformSupply_tree_trace T.path k l := by
  let a := max (min i.val j.val) (min k.val l.val)
  let b := min (max i.val j.val) (max k.val l.val)
  unfold uniformSupply_tree_trace at h ⊢
  obtain ⟨s,hs₁,hs₂,hs₃,hs₄⟩ := uniformSupply_lattice_sections_overlap_index _ _ _ _ _ h
  have hab : a ≤ b := by dsimp [a,b]; omega
  let B : Fin (T.length+1) := ⟨b,by dsimp [b]; have := i.isLt; have := j.isLt; omega⟩
  let A : Fin (T.length+1) := ⟨a,by have := B.isLt; change b < T.length+1 at this; omega⟩
  let P := uniformSupply_saw_interval T.path A B hab
  have hP := uniformSupply_saw_interval_support T.path A B hab
  refine ⟨A,B,hab,P,fun e he => T.isOpen e (hP.2.2.1 he),?_⟩
  rw [hP.2.2.2]
  rcases lt_or_eq_of_le hab with hlt|heq
  · exact (uniformSupply_sections_inter_exact _ _ _ _ _ hlt).symm
  · rw [uniformSupply_sections_single_contact T.path A rfl heq.symm]
    ext p
    constructor
    · rintro (⟨i,hi₁,hi₂,hi₃⟩ | ⟨i,hi₁,hi₂,hi₃⟩)
      · have hh : i = A := Fin.ext (by change i.val = a; change a ≤ i.val at hi₁; change i.val ≤ b at hi₂; omega)
        simpa [hh] using hi₃
      · exfalso
        change a ≤ i.val at hi₁
        change i.val < b at hi₂
        omega
    · rintro (rfl : p = _)
      exact Or.inl ⟨A,le_rfl,hab,rfl⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_sections_single_contact
#print axioms Q23.Repair.UniformSupplySiteTree.overlap_subwalk
