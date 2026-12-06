import RepairUniformSupplyRingRailContactWindow
import RepairUniformSupplyRailTrim

open Set
namespace Q23.Repair

private theorem section_subset {v : Vertex} {n : ℕ} (P : SAW v n)
    {a b c d : ℕ} (ha : a ≤ c) (hb : d ≤ b) :
    endpointWalkSection P c d ⊆ endpointWalkSection P a b := by
  rintro p (⟨i,h₁,h₂,h₃⟩ | ⟨i,h₁,h₂,h₃⟩)
  · exact Or.inl ⟨i,ha.trans h₁,h₂.trans hb,h₃⟩
  · exact Or.inr ⟨i,ha.trans h₁,h₂.trans_le hb,h₃⟩

/-- Chronological mesh contacts on a single physical rail. Trimming at the
last outer and first inner vertices preserves all of each intermediate
intersection, not just one selected lattice point. -/
theorem uniformSupply_trim_preserving_contacts {ω : Environment} {s : Vertex} {n m : ℕ}
    (P : SAW s n) (ho : isOpenWalk ω P)
    (C : Fin (m+2) → EndpointLatticeCircle)
    (hnest : (C (Fin.last (m+1))).disk.closedDisk ⊆ (C 0).disk.openDisk)
    (L U : Fin (m+2) → ℕ)
    (hsep : ∀ i j, i < j → U i < L j)
    (hcontact : ∀ i, ∃ d : ℕ, ∃ z : Vertex, ∃ W : SAW z d, isOpenWalk ω W ∧
      endpointWalkTrace W = endpointWalkTrace P ∩ (C i).disk.boundary)
    (hwin : ∀ i, endpointWalkTrace P ∩ (C i).disk.boundary ⊆ endpointWalkSection P (L i) (U i)) :
    ∃ a b : Fin (n+1), a.val < b.val ∧
      ∃ Q : SAW (P.vertices a) (b.val-a.val), isOpenWalk ω Q ∧
        Q.vertices (Fin.last _) = P.vertices b ∧
        endpointWalkTrace Q = endpointWalkSection P a.val b.val ∧
        endpointWalkTrace Q ⊆ closedAnnulus (C 0).disk (C (Fin.last (m+1))).disk ∧
        endpointWalkTrace Q ∩ (C 0).disk.boundary = {endpointVertexPoint (P.vertices a)} ∧
        endpointWalkTrace Q ∩ (C (Fin.last (m+1))).disk.boundary = {endpointVertexPoint (P.vertices b)} ∧
        (∀ i : Fin (m+2), 0 < i.val → i.val < m+1 →
          endpointWalkTrace Q ∩ (C i).disk.boundary = endpointWalkTrace P ∩ (C i).disk.boundary) ∧
        endpointWalkTrace Q ⊆ endpointWalkTrace P ∧
        (∀ i, IsConnected (endpointWalkTrace Q ∩ (C i).disk.boundary)) ∧
        ∃ f : Fin (m+2) → Fin (b.val-a.val+1), StrictMono f ∧
          ∀ i, endpointVertexPoint (Q.vertices (f i)) ∈ (C i).disk.boundary := by
  classical
  have hbnd (i : Fin (m+2)) :
      ∃ k : Fin (n+1), endpointVertexPoint (P.vertices k) ∈ (C i).disk.boundary := by
    obtain ⟨d,z,W,_,hW⟩ := hcontact i
    have hz : endpointVertexPoint z ∈ endpointWalkTrace W :=
      Or.inl ⟨0,Nat.zero_le _,by simp,(congrArg endpointVertexPoint W.start).symm⟩
    rw [hW] at hz
    obtain ⟨k,hk⟩ := uniformSupply_vertex_exists_on_trace P hz.1
    exact ⟨k,hk.symm ▸ hz.2⟩
  have index_bounds (i : Fin (m+2)) (k : Fin (n+1))
      (hk : endpointVertexPoint (P.vertices k) ∈ (C i).disk.boundary) :
      L i ≤ k.val ∧ k.val ≤ U i :=
    (uniformSupply_vertex_mem_section_iff P k _ _).mp
      (hwin i ⟨Or.inl ⟨k,Nat.zero_le _, Nat.le_of_lt_succ k.isLt,rfl⟩,hk⟩)
  have order (i j : Fin (m+2)) (hij : i < j) (k l : Fin (n+1))
      (hk : endpointVertexPoint (P.vertices k) ∈ (C i).disk.boundary)
      (hl : endpointVertexPoint (P.vertices l) ∈ (C j).disk.boundary) : k.val < l.val :=
    (index_bounds i k hk).2.trans_lt ((hsep i j hij).trans_le (index_bounds j l hl).1)
  let I := Fin.last (m+1)
  have hzeroI : (0 : Fin (m+2)) < I := by change 0 < m+1; omega
  obtain ⟨a,b,hab,Q,hQ,hEnd,hT,hIndex,hAnn,hO,hI⟩ :=
    uniformSupply_trim_ordered_rail_indexed P ho (C 0) (C I) hnest (hbnd 0) (hbnd I) (order 0 I hzeroI)
  have ha : endpointVertexPoint (P.vertices a) ∈ (C 0).disk.boundary := by
    have h := mem_singleton (endpointVertexPoint (P.vertices a))
    rw [← hO] at h
    exact h.2
  have hb : endpointVertexPoint (P.vertices b) ∈ (C I).disk.boundary := by
    have h := mem_singleton (endpointVertexPoint (P.vertices b))
    rw [← hI] at h
    exact h.2
  have hMid (i : Fin (m+2)) (hi₀ : 0 < i.val) (hi₁ : i.val < m+1) :
      endpointWalkTrace Q ∩ (C i).disk.boundary = endpointWalkTrace P ∩ (C i).disk.boundary := by
    have aL := (index_bounds 0 a ha).2.trans (hsep 0 i hi₀).le
    have bU := (hsep i I hi₁).le.trans (index_bounds I b hb).1
    have bN := Nat.le_of_lt_succ b.isLt
    rw [hT]
    apply Subset.antisymm
    · rintro p ⟨hp,hq⟩
      exact ⟨section_subset _ (Nat.zero_le _) bN hp,hq⟩
    · intro p hp
      exact ⟨section_subset _ aL bU (hwin i hp),hp.2⟩
  have hConnected (i : Fin (m+2)) : IsConnected (endpointWalkTrace Q ∩ (C i).disk.boundary) := by
    by_cases hi₀ : i = 0
    · subst i; rw [hO]; exact isConnected_singleton
    by_cases hi₁ : i = I
    · subst i; rw [hI]; exact isConnected_singleton
    have hi₀' : 0 < i.val :=
      Nat.pos_of_ne_zero (fun hh => hi₀ (Fin.ext hh))
    have hi₁' : i.val < m+1 := by
      have he := i.isLt
      by_contra! hh
      exact hi₁ (Fin.ext (by change i.val = m+1; omega))
    obtain ⟨d,z,W,_,hW⟩ := hcontact i
    rw [hMid i hi₀' hi₁', ← hW]
    exact (uniformSupply_trace_pathConnected W).isConnected
  have hExists (i : Fin (m+2)) :
      ∃ k : Fin (b.val-a.val+1), endpointVertexPoint (Q.vertices k) ∈ (C i).disk.boundary := by
    by_cases hi₀ : i = 0
    · subst i
      exact ⟨0,by rw [Q.start]; exact ha⟩
    by_cases hi₁ : i = I
    · subst i
      exact ⟨Fin.last _,by rw [hEnd]; exact hb⟩
    have hi₀' : 0 < i.val := Nat.pos_of_ne_zero (fun hh => hi₀ (Fin.ext hh))
    have hi₁' : i.val < m+1 := by
      have he := i.isLt
      by_contra! hh
      exact hi₁ (Fin.ext (by change i.val = m+1; omega))
    obtain ⟨k,hk⟩ := hbnd i
    have hkm : endpointVertexPoint (P.vertices k) ∈ endpointWalkTrace Q ∩ (C i).disk.boundary := by
      rw [hMid i hi₀' hi₁']
      exact ⟨Or.inl ⟨k,Nat.zero_le _,Nat.le_of_lt_succ k.isLt,rfl⟩,hk⟩
    obtain ⟨l,hl⟩ := uniformSupply_vertex_exists_on_trace Q hkm.1
    exact ⟨l,hl.symm ▸ hkm.2⟩
  choose f hf using hExists
  refine ⟨a,b,hab,Q,hQ,hEnd,hT,hAnn,hO,hI,hMid,?_,hConnected,f,?_,hf⟩
  · rw [hT]
    exact section_subset P (Nat.zero_le _) (Nat.le_of_lt_succ b.isLt)
  intro i j hij
  obtain ⟨k,hk',hk⟩ := hIndex (f i)
  obtain ⟨l,hl',hl⟩ := hIndex (f j)
  have h := order i j hij k l (hk ▸ hf i) (hl ▸ hf j)
  change (f i).val < (f j).val
  omega

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_trim_preserving_contacts
