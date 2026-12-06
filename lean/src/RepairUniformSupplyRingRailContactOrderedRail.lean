import RepairUniformSupplyRingRailContactOrder

namespace Q23.Repair

open Set

/-- Actual rail, from the chosen outer port to the chosen inner port, in
one open SAW. All its points are exactly the coherent local/corridor pieces. -/
theorem UniformSupplyLinearPieces.lifted_path_ordered {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {n : ℕ} {v : Fin (n+1) → V}
    {F : UniformSupplyLinearPorts v} {T : ∀ w, UniformSupplySiteTree M w}
    (R : UniformSupplyLinearPieces M F T) (hL : 1 ≤ L) (hv : Function.Injective v) :
    ∃ m : ℕ, ∃ P : SAW (M.port (F.inPort 0)) m, isOpenWalk ω P ∧
      P.vertices (Fin.last m) = M.port (F.outPort (Fin.last n)) ∧
      endpointWalkTrace P = (⋃ i, endpointWalkTrace (R.localPath i)) ∪
        (⋃ i, endpointWalkTrace (R.corridorPath i)) ∧
      ∃ A : Fin (n+1) → ℕ,
        (∀ i, A i + R.localLength i ≤ m) ∧
        (∀ i j, i.val < j.val → A i + R.localLength i < A j) ∧
        ∀ i (k : Fin (R.localLength i+1)) (hk : A i+k.val < m+1),
          P.vertices ⟨A i+k.val,hk⟩ = (R.localPath i).vertices k := by
  have hpref (d : ℕ) (hd : d ≤ n) :
      ∃ m : ℕ, ∃ P : SAW (M.port (F.inPort 0)) m, isOpenWalk ω P ∧
        P.vertices (Fin.last m) = M.port (F.outPort ⟨d,by omega⟩) ∧
        endpointWalkTrace P =
          {p | ∃ i : Fin (n+1), i.val ≤ d ∧ p ∈ endpointWalkTrace (R.localPath i)} ∪
          {p | ∃ i : Fin n, i.val < d ∧ p ∈ endpointWalkTrace (R.corridorPath i)} ∧
        ∃ A : Fin (n+1) → ℕ,
          (∀ i, i.val ≤ d → A i + R.localLength i ≤ m) ∧
          (∀ i j, i.val < j.val → j.val ≤ d → A i + R.localLength i < A j) ∧
          ∀ i (k : Fin (R.localLength i+1)) (hk : A i+k.val < m+1), i.val ≤ d →
            P.vertices ⟨A i+k.val,hk⟩ = (R.localPath i).vertices k := by
    induction d with
    | zero =>
      refine ⟨_,R.localPath 0,R.local_open 0,R.local_finish 0,?_,fun _ => 0,?_,?_,?_⟩
      · ext p; constructor
        · intro h; exact Or.inl ⟨0,by simp,h⟩
        · rintro (⟨i,hi,h⟩|⟨i,hi,_⟩)
          · have he : i = 0 := Fin.ext (by change i.val = 0; omega)
            rwa [he] at h
          · omega
      · intro i hi
        have he : i = 0 := Fin.ext (by change i.val = 0; omega)
        subst i
        simp
      · intro i j hij hj; omega
      · intro i k hk hi
        have he : i = 0 := Fin.ext (by change i.val = 0; omega)
        subst i
        congr 1
        exact Fin.ext (by simp)
    | succ d ih =>
      obtain ⟨m,P,hP,hF,hTrace,A,hA,hstrict,hwin⟩ := ih (by omega)
      let j : Fin n := ⟨d,by omega⟩
      let W := R.corridorPath j
      have hF' : P.vertices (Fin.last m) = M.port ((F.step j).edge,!(F.step j).forward) := by
        change P.vertices (Fin.last m) = M.port (F.outPort j.castSucc) at hF
        rwa [F.outPort_castSucc] at hF
      have hInt : endpointWalkTrace P ∩ endpointWalkTrace W ⊆
          {endpointVertexPoint (M.port ((F.step j).edge,!(F.step j).forward))} := by
        intro p hp
        obtain ⟨hprev,hcur⟩ := hp
        rw [hTrace] at hprev
        rcases hprev with ⟨i,hi,h⟩|⟨i,hi,h⟩
        · rcases R.corridor_site_intersection hL hv hcur h with ⟨_,hh⟩|⟨hh,_⟩
          · rw [F.outPort_castSucc] at hh
            exact hh
          · have hv := congrArg Fin.val hh
            change i.val = d+1 at hv
            omega
        · exact (disjoint_left.mp (R.corridor_traces_disjoint hL hv
            (fun he => (Nat.ne_of_lt hi) (congrArg Fin.val he))) h hcur).elim
      obtain ⟨P',hP',hF',hTrace',hPL,hPR⟩ := uniformSupply_ordered_concat P W hP (R.corridor_open j) hF' hInt
      have hEnd : P'.vertices (Fin.last _) = M.port (F.inPort j.succ) := by
        rw [hF', R.corridor_finish, F.inPort_succ]
      have hI : endpointWalkTrace P' ∩ endpointWalkTrace (R.localPath j.succ) ⊆
          {endpointVertexPoint (M.port (F.inPort j.succ))} := by
        intro p hp
        obtain ⟨h₁,h₂⟩ := hp
        rw [hTrace',hTrace] at h₁
        rcases h₁ with (⟨i,hi,h⟩|⟨i,hi,h⟩)|h
        · exact (disjoint_left.mp (R.local_traces_disjoint hL hv
            (fun he => by have he' := congrArg Fin.val he; change i.val = d+1 at he'; omega)) h h₂).elim
        · rcases R.corridor_site_intersection hL hv h h₂ with ⟨he,_⟩|⟨he,_⟩
          · have he' := congrArg Fin.val he
            change d+1 = i.val at he'
            omega
          · have he' := congrArg Fin.val he
            change d+1 = i.val+1 at he'
            omega
        · rcases R.corridor_site_intersection hL hv h h₂ with ⟨he,_⟩|⟨_,he⟩
          · have he' := congrArg Fin.val he
            change d+1 = d at he'
            omega
          · exact he
      obtain ⟨P'',ho,hf,ht,hP'L,hP'R⟩ := uniformSupply_ordered_concat P' (R.localPath j.succ) hP'
        (R.local_open j.succ) hEnd hI
      let A' (i : Fin (n+1)) := if i = j.succ then m+R.corridorLength j else A i
      refine ⟨_,P'',ho,hf.trans (R.local_finish j.succ),?_,A',?_,?_,?_⟩
      ·
        rw [ht,hTrace',hTrace]
        ext p; constructor
        · rintro (((⟨i,hi,h⟩|⟨i,hi,h⟩)|h)|h)
          · exact Or.inl ⟨i,by omega,h⟩
          · exact Or.inr ⟨i,by omega,h⟩
          · exact Or.inr ⟨j,by change d < d+1; omega,h⟩
          · exact Or.inl ⟨j.succ,by change d+1 ≤ d+1; omega,h⟩
        · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
          · by_cases hd : i.val ≤ d
            · exact Or.inl (Or.inl (Or.inl ⟨i,hd,h⟩))
            · have he : i = j.succ := Fin.ext (by change i.val = d+1; omega)
              exact Or.inr (he ▸ h)
          · by_cases hd : i.val < d
            · exact Or.inl (Or.inl (Or.inr ⟨i,hd,h⟩))
            · have he : i = j := Fin.ext (by change i.val = d; omega)
              subst i; exact Or.inl (Or.inr h)
      · intro i hi
        by_cases he : i = j.succ
        · subst i; simp [A']
        · have h : i.val ≤ d := by
            by_contra! hh
            exact he (Fin.ext (by change i.val = d+1; omega))
          dsimp [A']
          rw [if_neg he]
          have := hA i h
          omega
      · intro i l hil hl
        have hj : j.succ.val = d+1 := rfl
        have hi : i.val ≤ d := by omega
        have hin : i ≠ j.succ := fun e => by rw [e,hj] at hi; omega
        change (if i = j.succ then _ else _) + _ < (if l = j.succ then _ else _)
        rw [if_neg hin]
        by_cases he : l = j.succ
        · rw [if_pos he]
          have := hA i hi
          have := R.corridor_positive j
          omega
        · rw [if_neg he]
          apply hstrict _ _ hil
          by_contra! hh
          exact he (Fin.ext (by omega))
      · intro i k hk hi
        by_cases he : i = j.succ
        · subst i
          have he : (⟨A' j.succ+k.val,hk⟩ : Fin (m + R.corridorLength j + R.localLength j.succ + 1)) =
              Fin.natAdd (m+R.corridorLength j) k := Fin.ext (by simp [A'])
          rw [he,hP'R]
        · have his : i.val ≤ d := by
            by_contra! hh
            exact he (Fin.ext (by change i.val = d+1; omega))
          have ho : A i + k.val < m+1 := by
            have := hA i his
            have := k.isLt
            omega
          let e : Fin (m+1) := ⟨A i+k.val,ho⟩
          have hcast : (⟨A' i+k.val,hk⟩ : Fin (m + R.corridorLength j + R.localLength j.succ + 1)) =
              ((e.castLE (by omega) : Fin (m+R.corridorLength j+1))).castLE (by omega) := Fin.ext (by simp [A',he,e])
          rw [hcast,hP'L,hPL]
          exact hwin i k ho his
  obtain ⟨m,P,ho,hf,ht,A,hA,hstrict,hwin⟩ := hpref n le_rfl
  have hb (i : Fin (n+1)) : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  refine ⟨m,P,ho,hf,?_,A,fun i => hA i (hb i),
    fun i j h => hstrict i j h (hb j),fun i k hk => hwin i k hk (hb i)⟩
  rw [ht]
  ext p
  simp [hb]

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyLinearPieces.lifted_path_ordered
