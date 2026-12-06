import RepairUniformSupplyRailIntersections

open Set
namespace Q23.Repair

private theorem rail_point_injective : Function.Injective endpointVertexPoint := by
  intro a b h
  have h₁ : (a.1:ℝ) = b.1 := congrArg Prod.fst h
  have h₂ : (a.2:ℝ) = b.2 := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

private theorem rail_vertex_in_trace {s : Vertex} {n : ℕ} (P : SAW s n) {v : Vertex}
    (hv : v ∈ range P.vertices) : endpointVertexPoint v ∈ endpointWalkTrace P := by
  obtain ⟨i,rfl⟩ := hv
  exact Or.inl ⟨i,by omega,by have := i.isLt; omega,rfl⟩

private theorem rail_concat {ω : Environment} {s t : Vertex} {m k : ℕ}
    (P : SAW s m) (Q : SAW t k)
    (hP : isOpenWalk ω P) (hQ : isOpenWalk ω Q)
    (hfinish : P.vertices (Fin.last m) = t)
    (hinter : endpointWalkTrace P ∩ endpointWalkTrace Q ⊆ {endpointVertexPoint t}) :
    ∃ R : SAW s (m+k), isOpenWalk ω R ∧
      R.vertices (Fin.last _) = Q.vertices (Fin.last _) ∧
      endpointWalkTrace R = endpointWalkTrace P ∪ endpointWalkTrace Q := by
  have hh : range P.vertices ∩ range Q.vertices = {t} := by
    ext p; constructor
    · rintro ⟨hp,hq⟩
      exact rail_point_injective (hinter ⟨rail_vertex_in_trace P hp,rail_vertex_in_trace Q hq⟩)
    · intro hp
      have he : p = t := hp
      subst p
      exact ⟨⟨Fin.last _,hfinish⟩,⟨0,Q.start⟩⟩
  obtain ⟨R,ho,hf,_,ht⟩ := physicalPath_open_concat P Q hP hQ hfinish hh
  exact ⟨R,ho,hf,ht⟩

/-- Actual rail, from the chosen outer port to the chosen inner port, in
one open SAW. All its points are exactly the coherent local/corridor pieces. -/
theorem UniformSupplyLinearPieces.lifted_path {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {n : ℕ} {v : Fin (n+1) → V}
    {F : UniformSupplyLinearPorts v} {T : ∀ w, UniformSupplySiteTree M w}
    (R : UniformSupplyLinearPieces M F T) (hL : 1 ≤ L) (hv : Function.Injective v) :
    ∃ m : ℕ, ∃ P : SAW (M.port (F.inPort 0)) m, isOpenWalk ω P ∧
      P.vertices (Fin.last m) = M.port (F.outPort (Fin.last n)) ∧
      endpointWalkTrace P = (⋃ i, endpointWalkTrace (R.localPath i)) ∪
        ⋃ i, endpointWalkTrace (R.corridorPath i) := by
  have hpref (d : ℕ) (hd : d ≤ n) :
      ∃ m : ℕ, ∃ P : SAW (M.port (F.inPort 0)) m, isOpenWalk ω P ∧
        P.vertices (Fin.last m) = M.port (F.outPort ⟨d,by omega⟩) ∧
        endpointWalkTrace P =
          {p | ∃ i : Fin (n+1), i.val ≤ d ∧ p ∈ endpointWalkTrace (R.localPath i)} ∪
          {p | ∃ i : Fin n, i.val < d ∧ p ∈ endpointWalkTrace (R.corridorPath i)} := by
    induction d with
    | zero =>
      refine ⟨_,R.localPath 0,R.local_open 0,R.local_finish 0,?_⟩
      ext p; constructor
      · intro h; exact Or.inl ⟨0,by simp,h⟩
      · rintro (⟨i,hi,h⟩|⟨i,hi,_⟩)
        · have he : i = 0 := Fin.ext (by change i.val = 0; omega)
          rwa [he] at h
        · omega
    | succ d ih =>
      obtain ⟨m,P,hP,hF,hTrace⟩ := ih (by omega)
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
      obtain ⟨P',hP',hF',hTrace'⟩ := rail_concat P W hP (R.corridor_open j) hF' hInt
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
      obtain ⟨P'',ho,hf,ht⟩ := rail_concat P' (R.localPath j.succ) hP'
        (R.local_open j.succ) hEnd hI
      refine ⟨_,P'',ho,hf.trans (R.local_finish j.succ),?_⟩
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
  obtain ⟨m,P,ho,hf,ht⟩ := hpref n le_rfl
  refine ⟨m,P,ho,hf,?_⟩
  rw [ht]
  ext p
  simp [show ∀ i : Fin (n+1), i.val ≤ n from fun i => Nat.le_of_lt_succ i.isLt]

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyLinearPieces.lifted_path
