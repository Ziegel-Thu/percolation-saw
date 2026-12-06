import RepairUniformSupplyRoutePieces
import RepairEndpointOO

open Set
namespace Q23.Repair

/-- A linear chain of positive-length actual SAWs attached at literal
lattice vertices, with no nonconsecutive component contact. -/
structure UniformSupplyPhysicalPathPieces (ω : Environment) (k : ℕ) where
  joint : Fin (k+1) → Vertex
  steps : Fin k → ℕ
  piece : ∀ i, SAW (joint i.castSucc) (steps i)
  finish : ∀ i, (piece i).vertices (Fin.last _) = joint i.succ
  isOpen : ∀ i, isOpenWalk ω (piece i)
  intersects_only_next : ∀ i j : Fin k, i.val < j.val → ∀ v,
    v ∈ range (piece i).vertices → v ∈ range (piece j).vertices →
    j.val = i.val+1 ∧ v = joint i.succ

theorem physicalPath_open_concat {ω : Environment} {s t : Vertex} {m k : ℕ}
    (P : SAW s m) (Q : SAW t k)
    (hP : isOpenWalk ω P) (hQ : isOpenWalk ω Q)
    (hfinish : P.vertices (Fin.last m) = t)
    (hinter : range P.vertices ∩ range Q.vertices = {t}) :
    ∃ R : SAW s (m+k), isOpenWalk ω R ∧
      R.vertices (Fin.last _) = Q.vertices (Fin.last _) ∧
      range R.vertices = range P.vertices ∪ range Q.vertices ∧
      endpointWalkTrace R = endpointWalkTrace P ∪ endpointWalkTrace Q := by
  classical
  obtain ⟨R,hr,hV,hE⟩ := endpoint_saw_concat P Q hfinish (by rwa [hfinish])
  refine ⟨R,?_,hr,hV,?_⟩
  · intro e he
    rw [hE] at he
    exact (Finset.mem_union.mp he).elim (hP e) (hQ e)
  · rw [uniformSupply_trace_eq_physical_support R, uniformSupply_trace_eq_physical_support P,
      uniformSupply_trace_eq_physical_support Q,hV,hE]
    ext p
    simp only [image_union,mem_union,mem_iUnion,Finset.mem_union,exists_prop]
    aesop

/-- Concatenation keeps all physical vertices and the complete closed trace,
including the join points. -/
theorem UniformSupplyPhysicalPathPieces.exists_open_path {ω : Environment} {k : ℕ}
    (F : UniformSupplyPhysicalPathPieces ω k) (hk : 0 < k) :
    ∃ m : ℕ, ∃ P : SAW (F.joint 0) m, isOpenWalk ω P ∧
      P.vertices (Fin.last m) = F.joint (Fin.last k) ∧
      range P.vertices = (⋃ i, range (F.piece i).vertices) ∧
      endpointWalkTrace P = ⋃ i, endpointWalkTrace (F.piece i) := by
  have hprefix (d : ℕ) (hd : 0 < d) (hdk : d ≤ k) :
      ∃ m : ℕ, ∃ P : SAW (F.joint 0) m, isOpenWalk ω P ∧
        P.vertices (Fin.last m) = F.joint ⟨d,by omega⟩ ∧
        range P.vertices = {v | ∃ i : Fin k, i.val < d ∧ v ∈ range (F.piece i).vertices} ∧
        endpointWalkTrace P =
          {p | ∃ i : Fin k, i.val < d ∧ p ∈ endpointWalkTrace (F.piece i)} := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst d
        let i : Fin k := ⟨0,by omega⟩
        refine ⟨F.steps i,F.piece i,F.isOpen i,F.finish i,?_,?_⟩
        all_goals
          ext z
          constructor
          · intro hz; exact ⟨i,by change 0 < 1; omega,hz⟩
          · rintro ⟨j,hj,hz⟩
            have he : j = i := Fin.ext (by change j.val = 0; omega)
            rwa [he] at hz
      · obtain ⟨m,P,hO,hf,hV,hT⟩ := ih (by omega) (by omega)
        let j : Fin k := ⟨d,by omega⟩
        let Q := F.piece j
        have hj : P.vertices (Fin.last m) = F.joint j.castSucc := hf
        have hi : range P.vertices ∩ range Q.vertices = {F.joint j.castSucc} := by
          ext v
          constructor
          · rintro ⟨h₁,h₂⟩
            rw [hV] at h₁
            obtain ⟨i,hi,hm⟩ := h₁
            obtain ⟨he,hv⟩ := F.intersects_only_next i j hi v hm h₂
            exact hv.trans (congrArg F.joint (Fin.ext he.symm))
          · intro hv
            change v = F.joint j.castSucc at hv
            rw [hv]
            exact ⟨⟨Fin.last m,hj⟩,⟨0,Q.start⟩⟩
        obtain ⟨R,hOR,hfR,hVR,hTR⟩ := physicalPath_open_concat P Q hO (F.isOpen j) hj hi
        refine ⟨_,R,hOR,hfR.trans (F.finish j),?_,?_⟩
        · rw [hVR,hV]
          ext v
          constructor
          · rintro (⟨i,hi,hv⟩|hv)
            · exact ⟨i,by omega,hv⟩
            · exact ⟨j,by change d < d+1; omega,hv⟩
          · rintro ⟨i,hi,hv⟩
            by_cases hd : i.val < d
            · exact Or.inl ⟨i,hd,hv⟩
            · have he : i = j := Fin.ext (by change i.val = d; omega)
              subst i; exact Or.inr hv
        · rw [hTR,hT]
          ext p
          constructor
          · rintro (⟨i,hi,hv⟩|hv)
            · exact ⟨i,by omega,hv⟩
            · exact ⟨j,by change d < d+1; omega,hv⟩
          · rintro ⟨i,hi,hv⟩
            by_cases hd : i.val < d
            · exact Or.inl ⟨i,hd,hv⟩
            · have he : i = j := Fin.ext (by change i.val = d; omega)
              subst i; exact Or.inr hv
  obtain ⟨m,P,ho,hf,hV,hT⟩ := hprefix k hk le_rfl
  refine ⟨m,P,ho,hf,?_,?_⟩
  · rw [hV]
    ext v
    simp [Fin.isLt]
  · rw [hT]
    ext p
    simp [Fin.isLt]

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyPhysicalPathPieces.exists_open_path
