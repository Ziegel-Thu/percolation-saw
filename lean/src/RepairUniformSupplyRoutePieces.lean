import RepairUniformSupplyCompass
import RepairEndpointII

open Set
namespace Q23.Repair

theorem uniformSupply_trace_eq_physical_support {s : Vertex} {n : ℕ} (P : SAW s n) :
    endpointWalkTrace P = endpointVertexPoint '' range P.vertices ∪
      ⋃ e : Edge, ⋃ _ : e ∈ walkEdges P, endpointEdgeTrace e := by
  classical
  ext z
  constructor
  · rintro (⟨i,_,_,rfl⟩|⟨i,_,_,hi⟩)
    · exact Or.inl ⟨_,mem_range_self i,rfl⟩
    · apply Or.inr
      apply mem_iUnion₂.mpr
      refine ⟨edgeOfAdjacent _ _ (P.adjacent i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
        _,_,rfl,hi⟩
  · rintro (⟨_,⟨i,rfl⟩,rfl⟩|he)
    · exact Or.inl ⟨i,Nat.zero_le _,by have := i.isLt; omega,rfl⟩
    · obtain ⟨e,he, a,b,hab,hz⟩ := mem_iUnion₂.mp he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      refine Or.inr ⟨i,Nat.zero_le _,i.isLt,?_⟩
      rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hz
      · rwa [segment_symm]

/-- Cropping an actual open corridor produces an open SAW with the literal
port endpoints and exactly the previously isolated physical connector trace. -/
theorem UniformSupplyChosenConnector.actual_piece {ω L p dir A B}
    (C : UniformSupplyChosenConnector ω L p dir A B) :
    ∃ P : SAW (C.walk.vertices C.s) (C.t.val-C.s.val),
      P.vertices (Fin.last _) = C.walk.vertices C.t ∧
      isOpenWalk ω P ∧ endpointWalkTrace P = C.trace := by
  let P := uniformSupply_saw_interval C.walk C.s C.t C.st.le
  obtain ⟨ht,_,he,htrace⟩ := uniformSupply_saw_interval_support C.walk C.s C.t C.st.le
  exact ⟨P,ht,fun e h => C.walk_open e (he h),htrace⟩

/-- Orient a physical tree interval from either named port to the other.
Reversing it changes neither its physical bond set nor any geometric point. -/
theorem uniformSupply_actual_tree_piece {ω : Environment} {s : Vertex} {n : ℕ}
    (P : SAW s n) (hP : isOpenWalk ω P) (i j : Fin (n+1)) :
    ∃ m : ℕ, ∃ Q : SAW (P.vertices i) m,
      Q.vertices (Fin.last m) = P.vertices j ∧ isOpenWalk ω Q ∧
      endpointWalkTrace Q = uniformSupply_tree_trace P i j ∧
      (i ≠ j → 0 < m) := by
  by_cases hij : i.val ≤ j.val
  · let Q := uniformSupply_saw_interval P i j hij
    obtain ⟨hfinish,_,he,ht⟩ := uniformSupply_saw_interval_support P i j hij
    refine ⟨j.val-i.val,Q,hfinish,fun e h => hP e (he h),?_,?_⟩
    · rwa [uniformSupply_tree_trace,min_eq_left hij,max_eq_right hij]
    · intro hne
      have h := Fin.val_ne_of_ne hne
      omega
  · have hji : j.val ≤ i.val := by omega
    let R := uniformSupply_saw_interval P j i hji
    obtain ⟨hfinish,_,he,ht⟩ := uniformSupply_saw_interval_support P j i hji
    obtain ⟨Q,hend,hV,hE⟩ := endpoint_ii_reverse R
    have htr : endpointWalkTrace Q = endpointWalkTrace R := by
      rw [uniformSupply_trace_eq_physical_support,uniformSupply_trace_eq_physical_support,hV,hE]
    have hopen : isOpenWalk ω Q := by
      intro e h
      apply hP e
      rw [hE] at h
      exact he h
    change R.vertices (Fin.last _) = P.vertices i at hfinish
    rcases hfinish with hfinish
    let Q' : SAW (P.vertices i) (i.val-j.val) := hfinish ▸ Q
    have hdata :
        Q'.vertices (Fin.last (i.val-j.val)) = P.vertices j ∧
        isOpenWalk ω Q' ∧ endpointWalkTrace Q' = endpointWalkTrace R := by
      generalize P.vertices i = v at hfinish Q' ⊢
      cases hfinish
      exact ⟨hend,hopen,htr⟩
    refine ⟨i.val-j.val,Q',hdata.1,hdata.2.1,?_,by omega⟩
    rw [hdata.2.2, ht, uniformSupply_tree_trace,min_eq_right hji,max_eq_left hji]

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyChosenConnector.actual_piece
#print axioms Q23.Repair.uniformSupply_actual_tree_piece
