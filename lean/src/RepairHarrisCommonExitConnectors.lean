import RepairHarrisCommonExitOuterCutSpec

open Set
namespace Q23.RepairPercolation.Harris

theorem ActualExitData.tip_in_infinite_cluster
    {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4} (w : ActualExitData n d ω s) :
    inInfiniteCluster ω w.tip := by
  have h : ∀ k : ℕ, w.ray k ∈ openCluster ω w.tip := by
    intro k
    induction k with
    | zero =>
      rw [w.atTip]
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      exact Relation.ReflTransGen.tail ih (w.tail k).1
  exact (Set.infinite_range_of_injective w.simple).mono (Set.range_subset_iff.mpr h)

/-- A finite connector records every actual open edge, with its
specified endpoints, not only membership in a connected component. -/
theorem openTraceWalk_of_reach {d : Bool} {ω : Environment} {a b : Vertex}
    (h : b ∈ openCluster ω a) :
    ∃ w : OpenTraceWalk d ω, w.vertices 0 = a ∧ w.vertices (Fin.last w.length) = b := by
  change Relation.ReflTransGen (openAdj ω) a b at h
  induction h with
  | refl =>
    exact ⟨⟨0,fun _ => a,fun i => Fin.elim0 i⟩,rfl,rfl⟩
  | @tail b c _ hc ih =>
    obtain ⟨w,hw₀,hw₁⟩ := ih
    let v : Fin (w.length+2) → Vertex := Fin.snoc w.vertices c
    refine ⟨⟨w.length+1,v,?_⟩,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have e₁ : (Fin.last w.length).succ = Fin.last (w.length+1) := rfl
        change openAdj ω (v (Fin.last w.length).castSucc) (v (Fin.last w.length).succ)
        rw [e₁]
        simpa only [v, Fin.snoc_castSucc, Fin.snoc_last, hw₁] using hc
      · have e₁ : j.castSucc.succ = j.succ.castSucc := rfl
        change openAdj ω (v j.castSucc.castSucc) (v j.castSucc.succ)
        rw [e₁]
        simpa only [v,Fin.snoc_castSucc] using w.isOpen j
    · simpa only [v, Fin.snoc_apply_zero] using hw₀
    · simp only [v,Fin.snoc_last]

theorem FourActualExits.open_tip_connectors
    {n : ℕ} {ω : Environment} (w : FourActualExits n ω)
    (hu : UniqueInfinite ω) (hd : UniqueInfinite (dualEnvironment ω)) :
    ∃ (p : OpenTraceWalk false ω) (q : OpenTraceWalk true (dualEnvironment ω)),
      p.vertices 0 = w.west.tip ∧ p.vertices (Fin.last p.length) = w.east.tip ∧
      q.vertices 0 = w.north.tip ∧ q.vertices (Fin.last q.length) = w.south.tip := by
  obtain ⟨p,hp₀,hp₁⟩ := openTraceWalk_of_reach (d := false)
    (hu _ _ w.west.tip_in_infinite_cluster w.east.tip_in_infinite_cluster)
  obtain ⟨q,hq₀,hq₁⟩ := openTraceWalk_of_reach (d := true)
    (hd _ _ w.north.tip_in_infinite_cluster w.south.tip_in_infinite_cluster)
  exact ⟨p,q,hp₀,hp₁,hq₀,hq₁⟩

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.ActualExitData.tip_in_infinite_cluster
#print axioms Q23.RepairPercolation.Harris.openTraceWalk_of_reach
#print axioms Q23.RepairPercolation.Harris.FourActualExits.open_tip_connectors
