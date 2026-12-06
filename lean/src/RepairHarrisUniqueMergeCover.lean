import RepairHarrisUniqueData
import RepairHarrisTailGraph

namespace Q23.RepairPercolation.Harris

/-- Finite-path induction keeps the old-component seed connected to the new
root. This strengthens the unrestricted finite-change cover used for tailness. -/
theorem opening_cluster_connected_old_cover (ω : Environment) (I : Finset Edge)
    (v w : Vertex)
    (hw : w ∈ openCluster (forceFinite I (fun _ => true) ω) v) :
    ∃ u ∈ Tail.seedVertices I v,
      u ∈ openCluster (forceFinite I (fun _ => true) ω) v ∧ w ∈ openCluster ω u := by
  classical
  change Relation.ReflTransGen (openAdj (forceFinite I (fun _ => true) ω)) v w at hw
  induction hw with
  | refl =>
    exact ⟨v, by simp [Tail.seedVertices], .refl, .refl⟩
  | @tail y z hpath hstep ih =>
    obtain ⟨u, hu, hroot, hold⟩ := ih
    obtain ⟨hadj, hopen⟩ := hstep
    let e := edgeOfAdjacent y z hadj
    by_cases he : e ∈ I
    · have hz : z ∈ Tail.seedVertices I v := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        refine ⟨e, he, ?_⟩
        apply Sym2.mem_toFinset.mpr
        exact Sym2.mem_mk_right _ _
      exact ⟨z, hz, hpath.tail ⟨hadj, hopen⟩, .refl⟩
    · have hz : openAdj ω y z := by
        refine ⟨hadj, ?_⟩
        have he' : edgeOfAdjacent y z hadj ∉ I := he
        simpa only [forceFinite, if_neg he'] using hopen
      exact ⟨u, hu, hroot, hold.tail hz⟩

/-- A finite union of finite old components cannot contain a new infinite
component. Only seeds connected to that particular new root are counted. -/
theorem infinite_old_root_after_opening_aux (ω : Environment) (I : Finset Edge)
    (v : Vertex) (hv : inInfiniteCluster (forceFinite I (fun _ => true) ω) v) :
    ∃ u : Vertex, inInfiniteCluster ω u ∧
      u ∈ openCluster (forceFinite I (fun _ => true) ω) v := by
  classical
  by_contra hn
  push Not at hn
  let F : Finset Vertex := (Tail.seedVertices I v).filter
    (fun u => u ∈ openCluster (forceFinite I (fun _ => true) ω) v)
  have hfinite : ∀ u ∈ F, (openCluster ω u).Finite := by
    intro u hu
    apply Set.not_infinite.mp
    intro hi
    exact hn u hi (Finset.mem_filter.mp hu).2
  have hcoverFinite : (⋃ u ∈ F, openCluster ω u).Finite := F.finite_toSet.biUnion hfinite
  apply hv.not_finite (hcoverFinite.subset ?_)
  intro w hw
  obtain ⟨u, hu, hroot, hold⟩ := opening_cluster_connected_old_cover ω I v w hw
  exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
    ⟨Finset.mem_filter.mpr ⟨hu, hroot⟩, hold⟩⟩

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.opening_cluster_connected_old_cover
#print axioms Q23.RepairPercolation.Harris.infinite_old_root_after_opening_aux
