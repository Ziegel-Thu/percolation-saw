import RepairHarrisUniqueData
import RepairHarrisTailGraph
import RepairHarrisUniqueMergePaths
import RepairHarrisUniqueMergeCover

namespace Q23.RepairPercolation.Harris

/-- Opening finitely many edges preserves every old finite open path. -/
theorem opening_cluster_mono (ω : Environment) (I : Finset Edge) (v : Vertex) :
    openCluster ω v ⊆ openCluster (forceFinite I (fun _ => true) ω) v := by
  apply Relation.ReflTransGen.mono
  intro x y hxy
  rcases hxy with ⟨hadj, hopen⟩
  refine ⟨hadj, ?_⟩
  simp only [forceFinite]
  split_ifs
  · rfl
  · exact hopen

/-- A finite set of lattice roots can be joined by opening a genuinely finite
set of physical edges. No probability or cluster-count assumption is used. -/
theorem opening_connects_finite_roots (ω : Environment) (V : Finset Vertex) :
    ∃ I : Finset Edge, ∀ v ∈ V, ∀ w ∈ V,
      w ∈ openCluster (forceFinite I (fun _ => true) ω) v := by
  exact opening_connects_finite_roots_aux ω V

/-- An infinite component after a finite opening contains an old infinite root
in that SAME new component. The connectivity clause is needed for merging. -/
theorem infinite_old_root_after_opening (ω : Environment) (I : Finset Edge)
    (v : Vertex) (hv : inInfiniteCluster (forceFinite I (fun _ => true) ω) v) :
    ∃ u : Vertex, inInfiniteCluster ω u ∧
      u ∈ openCluster (forceFinite I (fun _ => true) ω) v := by
  exact infinite_old_root_after_opening_aux ω I v hv

/-- Join one actual representative of each of the finitely many old infinite
components. Every new infinite component contains such a representative. -/
theorem finite_opening_unique_of_finite_count (ω : Environment)
    (hfinite : clusterCount ω ≠ ⊤) :
    ∃ I : Finset Edge, UniqueInfinite (forceFinite I (fun _ => true) ω) := by
  classical
  have hfin : (infiniteClusters ω).Finite := Set.encard_ne_top_iff.mp hfinite
  letI : Fintype (infiniteClusters ω) := hfin.fintype
  let root : infiniteClusters ω → Vertex := fun C => Classical.choose C.property
  have hroot (C : infiniteClusters ω) :
      inInfiniteCluster ω (root C) ∧ C.val = openCluster ω (root C) :=
    Classical.choose_spec C.property
  let V : Finset Vertex := Finset.univ.image root
  obtain ⟨I, hI⟩ := opening_connects_finite_roots ω V
  refine ⟨I, ?_⟩
  intro v w hv hw
  obtain ⟨u, hu, hvu⟩ := infinite_old_root_after_opening ω I v hv
  obtain ⟨z, hz, hwz⟩ := infinite_old_root_after_opening ω I w hw
  let Cu : infiniteClusters ω := ⟨openCluster ω u, u, hu, rfl⟩
  let Cz : infiniteClusters ω := ⟨openCluster ω z, z, hz, rfl⟩
  have hru : root Cu ∈ openCluster ω u := by
    change root Cu ∈ Cu.val
    rw [(hroot Cu).2]
    exact Relation.ReflTransGen.refl
  have hrz : root Cz ∈ openCluster ω z := by
    change root Cz ∈ Cz.val
    rw [(hroot Cz).2]
    exact Relation.ReflTransGen.refl
  have hvr : root Cu ∈ openCluster (forceFinite I (fun _ => true) ω) v :=
    hvu.trans (opening_cluster_mono ω I u hru)
  have hwr : root Cz ∈ openCluster (forceFinite I (fun _ => true) ω) w :=
    hwz.trans (opening_cluster_mono ω I z hrz)
  have hrr := hI (root Cu) (Finset.mem_image.mpr ⟨Cu, Finset.mem_univ _, rfl⟩)
    (root Cz) (Finset.mem_image.mpr ⟨Cz, Finset.mem_univ _, rfl⟩)
  have heq := cluster_eq_of_connected (forceFinite I (fun _ => true) ω) hwr
  have hrw : w ∈ openCluster (forceFinite I (fun _ => true) ω) (root Cz) := by
    rw [← heq]
    exact Relation.ReflTransGen.refl
  exact (hvr.trans hrr).trans hrw

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.opening_cluster_mono
#print axioms Q23.RepairPercolation.Harris.finite_opening_unique_of_finite_count
