import RepairCombingCutAnnularNormalization

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
  {a s : ℕ} {S : GraphCycle G}

private theorem annular_cycle_edge_endpoints {G : FiniteMultigraph} (S : GraphCycle G)
    (e : G.Edge) (he : e ∈ S.edgeSet) : G.src e ∈ S.vertexSet ∧ G.dst e ∈ S.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases S.incidence i with h | h
  · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
  · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
private theorem annular_work_boundary_strict (R : RailedAnnulus A a s)
    (i : Fin a) (hi : 0 < i.val ∧ i.val+1 < a) :
    (R.circle i).disk.boundary ⊆ A.openRegion := by
  let o : Fin a := ⟨0,by have := R.circles_at_least_two; omega⟩
  let t : Fin a := ⟨a-1,by have := R.circles_at_least_two; omega⟩
  have hOuter : (R.circle o).disk.openDisk = A.outer.openDisk := by
    rw [← (R.circle o).disk.interior_closedDisk_eq_openDisk,
      ← A.outer.interior_closedDisk_eq_openDisk,R.outer_boundary o rfl]
  have hInner : A.inner.closedDisk ⊆ (R.circle i).disk.openDisk := by
    have h := R.nested i t (by dsimp [t]; omega)
    rwa [R.inner_boundary t (by dsimp [t]; have := R.circles_at_least_two; omega)] at h
  intro p hp
  rw [(R.circle i).disk.boundary_eq_closed_sdiff_open] at hp
  exact ⟨hOuter ▸ R.nested o i hi.1 hp.1, fun h => hp.2 (hInner h)⟩

theorem annular_work_branch_circle (R : RailedAnnulus A a s)
    (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S)
    (j : Fin B.count) (hj : 0 < (B.branch j).length) :
    ∃ i : Fin a, (0 < i.val ∧ i.val+1 < a) ∧
      (B.branch j).vertexSet ⊆ (R.circle i).cycle.vertexSet ∧
      (B.branch j).edgeSet ⊆ (R.circle i).cycle.edgeSet := by
  let P := B.branch j
  let z : Fin P.length := ⟨0,hj⟩
  have hz := (B.edges_on_cycle j (show P.edge z ∈ P.edgeSet from ⟨z,rfl⟩)).2
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨hi,he⟩ := mem_iUnion.mp hi
  have hstart : P.start ∈ (R.circle i).cycle.vertexSet := by
    change P.vertex z.castSucc ∈ _
    have hends := annular_cycle_edge_endpoints (R.circle i).cycle _ he
    rcases P.incidence z with h | h
    · exact h.1 ▸ hends.1
    · exact h.2 ▸ hends.2
  have hE : P.edgeSet ⊆ (R.circle i).cycle.edgeSet :=
    annular_zero_path_stays_on_row R i P hstart (fun _ h => (B.edges_on_cycle j h).2)
  have hV (k : Fin (P.length+1)) : P.vertex k ∈ (R.circle i).cycle.vertexSet := by
    refine Fin.cases hstart (fun q => ?_) k
    have hends := annular_cycle_edge_endpoints (R.circle i).cycle _ (hE ⟨q,rfl⟩)
    rcases P.incidence q with h | h
    · exact h.2 ▸ hends.2
    · exact h.1 ▸ hends.1
  exact ⟨i,hi,fun _ ⟨k,hk⟩ => hk ▸ hV k,hE⟩

theorem annular_work_branch_boundary (R : RailedAnnulus A a s)
    (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S) (j : Fin B.count)
    (hj : 0 < (B.branch j).length) :
    A.drawing.pathImage (B.branch j) ⊆ A.openRegion := by
  obtain ⟨i,hi,hV,hE⟩ := annular_work_branch_circle R B j hj
  refine Subset.trans ?_ (annular_work_boundary_strict R i hi)
  rw [← (R.circle i).image_eq_boundary]
  rintro z (⟨v,hv,rfl⟩|hz)
  · exact Or.inl ⟨v,hV hv,rfl⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp hz
    obtain ⟨he,hz⟩ := mem_iUnion.mp he
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hE he,hz⟩⟩)

/-- A center-free, loop-tolerant quotient map of the plane. The fibers are
exactly the drawn contact runs, not the incidence classes of any loop-erased
graph. The old inner hole and exterior are fixed pointwise. -/
structure AnnularContactFiber {R : RailedAnnulus A a s}
    (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S) where
  map : Plane → Plane
  continuous : Continuous map
  proper : IsProperMap map
  surjective : Function.Surjective map
  fixed : ∀ z ∉ A.openRegion, map z = z
  fiber : ∀ z w, map z = map w ↔ z = w ∨ ∃ i,
    z ∈ A.drawing.pathImage (B.branch i) ∧ w ∈ A.drawing.pathImage (B.branch i)

theorem annular_contact_fiber_exists (R : RailedAnnulus A a s)
    (B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S) :
    Nonempty (AnnularContactFiber B) := by
  classical
  let W (i : Fin B.count) := if 0 < (B.branch i).length then A.openRegion else univ
  let E (i : Fin B.count) := A.drawing.pathImage (B.branch i)
  have hopen : IsOpen A.openRegion := A.outer.openDisk_isOpen.sdiff A.inner.closedDisk_isClosed
  have hlocal (i) : (B.branch i).edgeSet ⊆ A.drawing.localEdges :=
    fun _ he => by
      obtain ⟨k,hk⟩ := mem_iUnion.mp (B.edges_on_cycle i he).2
      obtain ⟨_,hk⟩ := mem_iUnion.mp hk
      exact (R.circle k).edges_local hk
  have hpositive (i) (hi : ¬ (E i).Subsingleton) : 0 < (B.branch i).length := by
    by_contra hz
    apply hi
    rw [show E i = {A.drawing.vertexPoint (B.branch i).start} from
      A.drawing.pathImage_eq_singleton_of_length_zero _ (by omega)]
    exact subsingleton_singleton
  obtain ⟨f,hf,hp,hs,_,hfix,hfib⟩ :=
    exists_collapse_of_finite_arc_charts E W A.openRegionᶜ
      (fun i => A.drawing.pathImage_isClosed _ (hlocal i))
      (fun i => by dsimp [W]; split_ifs <;> first | exact hopen | exact isOpen_univ)
      (fun i => by
        dsimp [W]; split_ifs with hi
        · exact annular_work_branch_boundary R B i hi
        · exact subset_univ _)
      (fun i j hij =>
        (show PathLinkage G from ⟨B.count,B.branch,B.vertex_disjoint⟩).pathImage_disjoint
          A.drawing hij)
      (fun i hi => by dsimp [W]; rw [if_pos (hpositive i hi)]; exact disjoint_compl_right)
      (fun i hi U hU hsub => by
        obtain ⟨k,_,hv,he⟩ := annular_work_branch_circle R B i (hpositive i hi)
        obtain ⟨e,ε,hε,he',ht⟩ := (R.circle k).exists_physical_branch_arc_chart
          (B.branch i) (hpositive i hi) hv he hU hsub
        refine ⟨e,ε,hε,he',?_⟩
        rwa [show -(1+ε) = -1-ε by ring])
  exact ⟨⟨f,hf,hp,hs,hfix,hfib⟩⟩

end Q23.Repair
#print axioms Q23.Repair.annular_contact_fiber_exists
