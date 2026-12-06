import RepairAnnularContactImage
import RepairDisjointArcSupport
import RepairZeroReductionArcChart

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s)

noncomputable def RailedAnnulus.gridContact (x : Fin a × Fin s) :
    AnnularPhysicalContact R.toWeakRailedAnnulus x.1 x.2 :=
  Classical.choice (R.toWeakRailedAnnulus.physical_contact_exists x.1 x.2)

noncomputable def RailedAnnulus.gridContactImage (x : Fin a × Fin s) : Set Plane :=
  A.drawing.pathImage (R.gridContact x).arc.path

theorem RailedAnnulus.gridContactImage_exact (x : Fin a × Fin s) :
    R.gridContactImage x =
      A.drawing.pathImage (R.rail x.2) ∩ A.drawing.cycleImage (R.circle x.1).cycle :=
  (R.gridContact x).image_exact

private theorem middle_closed_support (i : Fin a) (hi : 0 < i.val ∧ i.val+1 < a) :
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

theorem RailedAnnulus.nontrivialGridContact_strict (x : Fin a × Fin s)
    (hx : ¬ (R.gridContactImage x).Subsingleton) : R.gridContactImage x ⊆ A.openRegion := by
  have h0 : x.1.val ≠ 0 := by
    intro h
    apply hx
    rw [R.gridContactImage_exact,inter_comm,R.outer_contact_endpoint x.1 x.2 h]
    exact subsingleton_singleton
  have h1 : x.1.val+1 ≠ a := by
    intro h
    apply hx
    rw [R.gridContactImage_exact,inter_comm,R.inner_contact_endpoint x.1 x.2 h]
    exact subsingleton_singleton
  rw [R.gridContactImage_exact,(R.circle x.1).image_eq_boundary]
  exact inter_subset_right.trans (middle_closed_support R x.1 (by have := x.1.isLt; omega))

/-- Collapse exactly all actual nontrivial connected circle/rail contacts
in the original drawn grid. The outside and the hole are fixed; no
auxiliary terminal cycle or center puncture is needed. -/
theorem RailedAnnulus.exists_gridContactCollapse :
    ∃ f : Plane → Plane, Continuous f ∧ IsProperMap f ∧ Function.Surjective f ∧
      (∀ z ∉ A.openRegion, f z = z) ∧
      (∀ z w, f z = f w ↔ z = w ∨ ∃ x : Fin a × Fin s,
        z ∈ R.gridContactImage x ∧ w ∈ R.gridContactImage x) := by
  classical
  let W (x : Fin a × Fin s) := if (R.gridContactImage x).Subsingleton then univ else A.openRegion
  have hopen : IsOpen A.openRegion := A.outer.openDisk_isOpen.sdiff A.inner.closedDisk_isClosed
  have hloc (x : Fin a × Fin s) : (R.gridContact x).arc.path.edgeSet ⊆ A.drawing.localEdges :=
    (R.gridContact x).arc.edge_subset.trans (R.rail_edges_local x.2)
  have hpositive (x : Fin a × Fin s) (hx : ¬ (R.gridContactImage x).Subsingleton) :
      0 < (R.gridContact x).arc.path.length := by
    by_contra! hn
    apply hx
    change (A.drawing.pathImage (R.gridContact x).arc.path).Subsingleton
    rw [A.drawing.pathImage_eq_singleton_of_length_zero _ (by omega)]
    exact subsingleton_singleton
  have pair_d (x y : Fin a × Fin s) (hxy : x ≠ y) :
      Disjoint (R.gridContactImage x) (R.gridContactImage y) := by
    let P := (R.gridContact x).arc.path
    let Q := (R.gridContact y).arc.path
    have h : Disjoint P.vertexSet Q.vertexSet :=
      AnnularPhysicalContact.disjoint _ (R.gridContact x) (R.gridContact y) hxy
    let L : PathLinkage G := ⟨2,fun i => if i = 0 then P else Q, by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa using h
      · simpa using h.symm
      · exact (hij rfl).elim⟩
    change Disjoint (A.drawing.pathImage P) (A.drawing.pathImage Q)
    simpa [L] using L.pathImage_disjoint A.drawing (i := 0) (j := 1)
      (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨f,hf,hp,hs,_,hfix,hfib⟩ :=
    exists_collapse_of_finite_arc_charts R.gridContactImage W A.openRegionᶜ
      (fun x => A.drawing.pathImage_isClosed _ (hloc x))
      (fun x => by dsimp [W]; split_ifs <;> first | exact isOpen_univ | exact hopen)
      (fun x => by
        dsimp [W]; split_ifs with h
        · exact subset_univ _
        · exact R.nontrivialGridContact_strict x h)
      pair_d
      (fun x hx => by dsimp [W]; rw [if_neg hx]; exact disjoint_compl_right)
      (fun x hx U hU hsub => by
        let C := R.gridContact x
        have hV : C.arc.path.vertexSet ⊆ (R.circle x.1).cycle.vertexSet := by
          rw [C.vertices]; exact inter_subset_right
        have hE : C.arc.path.edgeSet ⊆ (R.circle x.1).cycle.edgeSet := by
          rw [C.edges]; exact inter_subset_right
        obtain ⟨e,ε,hε,he',ht⟩ := (R.circle x.1).exists_physical_branch_arc_chart
          C.arc.path (hpositive x hx) hV hE hU hsub
        refine ⟨e,ε,hε,he',?_⟩
        rwa [show -(1+ε) = -1-ε by ring])
  exact ⟨f,hf,hp,hs,hfix,hfib⟩

#print axioms RailedAnnulus.exists_gridContactCollapse
end Q23.Repair
