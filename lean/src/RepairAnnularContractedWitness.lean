import RepairAnnularContractedPrescribed

open Set
namespace Q23.Repair
open CombingSwitch AnnularSlit
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {n : ℕ}
variable (R : RailedAnnulus A (2*n+2) (2*n+2))

/-- Retain the actual quotient chart in the result, so the certified
cyclic order can be checked against the projected original rows and
original contact vertices, not only against an existential label order. -/
theorem RailedAnnulus.contracted_prescribed_linkage_with_chart :
    ∃ (X : GridContactCollapse R) (e : Fin (2*n+2) ≃ Fin (2*n+2))
      (C : AnnularPointGrid X.graph n),
      Nonempty (AnnularGridCoordinates C) ∧
      (∀ r, (C.row r).vertexSet = X.projVertex '' (R.circle r).cycle.vertexSet) ∧
      (∀ r, X.origEdge '' (C.row r).edgeSet = (R.circle r).cycle.edgeSet ∩ X.edgeSet) ∧
      (∀ r t, C.point r t = X.contactVertex r (e t)) ∧
      ∀ (x y : Fin (n+1) ↪ Fin (2*n+2)),
        StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (x 0) (x i.succ)) →
        StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (y 0) (y i.succ)) →
        ∃ P : Fin (n+1) → GraphPath G,
          (∀ i, (P i).start = (R.rail (e (x i))).start ∧
            (P i).finish = (R.rail (e (y i))).finish ∧
            (P i).edgeSet ⊆ GridContactCollapse.strictOriginalEdges R) ∧
          (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  obtain ⟨X⟩ := R.gridContactCollapse_exists
  obtain ⟨B,J,P,hJ,hP,hB⟩ := X.exists_quotient_band (by omega)
  have H : AnnularPointContact B := ⟨fun r t => by rw [hB r t]; exact subsingleton_singleton⟩
  obtain ⟨e,C,hC,hCV,hCE,hCR,hCP,hLink⟩ := actual_point_contact_prescribed_linkage H
  have hVertex (r : Fin (2*n+2)) :
      (C.row r).vertexSet = X.projVertex '' (R.circle r).cycle.vertexSet := by
    rw [hCV,hJ,(J r).vertices]
  have hEdge (r : Fin (2*n+2)) :
      X.origEdge '' (C.row r).edgeSet = (R.circle r).cycle.edgeSet ∩ X.edgeSet := by
    rw [hCE,hJ,(J r).edges]
  have hPoint (r t : Fin (2*n+2)) : C.point r t = X.contactVertex r (e t) := by
    have hw : C.point r t ∈ ((B.circle r).cycle).vertexSet ∩ (B.rail (e t)).vertexSet := by
      constructor
      · rw [← hCV]
        exact C.point_row r t
      · rw [← hCR t]
        exact C.point_rail r t
    rw [hJ,hP,X.quotient_contact_graph (J r) (P (e t))] at hw
    exact Set.mem_singleton_iff.mp hw
  refine ⟨X,e,C,hC,hVertex,hEdge,hPoint,?_⟩
  intro x y hx hy
  obtain ⟨Q,hQ,hd⟩ := hLink x y hx hy
  let u := fun i => (R.rail (e (x i))).start
  let v := fun i => (R.rail (e (y i))).finish
  have hu (i : Fin (n+1)) : u i ∈ (X.expansion.branchPath (Q i).start).vertexSet := by
    change u i ∈ (X.branch (Q i).start).vertexSet
    apply (X.branch_mem_iff _ _).mpr
    rw [(hQ i).1,hP,(P _).starts]
  have hv (i : Fin (n+1)) : v i ∈ (X.expansion.branchPath (Q i).finish).vertexSet := by
    change v i ∈ (X.branch (Q i).finish).vertexSet
    apply (X.branch_mem_iff _ _).mpr
    rw [(hQ i).2.1,hP,(P _).finishes]
  obtain ⟨L,hL,hLd⟩ := X.expansion.simple_path_family_lift Q u v hu hv hd
  refine ⟨L,fun i => ⟨(hL i).1,(hL i).2.1,?_⟩,hLd⟩
  intro f hf
  rcases (hL i).2.2 hf with h | h
  · obtain ⟨z,hz⟩ := mem_iUnion.mp h
    obtain ⟨_,hz⟩ := mem_iUnion.mp hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp (X.branch_edges z hz)
    exact Or.inr (mem_iUnion.mpr ⟨x.2,(R.gridContact x).arc.edge_subset hx⟩)
  · obtain ⟨e,he⟩ := mem_iUnion.mp h
    obtain ⟨_,i,rfl⟩ := mem_iUnion.mp he
    exact (X.origEdge_kept e).2.2

#print axioms RailedAnnulus.contracted_prescribed_linkage_with_chart
end
end Q23.Repair
