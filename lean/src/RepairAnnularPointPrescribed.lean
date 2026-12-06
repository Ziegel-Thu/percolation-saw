import RepairAnnularCoherentGeometry

open Set
namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph} {n : ℕ} {D : LocalAnnulusEmbedding G}
variable {R : WeakRailedAnnulus D (2*n+2) (2*n+2)} (H : AnnularPointContact R)

/-- On the original point-contact drawing, use the common cyclic order
certified by the actual row and rail chart. Every cyclically listed pair
of boundary endpoint families has the prescribed vertex-disjoint linkage
inside the original strict support. -/
theorem actual_point_contact_prescribed_linkage :
    ∃ (e : Fin (2*n+2) ≃ Fin (2*n+2)) (A : AnnularPointGrid G n),
      Nonempty (AnnularGridCoordinates A) ∧
      (∀ r, (A.row r).vertexSet = (R.circle r).cycle.vertexSet) ∧
      (∀ r, (A.row r).edgeSet = (R.circle r).cycle.edgeSet) ∧
      (∀ t, A.rail t = R.rail (e t)) ∧
      (∀ r t, A.point r t = (R.rail (e t)).vertex (R.pointPositions (e t) r)) ∧
      ∀ (x y : Fin (n+1) ↪ Fin (2*n+2)),
        StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (x 0) (x i.succ)) →
        StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (y 0) (y i.succ)) →
        ∃ P : Fin (n+1) → GraphPath G,
          (∀ i, (P i).start = (R.rail (e (x i))).start ∧
            (P i).finish = (R.rail (e (y i))).finish ∧
            (P i).edgeSet ⊆ (H.toPointGrid).edgeSupport) ∧
          (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  obtain ⟨e,A,⟨C⟩,hV,hE,hR,hP,hS⟩ := actual_point_contact_coherent_grid H
  refine ⟨e,A,⟨C⟩,hV,hE,hR,hP,?_⟩
  intro x y hx hy
  obtain ⟨P,hP,hD⟩ := coherent_grid_prescribed_linkage C x y hx hy
  exact ⟨P,fun i => ⟨(hP i).1.trans (congrArg GraphPath.start (hR (x i))),
    (hP i).2.1.trans (congrArg GraphPath.finish (hR (y i))),
    hS ▸ (hP i).2.2⟩,hD⟩

#print axioms actual_point_contact_prescribed_linkage
end Q23.Repair.AnnularSlit
