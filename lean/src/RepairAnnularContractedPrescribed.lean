import RepairAnnularQuotientBand
import RepairAnnularPointPrescribed

open Set
namespace Q23.Repair
open CombingSwitch AnnularSlit
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {n : ℕ}
variable (R : RailedAnnulus A (2*n+2) (2*n+2))

/-- The prescribed-linkage proof with actual contraction and lifting:
nontrivial contacts on any intermediate circle are allowed. The two
boundary rails already have endpoint-only contact (`RailedAnnulus`).
The returned enumeration is a common cyclic enumeration certified by
the actual contracted drawings of all the original rows. -/
theorem RailedAnnulus.contracted_prescribed_linkage :
    ∃ e : Fin (2*n+2) ≃ Fin (2*n+2),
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
  obtain ⟨e,C,_,_,_,_,_,hLink⟩ := actual_point_contact_prescribed_linkage H
  refine ⟨e,?_⟩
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
  have h := (hL i).2.2 hf
  rcases h with h | h
  · obtain ⟨z,hz⟩ := mem_iUnion.mp h
    obtain ⟨_,hz⟩ := mem_iUnion.mp hz
    have hz' := X.branch_edges z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz'
    exact Or.inr (mem_iUnion.mpr ⟨x.2,(R.gridContact x).arc.edge_subset hx⟩)
  · obtain ⟨e,he⟩ := mem_iUnion.mp h
    obtain ⟨_,i,rfl⟩ := mem_iUnion.mp he
    exact (X.origEdge_kept e).2.2

#print axioms RailedAnnulus.contracted_prescribed_linkage
end
end Q23.Repair
