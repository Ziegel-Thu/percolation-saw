import RepairPositiveRiverClippedRows

open Set
namespace Q23.Repair

/-- The actual full tail after the first contact (and all of the contact
arc itself) stays in the closed disk of an intermediate physical row. -/
theorem AnnularPhysicalContact.tail_in_closed_disk {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} {R : WeakRailedAnnulus A a s}
    {d : Fin a} {j : Fin s} (X : AnnularPhysicalContact R d j) (hd : d.val+1 < a) :
    (∀ k : Fin ((R.rail j).length+1), X.lo.val ≤ k.val →
      A.drawing.vertexPoint ((R.rail j).vertex k) ∈ (R.circle d).disk.closedDisk) ∧
    (∀ (k : Fin (R.rail j).length) (hlocal : (R.rail j).edge k ∈ A.drawing.localEdges),
      X.lo.val ≤ k.val → range (A.drawing.edgeArc ((R.rail j).edge k) hlocal) ⊆
        (R.circle d).disk.closedDisk) := by
  let P := R.rail j
  let D := R.circle d
  let z : Fin a := ⟨a-1,by omega⟩
  have hz : d.val < z.val := by dsimp [z]; omega
  have hf : A.drawing.vertexPoint P.finish ∈ D.disk.openDisk := by
    have h := R.finish_on_inner j
    rw [A.inner.boundary_eq_closed_sdiff_open] at h
    exact R.nested d z hz ((R.inner_boundary z (by dsimp [z]; omega)).symm ▸ h.1)
  have hmax (k : Fin (P.length+1)) (hk : P.vertex k ∈ D.cycle.vertexSet) : k.val ≤ X.hi.val := by
    have hh : P.vertex k ∈ X.arc.path.vertexSet := X.vertices.symm ▸ ⟨⟨k,rfl⟩,hk⟩
    rw [X.arc.vertices] at hh
    obtain ⟨i,_,hi,he⟩ := hh
    exact P.vertex_injective he ▸ hi
  have hin (k : Fin (P.length+1)) (hk : X.hi.val < k.val) :
      A.drawing.vertexPoint (P.vertex k) ∈ D.disk.openDisk := by
    exact (D.circle_inside_iff_path_interval P k (Fin.last P.length)
      (fun t ht _ huv => (Nat.not_le_of_lt (hk.trans_le ht)) (hmax t huv))
      (fun t _ _ => R.rail_edges_local j ⟨t,rfl⟩) (Fin.last P.length)
      (Nat.le_of_lt_succ k.isLt) le_rfl).mpr hf
  constructor
  · intro k hk
    by_cases h : k.val ≤ X.hi.val
    · have hm : P.vertex k ∈ X.arc.path.vertexSet := X.arc.vertices.symm ▸ ⟨k,hk,h,rfl⟩
      have hh := D.mem_boundary_iff_vertex _ |>.mpr ((X.vertices ▸ hm).2)
      rw [D.disk.boundary_eq_closed_sdiff_open] at hh
      exact hh.1
    · exact combing_openDisk_subset_closedDisk _ (hin k (by omega))
  · intro k hl hk
    by_cases h : k.val < X.hi.val
    · have hm : P.edge k ∈ X.arc.path.edgeSet := X.arc.edges.symm ▸ ⟨k,hk,h,rfl⟩
      have hh : P.edge k ∈ D.cycle.edgeSet := (X.edges ▸ hm).2
      intro x hx
      have hb : x ∈ A.drawing.cycleImage D.cycle :=
        Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hh,mem_iUnion.mpr ⟨hl,hx⟩⟩⟩)
      rw [D.image_eq_boundary,D.disk.boundary_eq_closed_sdiff_open] at hb
      exact hb.1
    · have h1 : X.hi.val < k.succ.val := by change X.hi.val < k.val+1; omega
      have hi : G.IncidentAt (P.edge k) (P.vertex k.succ) :=
        (P.incidence k).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
      exact fun x hx => D.edgeImage_subset_closed_of_incident_inside _ hl hi (hin k.succ h1)
        (mem_iUnion.mpr ⟨hl,hx⟩)

/-- A real clipped rail ending at the exact inner rim still covers the whole
open middle trace of its old rail; no gap is lost at a nontrivial contact. -/
theorem PositiveRiverClippedRail.trace_to_inner_rim {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} {R : RailedAnnulus A a s}
    {c d : Fin a} {j : Fin s} (X : PositiveRiverClippedRail R j c d)
    (m : Fin a) (hc : c.val < m.val) (hd : d.val+1 < a) :
    A.drawing.pathImage X.P ∩ openAnnulus (R.circle m).disk (R.circle d).disk =
      A.drawing.pathImage (R.rail j) ∩ openAnnulus (R.circle m).disk (R.circle d).disk := by
  obtain ⟨Y⟩ := R.toWeakRailedAnnulus.physical_contact_exists d j
  have hh : X.hi = Y.lo := by
    apply Fin.ext
    apply le_antisymm (X.hi_first Y.lo Y.lo_row)
    have hm : (R.rail j).vertex X.hi ∈ Y.arc.path.vertexSet :=
      Y.vertices.symm ▸ ⟨⟨X.hi,rfl⟩,X.hi_to_d⟩
    rw [Y.arc.vertices] at hm
    obtain ⟨k,hk,_,he⟩ := hm
    exact (R.rail j).vertex_injective he ▸ hk
  have ht := Y.tail_in_closed_disk hd
  have hpre := R.toWeakRailedAnnulus.prefix_before_circle c m hc j X.lo X.lo_to_c
  apply subset_antisymm
  · intro p hp
    rcases hp with ⟨(⟨v,hv,rfl⟩|hp),hm⟩
    · rw [X.vertices] at hv
      obtain ⟨k,_,_,rfl⟩ := hv
      exact ⟨Or.inl ⟨_,⟨k,rfl⟩,rfl⟩,hm⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hp
      obtain ⟨he,hp⟩ := mem_iUnion.mp he
      rw [X.edges] at he
      obtain ⟨k,_,_,rfl⟩ := he
      exact ⟨Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨⟨k,rfl⟩,hp⟩⟩),hm⟩
  · rintro p ⟨(⟨v,⟨k,rfl⟩,rfl⟩|hp),hm⟩
    · have h1 : X.lo.val ≤ k.val := by
        by_contra! h
        exact hpre.1 k h.le (combing_openDisk_subset_closedDisk _ hm.1)
      have h2 : k.val ≤ X.hi.val := by
        by_contra! h
        exact hm.2 (ht.1 k (hh ▸ h.le))
      exact ⟨Or.inl ⟨_,X.vertices.symm ▸ ⟨k,h1,h2,rfl⟩,rfl⟩,hm⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hp
      obtain ⟨⟨k,rfl⟩,hp⟩ := mem_iUnion.mp he
      obtain ⟨hl,t,rfl⟩ := mem_iUnion.mp hp
      have h1 : X.lo.val ≤ k.val := by
        by_contra! h
        exact hpre.2 k hl h ⟨t,rfl⟩ (combing_openDisk_subset_closedDisk _ hm.1)
      have h2 : k.val < X.hi.val := by
        by_contra! h
        exact hm.2 (ht.2 k hl (hh ▸ h) ⟨t,rfl⟩)
      exact ⟨Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr
        ⟨X.edges.symm ▸ ⟨k,h1,h2,rfl⟩,mem_iUnion.mpr ⟨hl,t,rfl⟩⟩⟩),hm⟩

end Q23.Repair
#print axioms Q23.Repair.PositiveRiverClippedRail.trace_to_inner_rim
