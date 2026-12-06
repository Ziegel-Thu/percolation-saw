import RepairAnnularSignedCylinder
import RepairCrosscutStripSide

open Set
namespace Q23.Repair
noncomputable section

private theorem disk_open_sub_closed (K : JordanDisk) : K.openDisk ⊆ K.closedDisk := by
  rw [← K.interior_closedDisk_eq_openDisk]; exact interior_subset

private theorem disk_boundary_sub_closed (K : JordanDisk) : K.boundary ⊆ K.closedDisk := by
  rw [K.boundary_eq_closed_sdiff_open]; exact sdiff_subset

/-- Two actual radial seams and one inner boundary arc form a proper
outer crosscut. Cutting its near disk along the other inner boundary
arc yields exactly two Jordan disks covering the annulus, whose overlap
is precisely the supplied seams. This is the topological partition
needed before a *common* cylinder chart can be constructed. -/
theorem annular_two_marked_disks (O K : JordanDisk) (inner : K.closedDisk ⊆ O.openDisk)
    (P B₁ B₂ seams : Set Plane) (p q : Plane)
    (S : ClosedDiskCrosscutSides O P)
    (hp : p ∈ B₁) (hq : q ∈ B₁) (hne : p ≠ q)
    (hcoverage : B₁ ∪ B₂ = K.boundary)
    (hcontact : P ∩ K.boundary = B₁)
    (hopen : Disjoint P K.openDisk)
    (hmeet : B₁ ∩ B₂ = {p,q})
    (harc : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' B₂)
      (Q23.External.planeHomeomorph.symm p) (Q23.External.planeHomeomorph.symm q))
    (hseams : (P \ K.closedDisk) ∪ {p,q} = seams) :
    ∃ W V : JordanDisk, W.closedDisk ∪ V.closedDisk = O.closedDisk \ K.openDisk ∧
      W.closedDisk ∩ V.closedDisk = seams ∧
      ((W.boundary = S.firstArc ∪ seams ∪ B₁ ∧ V.boundary = S.secondArc ∪ seams ∪ B₂) ∨
       (W.boundary = S.secondArc ∪ seams ∪ B₁ ∧ V.boundary = S.firstArc ∪ seams ∪ B₂)) := by
  have hk : K.openDisk ⊆ S.first.openDisk ∪ S.second.openDisk := by
    rw [← S.open_union]
    exact fun _ hz => ⟨inner (disk_open_sub_closed K hz),Set.disjoint_right.mp hopen hz⟩
  have near_one : K.openDisk ⊆ S.first.openDisk ∨ K.openDisk ⊆ S.second.openDisk :=
    K.openDisk_isConnected.isPreconnected.subset_or_subset S.first.openDisk_isOpen
      S.second.openDisk_isOpen S.open_disjoint hk
  have step (N W : JordanDisk) (A₁ A₂ : Set Plane)
      (hclosed : N.closedDisk ∪ W.closedDisk = O.closedDisk)
      (hcross : N.closedDisk ∩ W.closedDisk = P)
      (hbound : N.boundary = A₁ ∪ P) (hbound' : W.boundary = A₂ ∪ P)
      (hA : A₁ ⊆ O.boundary)
      (hK : K.openDisk ⊆ N.openDisk) :
      ∃ W V : JordanDisk, W.closedDisk ∪ V.closedDisk = O.closedDisk \ K.openDisk ∧
        W.closedDisk ∩ V.closedDisk = seams ∧
      W.boundary = A₂ ∪ seams ∪ B₁ ∧ V.boundary = A₁ ∪ seams ∪ B₂ := by
    have hKC : K.closedDisk ⊆ N.closedDisk := by
      rw [← K.closure_openDisk,← N.closure_openDisk]
      exact closure_mono hK
    have hB₁ : B₁ ⊆ N.boundary := by
      rw [← hcontact,hbound]
      exact fun _ hz => Or.inr hz.1
    have hB₂ : B₂ ⊆ K.boundary := hcoverage ▸ subset_union_right
    have hNP : N.boundary ∩ K.boundary = B₁ := by
      rw [hbound,← hcontact]
      ext z
      constructor
      · rintro ⟨h | h,hk'⟩
        · have hOB := hA h
          rw [O.boundary_eq_closed_sdiff_open] at hOB
          exact (hOB.2 (inner (disk_boundary_sub_closed K hk'))).elim
        · exact ⟨h,hk'⟩
      · exact fun h => ⟨Or.inr h.1,h.2⟩
    have hbproper : B₂ \ {p,q} ⊆ N.openDisk := by
      rintro z ⟨hz,hn⟩
      by_contra ho
      have hzn : z ∈ N.boundary := by
        rw [N.boundary_eq_closed_sdiff_open]
        exact ⟨hKC (disk_boundary_sub_closed K (hB₂ hz)),ho⟩
      have hb : z ∈ B₁ := hNP ▸ ⟨hzn,hB₂ hz⟩
      exact hn (hmeet ▸ ⟨hb,hz⟩)
    obtain ⟨T⟩ := N.exists_closedCrosscutSides B₂ p q (hB₁ hp) (hB₁ hq) hne harc hbproper
    obtain ⟨V,hV,hVopen⟩ := T.other_side_of_cap hKC hB₂ (by
      rw [← hcoverage]
      exact union_subset_union hB₁ subset_rfl)
    have hpW : P ⊆ W.closedDisk := by rw [← hcross]; exact inter_subset_right
    have hNout : Disjoint W.closedDisk K.openDisk := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp hopen (hcross ▸ ⟨hKC (disk_open_sub_closed K hy),hx⟩) hy
    refine ⟨W,V,?_,?_,?_,?_⟩
    · rw [hV]
      ext w
      constructor
      · rintro (hw | (hw | hw))
        · exact ⟨hclosed ▸ Or.inr hw,Set.disjoint_left.mp hNout hw⟩
        · exact ⟨hclosed ▸ Or.inl hw.1,fun h => hw.2 (disk_open_sub_closed K h)⟩
        · have hwB := hB₂ hw
          rw [K.boundary_eq_closed_sdiff_open] at hwB
          exact ⟨hclosed ▸ Or.inl (hKC hwB.1),hwB.2⟩
      · rintro ⟨hw,hk'⟩
        rcases (show w ∈ N.closedDisk ∪ W.closedDisk from hclosed.symm ▸ hw) with hn | hW
        · by_cases hc : w ∈ K.closedDisk
          · have hb : w ∈ B₁ ∪ B₂ := by
              rw [hcoverage,K.boundary_eq_closed_sdiff_open]
              exact ⟨hc,hk'⟩
            rcases hb with hb | hb
            · exact Or.inl (hpW (((hcontact.symm ▸ hb) : w ∈ P ∩ K.boundary).1))
            · exact Or.inr (Or.inr hb)
          · exact Or.inr (Or.inl ⟨hn,hc⟩)
        · exact Or.inl hW
    · rw [hV,← hseams]
      ext w
      constructor
      · rintro ⟨hw,hw' | hw'⟩
        · exact Or.inl ⟨hcross ▸ ⟨hw'.1,hw⟩,hw'.2⟩
        · have hp' : w ∈ P := hcross ▸ ⟨hKC (disk_boundary_sub_closed K (hB₂ hw')),hw⟩
          exact Or.inr (hmeet ▸ ⟨hcontact ▸ ⟨hp',hB₂ hw'⟩,hw'⟩)
      · rintro (hw | hw)
        · have h := hcross.symm ▸ hw.1
          exact ⟨h.2,Or.inl ⟨h.1,hw.2⟩⟩
        · have h := hmeet.symm ▸ hw
          exact ⟨hpW ((hcontact.symm ▸ h.1).1),Or.inr h.2⟩
    · have hP : P = seams ∪ B₁ := by
        rw [← hseams,← hcontact]
        ext z
        constructor
        · intro hz
          by_cases hk : z ∈ K.closedDisk
          · have hb : z ∈ K.boundary := by
              rw [K.boundary_eq_closed_sdiff_open]
              exact ⟨hk,Set.disjoint_left.mp hopen hz⟩
            exact Or.inr ⟨hz,hb⟩
          · exact Or.inl (Or.inl ⟨hz,hk⟩)
        · rintro ((h | h) | h)
          · exact h.1
          · have hb : z ∈ B₁ := inter_subset_left (hmeet.symm ▸ h : z ∈ B₁ ∩ B₂)
            exact ((hcontact.symm ▸ hb) : z ∈ P ∩ K.boundary).1
          · exact h.1
      rw [hbound',hP,union_assoc]
    · have hAout : Disjoint A₁ K.closedDisk := by
        apply Set.disjoint_left.mpr
        intro z ha hk
        have h := hA ha
        rw [O.boundary_eq_closed_sdiff_open] at h
        exact h.2 (inner hk)
      rw [V.boundary_eq_closed_sdiff_open,hV,hVopen,← hseams]
      ext z
      constructor
      · rintro ⟨hz | hz,hn⟩
        · have hb : z ∈ N.boundary := by
            rw [N.boundary_eq_closed_sdiff_open]
            exact ⟨hz.1,fun ho => hn ⟨ho,hz.2⟩⟩
          rw [hbound] at hb
          exact Or.inl (hb.imp id (fun hp => Or.inl ⟨hp,hz.2⟩))
        · exact Or.inr hz
      · rintro ((ha | (hs | he)) | hb)
        · have hz : z ∈ N.boundary := hbound.symm ▸ Or.inl ha
          rw [N.boundary_eq_closed_sdiff_open] at hz
          exact ⟨Or.inl ⟨hz.1,Set.disjoint_left.mp hAout ha⟩,fun h => hz.2 h.1⟩
        · have hz : z ∈ N.boundary := hbound.symm ▸ Or.inr hs.1
          rw [N.boundary_eq_closed_sdiff_open] at hz
          exact ⟨Or.inl ⟨hz.1,hs.2⟩,fun h => hz.2 h.1⟩
        · have hb : z ∈ B₂ := (hmeet.symm ▸ he : z ∈ B₁ ∩ B₂).2
          exact ⟨Or.inr hb,fun h => h.2 (disk_boundary_sub_closed K (hB₂ hb))⟩
        · exact ⟨Or.inr hb,fun h => h.2 (disk_boundary_sub_closed K (hB₂ hb))⟩
  rcases near_one with h | h
  · obtain ⟨W,V,hc,hi,hW,hV⟩ :=
      step S.first S.second S.firstArc S.secondArc S.closed_union S.closed_inter
        S.first_boundary S.second_boundary (S.boundary_union ▸ subset_union_left) h
    exact ⟨W,V,hc,hi,Or.inr ⟨hW,hV⟩⟩
  · obtain ⟨W,V,hc,hi,hW,hV⟩ :=
      step S.second S.first S.secondArc S.firstArc ((union_comm _ _).trans S.closed_union)
        ((inter_comm _ _).trans S.closed_inter) S.second_boundary S.first_boundary
        (S.boundary_union ▸ subset_union_right) h
    exact ⟨W,V,hc,hi,Or.inl ⟨hW,hV⟩⟩

#print axioms annular_two_marked_disks
end
end Q23.Repair
