import RepairAnnularRimPaths
import RepairDrawnPathArc
open Set
namespace Q23.Repair.AnnularSlit
noncomputable section

theorem physical_annulus_marked_cut (O I : JordanDisk) (hn : I.closedDisk ⊆ O.openDisk)
    {p q u v : Plane} (L : Path p u) (R : Path q v)
    (Li : Function.Injective L) (Ri : Function.Injective R)
    (hLR : Disjoint (range L) (range R))
    (hLo : range L ∩ O.boundary = {p}) (hRo : range R ∩ O.boundary = {q})
    (hLi : range L ∩ I.closedDisk = {u}) (hRi : range R ∩ I.closedDisk = {v})
    (hLen : range L ⊆ closedAnnulus O I) (hRen : range R ⊆ closedAnnulus O I)
    (hu : u ∈ I.boundary) (hv : v ∈ I.boundary) :
    ∃ (B B' : Path u v) (P : Set Plane) (S : ClosedDiskCrosscutSides O P) (W V : JordanDisk),
      Function.Injective B ∧ Function.Injective B' ∧
      range B ∪ range B' = I.boundary ∧ range B ∩ range B' = {u,v} ∧
      O.boundary ∩ P = {p,q} ∧
      W.closedDisk ∪ V.closedDisk = closedAnnulus O I ∧
      W.closedDisk ∩ V.closedDisk = range L ∪ range R ∧
      ((W.boundary = S.firstArc ∪ (range L ∪ range R) ∪ range B ∧
        V.boundary = S.secondArc ∪ (range L ∪ range R) ∪ range B') ∨
       (W.boundary = S.secondArc ∪ (range L ∪ range R) ∪ range B ∧
        V.boundary = S.firstArc ∪ (range L ∪ range R) ∪ range B')) := by
  have lp : p ∈ range L := ⟨0,L.source⟩
  have lu : u ∈ range L := ⟨1,L.target⟩
  have rq : q ∈ range R := ⟨0,R.source⟩
  have rv : v ∈ range R := ⟨1,R.target⟩
  have hpq : p ≠ q := fun e => Set.disjoint_left.mp hLR lp (e ▸ rq)
  have huv : u ≠ v := fun e => Set.disjoint_left.mp hLR lu (e ▸ rv)
  have hp : p ∈ O.boundary := (show p ∈ range L ∩ O.boundary from hLo.symm ▸ mem_singleton _).2
  have hq : q ∈ O.boundary := (show q ∈ range R ∩ O.boundary from hRo.symm ▸ mem_singleton _).2
  obtain ⟨B,B',hB,hB',hcov,hmeet⟩ := two_physical_rim_paths I hu hv huv
  have bs : u ∈ range B := ⟨0,B.source⟩
  have bt : v ∈ range B := ⟨1,B.target⟩
  have bic : I.boundary ⊆ I.closedDisk := by rw [I.boundary_eq_closed_sdiff_open]; exact sdiff_subset
  have bC : range B ⊆ I.closedDisk := (show range B ⊆ I.boundary from hcov ▸ subset_union_left).trans bic
  have bO := bC.trans hn
  have mL : range L ∩ range B = {u} := by
    apply Subset.antisymm
    · intro z hz; exact hLi ▸ ⟨hz.1,bC hz.2⟩
    · intro z hz
      have he : z = u := mem_singleton_iff.mp hz
      subst z
      exact ⟨lu,bs⟩
  have mR : (range L ∪ range B) ∩ range R.symm = {v} := by
    rw [Path.symm_range]
    apply Subset.antisymm
    · rintro z ⟨hL|hB,hR⟩
      · exact (Set.disjoint_left.mp hLR hL hR).elim
      · exact hRi ▸ ⟨hR,bC hB⟩
    · intro z hz
      have he : z = v := mem_singleton_iff.mp hz
      subst z
      exact ⟨Or.inr bt,rv⟩
  let C := (L.trans B).trans R.symm
  have Cimg : range C = (range L ∪ range B) ∪ range R := by
    dsimp [C]; rw [Path.trans_range,Path.trans_range,Path.symm_range]
  have hAB : range (L.trans B) = range L ∪ range B := Path.trans_range L B
  have hCs : Function.Injective C := drawn_path_trans_injective _ _
    (drawn_path_trans_injective L B Li hB mL.le) (Ri.comp unitInterval.symm_bijective.injective)
    (by rw [hAB]; exact mR.le)
  have hCout : O.boundary ∩ range C = {p,q} := by
    have bnot : Disjoint (range B) O.boundary := by
      apply Set.disjoint_left.mpr
      intro z hz hb
      rw [O.boundary_eq_closed_sdiff_open] at hb
      exact hb.2 (bO hz)
    ext z
    simp only [Cimg,mem_inter_iff,mem_union,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨ho,(hl|hb)|hr⟩
      · exact Or.inl (mem_singleton_iff.mp (hLo ▸ ⟨hl,ho⟩))
      · exact (Set.disjoint_left.mp bnot hb ho).elim
      · exact Or.inr (mem_singleton_iff.mp (hRo ▸ ⟨hr,ho⟩))
    · rintro (rfl|rfl)
      · exact ⟨hp,Or.inl (Or.inl lp)⟩
      · exact ⟨hq,Or.inr rq⟩
  have hCproper : range C \ {p,q} ⊆ O.openDisk := by
    rintro z ⟨hz,hne⟩
    have hclosed : z ∈ O.closedDisk := by
      rw [Cimg] at hz
      rcases hz with (hl|hb)|hr
      · exact (hLen hl).1
      · exact (show O.openDisk ⊆ O.closedDisk by rw [← O.interior_closedDisk_eq_openDisk]; exact interior_subset) (bO hb)
      · exact (hRen hr).1
    by_contra hnz
    exact hne (hCout ▸ ⟨O.boundary_eq_closed_sdiff_open.symm ▸ ⟨hclosed,hnz⟩,hz⟩)
  obtain ⟨S⟩ := O.exists_closedCrosscutSides (range C) p q hp hq hpq
    (original_arc_of_path C hCs) hCproper
  have PC : range C ∩ I.boundary = range B := by
    have hbsub : range B ⊆ I.boundary := hcov ▸ subset_union_left
    apply Subset.antisymm
    · rintro z ⟨hz,hIz⟩
      rw [Cimg] at hz
      rcases hz with (hl|hb)|hr
      · have he : z = u := mem_singleton_iff.mp (hLi ▸ ⟨hl,bic hIz⟩)
        exact he.symm ▸ bs
      · exact hb
      · have he : z = v := mem_singleton_iff.mp (hRi ▸ ⟨hr,bic hIz⟩)
        exact he.symm ▸ bt
    · intro z hz; exact ⟨Cimg.symm ▸ Or.inl (Or.inr hz),hbsub hz⟩
  have hCno : Disjoint (range C) I.openDisk := by
    apply Set.disjoint_left.mpr
    intro z hz hi
    rw [Cimg] at hz
    rcases hz with (hl|hb)|hr
    · exact (hLen hl).2 hi
    · have sub : range B ⊆ I.boundary := hcov ▸ subset_union_left
      have hh := sub hb
      rw [I.boundary_eq_closed_sdiff_open] at hh
      exact hh.2 hi
    · exact (hRen hr).2 hi
  have hSeams : (range C \ I.closedDisk) ∪ {u,v} = range L ∪ range R := by
    rw [Cimg]
    ext z
    simp only [mem_union,mem_sdiff,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro (⟨(hl|hb)|hr,hn⟩ | rfl | rfl)
      · exact Or.inl hl
      · exact (hn (bC hb)).elim
      · exact Or.inr hr
      · exact Or.inl lu
      · exact Or.inr rv
    · rintro (hl|hr)
      · by_cases h : z ∈ I.closedDisk
        · exact Or.inr (Or.inl (mem_singleton_iff.mp (hLi ▸ ⟨hl,h⟩)))
        · exact Or.inl ⟨Or.inl (Or.inl hl),h⟩
      · by_cases h : z ∈ I.closedDisk
        · exact Or.inr (Or.inr (mem_singleton_iff.mp (hRi ▸ ⟨hr,h⟩)))
        · exact Or.inl ⟨Or.inr hr,h⟩
  obtain ⟨W,V,hcover,hover,hbounds⟩ := annular_two_marked_disks O I hn _ _ _ _ u v S bs bt huv
    hcov PC hCno hmeet (original_arc_of_path B' hB') hSeams
  exact ⟨B,B',range C,S,W,V,hB,hB',hcov,hmeet,hCout,hcover,hover,hbounds⟩
#print axioms physical_annulus_marked_cut
end
end Q23.Repair.AnnularSlit
