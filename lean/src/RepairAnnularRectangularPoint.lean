import RepairAnnularStrictLift
import RepairPositiveRiverClippedRailed

open Set
namespace Q23.Repair
open AnnularSlit
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}

private theorem closed_of_boundary' (D : JordanDisk) {z : Plane} (h : z ∈ D.boundary) :
    z ∈ D.closedDisk := by rw [D.boundary_eq_closed_sdiff_open] at h; exact h.1
private theorem not_open_of_boundary' (D : JordanDisk) {z : Plane} (h : z ∈ D.boundary) :
    z ∉ D.openDisk := by rw [D.boundary_eq_closed_sdiff_open] at h; exact h.2
private theorem open_le_closed'' (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rw [← D.interior_closedDisk_eq_openDisk]; exact interior_subset

theorem disk_boundary_eq_of_closed {D K : JordanDisk} (h : D.closedDisk = K.closedDisk) :
    D.boundary = K.boundary := by
  rw [D.boundary_eq_frontier,K.boundary_eq_frontier,← D.interior_closedDisk_eq_openDisk,
    ← K.interior_closedDisk_eq_openDisk,h]

def WeakRailedAnnulus.toPointRailed (W : WeakRailedAnnulus A a s)
    (hp : ∀ r t, (A.drawing.cycleImage (W.circle r).cycle ∩ A.drawing.pathImage (W.rail t)).Subsingleton) :
    RailedAnnulus A a s where
  toWeakRailedAnnulus := W
  outer_contact_endpoint := by
    intro r t hr
    have hv : A.drawing.vertexPoint (W.rail t).start ∈
        A.drawing.cycleImage (W.circle r).cycle ∩ A.drawing.pathImage (W.rail t) := by
      refine ⟨?_,Or.inl ⟨_,⟨0,rfl⟩,rfl⟩⟩
      rw [(W.circle r).image_eq_boundary,disk_boundary_eq_of_closed (W.outer_boundary r hr)]
      exact W.start_on_outer t
    exact Subset.antisymm (fun _ h => Set.mem_singleton_iff.mpr (hp r t h hv))
      (singleton_subset_iff.mpr hv)
  inner_contact_endpoint := by
    intro r t hr
    have hv : A.drawing.vertexPoint (W.rail t).finish ∈
        A.drawing.cycleImage (W.circle r).cycle ∩ A.drawing.pathImage (W.rail t) := by
      refine ⟨?_,Or.inl ⟨_,⟨Fin.last _,rfl⟩,rfl⟩⟩
      rw [(W.circle r).image_eq_boundary,disk_boundary_eq_of_closed (W.inner_boundary r hr)]
      exact W.finish_on_inner t
    exact Subset.antisymm (fun _ h => Set.mem_singleton_iff.mpr (hp r t h hv))
      (singleton_subset_iff.mpr hv)

private theorem rail_point_contact_unique (R : RailedAnnulus A a s)
    (hp : ∀ r t, (A.drawing.cycleImage (R.circle r).cycle ∩ A.drawing.pathImage (R.rail t)).Subsingleton)
    (r : Fin a) (t : Fin s) (i j : Fin ((R.rail t).length+1))
    (hi : (R.rail t).vertex i ∈ (R.circle r).cycle.vertexSet)
    (hj : (R.rail t).vertex j ∈ (R.circle r).cycle.vertexSet) : i = j :=
  (R.rail t).vertex_injective (A.drawing.vertex_injective (hp r t
    ⟨Or.inl ⟨_,hi,rfl⟩,Or.inl ⟨_,⟨i,rfl⟩,rfl⟩⟩
    ⟨Or.inl ⟨_,hj,rfl⟩,Or.inl ⟨_,⟨j,rfl⟩,rfl⟩⟩))

private theorem rail_clip_joins (R : RailedAnnulus A a s)
    (hp : ∀ r t, (A.drawing.cycleImage (R.circle r).cycle ∩ A.drawing.pathImage (R.rail t)).Subsingleton)
    {c d f : Fin a} {t : Fin s}
    (L : PositiveRiverClippedRail R t c d) (U : PositiveRiverClippedRail R t d f) :
    L.P.finish = U.P.start :=
  L.finish_eq.trans ((congrArg (R.rail t).vertex
    (rail_point_contact_unique R hp d t L.hi U.lo L.hi_to_d U.lo_to_c)).trans U.start_eq.symm)

private theorem clip_start_outer (R : RailedAnnulus A a s)
    {c d : Fin a} {t : Fin s} (L : PositiveRiverClippedRail R t c d) (hc : c.val = 0) :
    L.P.start = (R.rail t).start := by
  have hb : A.drawing.vertexPoint ((R.rail t).vertex L.lo) ∈
      A.drawing.cycleImage (R.circle c).cycle ∩ A.drawing.pathImage (R.rail t) :=
    ⟨Or.inl ⟨_,L.lo_to_c,rfl⟩,Or.inl ⟨_,⟨L.lo,rfl⟩,rfl⟩⟩
  rw [R.outer_contact_endpoint c t hc] at hb
  exact L.start_eq.trans (A.drawing.vertex_injective (Set.mem_singleton_iff.mp hb))

private theorem clip_finish_inner (R : RailedAnnulus A a s)
    {c d : Fin a} {t : Fin s} (L : PositiveRiverClippedRail R t c d) (hd : d.val+1 = a) :
    L.P.finish = (R.rail t).finish := by
  have hb : A.drawing.vertexPoint ((R.rail t).vertex L.hi) ∈
      A.drawing.cycleImage (R.circle d).cycle ∩ A.drawing.pathImage (R.rail t) :=
    ⟨Or.inl ⟨_,L.hi_to_d,rfl⟩,Or.inl ⟨_,⟨L.hi,rfl⟩,rfl⟩⟩
  rw [R.inner_contact_endpoint d t hd] at hb
  exact L.finish_eq.trans (A.drawing.vertex_injective (Set.mem_singleton_iff.mp hb))

private theorem clip_subset_railV (R : RailedAnnulus A a s)
    {c d : Fin a} {t : Fin s} (L : PositiveRiverClippedRail R t c d) :
    L.P.vertexSet ⊆ (R.rail t).vertexSet := by
  rw [L.vertices]
  rintro v ⟨i,_,_,rfl⟩
  exact ⟨i,rfl⟩

private theorem clip_subset_railE (R : RailedAnnulus A a s)
    {c d : Fin a} {t : Fin s} (L : PositiveRiverClippedRail R t c d) :
    L.P.edgeSet ⊆ (R.rail t).edgeSet := by
  rw [L.edges]
  rintro e ⟨i,_,_,rfl⟩
  exact ⟨i,rfl⟩

private theorem restrict_kept_set (d : LocalDrawing G) (O I : JordanDisk)
    (P : GraphPath G) (h : P.edgeSet ⊆ (d.restrictClosedAnnulus O I).localEdges) :
    (d.restrictClosedAnnulus O I).pathImage P = d.pathImage P :=
  d.restrictClosedAnnulus_graphImage_eq O I _ _ h

private theorem join_path_images (d : LocalDrawing G) (P Q S : GraphPath G)
    (hv : S.vertexSet = P.vertexSet ∪ Q.vertexSet)
    (he : S.edgeSet = P.edgeSet ∪ Q.edgeSet) :
    d.pathImage S = d.pathImage P ∪ d.pathImage Q := by
  unfold LocalDrawing.pathImage
  rw [hv,he]
  ext z
  simp only [LocalDrawing.graphImage,mem_union,mem_image,mem_iUnion]
  aesop

/-- Attach genuine side collars on both ends of a linkage in a strictly
interior subannulus. It is unnecessary for the middle linkage to avoid
its own boundary except at its endpoints. -/
theorem strict_collar_attach_family {ι : Type*} (C D : JordanDisk)
    (hC : C.closedDisk ⊆ A.outer.openDisk) (hD : A.inner.closedDisk ⊆ D.openDisk)
    (hCD : D.closedDisk ⊆ C.openDisk) (L M U : ι → GraphPath G)
    (hL : ∀ i, (L i).finish = (M i).start)
    (hU : ∀ i, (U i).start = (M i).finish)
    (ls : ∀ i, A.drawing.vertexPoint (L i).start ∈ A.outer.boundary)
    (rs : ∀ i, A.drawing.vertexPoint (U i).finish ∈ A.inner.boundary)
    (lc : ∀ i, A.drawing.pathInterior (L i) ⊆ openAnnulus A.outer C)
    (rc : ∀ i, A.drawing.pathInterior (U i) ⊆ openAnnulus D A.inner)
    (lRim : ∀ i, A.drawing.vertexPoint (L i).finish ∈ C.boundary)
    (rRim : ∀ i, A.drawing.vertexPoint (U i).start ∈ D.boundary)
    (mid : ∀ i, A.drawing.pathImage (M i) ⊆ closedAnnulus C D)
    (ld : ∀ i j, i ≠ j → Disjoint (L i).vertexSet (L j).vertexSet)
    (md : ∀ i j, i ≠ j → Disjoint (M i).vertexSet (M j).vertexSet)
    (rd : ∀ i j, i ≠ j → Disjoint (U i).vertexSet (U j).vertexSet) :
    ∃ P : ι → GraphPath G,
      (∀ i, (P i).start = (L i).start ∧ (P i).finish = (U i).finish ∧
        (P i).edgeSet = (L i).edgeSet ∪ (M i).edgeSet ∪ (U i).edgeSet ∧
        A.drawing.pathInterior (P i) ⊆ A.openRegion) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  have lmark (i : ι) : (L i).finish ∈ (M i).vertexSet :=
    (hL i).symm ▸ (show (M i).start ∈ (M i).vertexSet from ⟨0,rfl⟩)
  have rmark (i : ι) : (U i).start ∈ (M i).vertexSet :=
    (hU i).symm ▸ (show (M i).finish ∈ (M i).vertexSet from ⟨Fin.last _,rfl⟩)
  have middle_open (i : ι) : A.drawing.pathImage (M i) ⊆ A.openRegion := by
    intro z hz
    have hm := mid i hz
    exact ⟨hC hm.1,fun h => hm.2 (hD h)⟩
  have lmeet (i j : ι) {v : G.Vertex} (hv : v ∈ (L i).vertexSet) (hm : v ∈ (M j).vertexSet) :
      v = (L i).finish := by
    by_contra hn
    have hm' := (mid j (Or.inl ⟨_,hm,rfl⟩)).1
    by_cases he : v = (L i).start
    · exact not_open_of_boundary' _ (ls i) (he ▸ hC hm')
    · exact (lc i ⟨Or.inl ⟨_,hv,rfl⟩,
        fun h => h.elim (fun h => he (A.drawing.vertex_injective h))
          (fun h => hn (A.drawing.vertex_injective h))⟩).2 hm'
  have rmeet (i j : ι) {v : G.Vertex} (hv : v ∈ (U i).vertexSet) (hm : v ∈ (M j).vertexSet) :
      v = (U i).start := by
    by_contra hn
    have hm' := (mid j (Or.inl ⟨_,hm,rfl⟩)).2
    by_cases he : v = (U i).finish
    · exact hm' (he.symm ▸ hD (closed_of_boundary' _ (rs i)))
    · exact hm' (rc i ⟨Or.inl ⟨_,hv,rfl⟩,
        fun h => h.elim (fun h => hn (A.drawing.vertex_injective h))
          (fun h => he (A.drawing.vertex_injective h))⟩).1
  have loutside (i : ι) (z : Plane) (hz : z ∈ A.drawing.pathImage (L i)) :
      z ∉ D.closedDisk := by
    by_cases h1 : z = A.drawing.vertexPoint (L i).start
    · exact fun h => not_open_of_boundary' _ (ls i) (h1 ▸ hC (open_le_closed'' C (hCD h)))
    · by_cases h2 : z = A.drawing.vertexPoint (L i).finish
      · exact fun h => not_open_of_boundary' _ (lRim i) (h2 ▸ hCD h)
      · exact fun h => (lc i ⟨hz,fun he => he.elim h1 h2⟩).2
          (open_le_closed'' C (hCD h))
  -- The left endpoint of the middle path need not be assumed disjoint
  -- from every right collar: their two attachment points are already
  -- known to be distinct when the middle path is nontrivial or through.
  have lAvoidU (i j : ι) :
      Disjoint (L i).vertexSet (U j).vertexSet := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    have hR : A.drawing.vertexPoint v ∈ D.closedDisk := by
      by_cases h0 : v = (U j).start
      · rw [h0]
        exact closed_of_boundary' _ (rRim j)
      · by_cases h1 : v = (U j).finish
        · rw [h1]
          exact open_le_closed'' D (hD (closed_of_boundary' _ (rs j)))
        · exact open_le_closed'' D
            (rc j ⟨Or.inl ⟨_,hw,rfl⟩,fun h => h.elim
              (fun he => h0 (A.drawing.vertex_injective he))
              (fun he => h1 (A.drawing.vertex_injective he))⟩).1
    exact loutside i _ (Or.inl ⟨_,hv,rfl⟩) hR
  have mk (i : ι) : ∃ T : GraphPath G,
      T.start = (L i).start ∧ T.finish = (U i).finish ∧
      T.vertexSet = (L i).vertexSet ∪ (M i).vertexSet ∪ (U i).vertexSet ∧
      T.edgeSet = (L i).edgeSet ∪ (M i).edgeSet ∪ (U i).edgeSet ∧
      A.drawing.pathImage T = A.drawing.pathImage (L i) ∪ A.drawing.pathImage (M i) ∪
        A.drawing.pathImage (U i) := by
    have hi : (L i).vertexSet ∩ (M i).vertexSet = {(L i).finish} := by
      ext v
      constructor
      · rintro ⟨h,g⟩
        exact Set.mem_singleton_iff.mpr (lmeet i i h g)
      · rintro rfl
        exact ⟨⟨Fin.last _,rfl⟩,lmark i⟩
    obtain ⟨T,_,hTs,hTt,hTv,hTe⟩ := graphPath_concat_exists _ _ (hL i) hi
    have hj : T.vertexSet ∩ (U i).vertexSet = {T.finish} := by
      rw [hTv,hTt,← hU i]
      ext v
      constructor
      · rintro ⟨h | h,g⟩
        · exact (Set.disjoint_left.mp (lAvoidU i i) h g).elim
        · exact Set.mem_singleton_iff.mpr (rmeet i i g h)
      · rintro rfl
        exact ⟨Or.inr (rmark i),⟨0,rfl⟩⟩
    obtain ⟨Q,_,hQs,hQt,hQv,hQe⟩ :=
      graphPath_concat_exists _ _ (hTt.trans (hU i).symm) hj
    refine ⟨Q,hQs.trans hTs,hQt,by rw [hQv,hTv],by rw [hQe,hTe],?_⟩
    rw [join_path_images _ _ _ _ hQv hQe,join_path_images _ _ _ _ hTv hTe]
  choose P hPs hPt hPv hPe hPi using mk
  refine ⟨P,fun i => ⟨hPs i,hPt i,hPe i,?_⟩,?_⟩
  · intro z hz
    have h := hz.1
    rw [hPi i] at h
    rcases h with (h | h) | h
    · by_cases h' : z = A.drawing.vertexPoint (L i).finish
      · exact middle_open i (Or.inl ⟨_,lmark i,h'.symm⟩)
      · have ht := lc i ⟨h,fun hx => hx.elim (fun h => hz.2 (Or.inl
          (h.trans (congrArg A.drawing.vertexPoint (hPs i).symm)))) h'⟩
        exact ⟨ht.1,fun hn => ht.2 (open_le_closed'' C (hCD (open_le_closed'' D (hD hn))))⟩
    · exact middle_open i h
    · by_cases h' : z = A.drawing.vertexPoint (U i).start
      · exact middle_open i (Or.inl ⟨_,rmark i,h'.symm⟩)
      · have ht := rc i ⟨h,fun hx => hx.elim h' (fun h => hz.2 (Or.inr
          (h.trans (congrArg A.drawing.vertexPoint (hPt i).symm))))⟩
        exact ⟨hC (open_le_closed'' C (hCD (open_le_closed'' D ht.1))),ht.2⟩
  · intro i j hn
    rw [hPv i,hPv j]
    apply Set.disjoint_left.mpr
    intro z h g
    rcases h with (h | h) | h <;> rcases g with (g | g) | g
    · exact Set.disjoint_left.mp (ld i j hn) h g
    · exact Set.disjoint_left.mp (md i j hn) ((lmeet i j h g).symm ▸ lmark i) g
    · exact Set.disjoint_left.mp (lAvoidU i j) h g
    · exact Set.disjoint_left.mp (md i j hn) h ((lmeet j i g h).symm ▸ lmark j)
    · exact Set.disjoint_left.mp (md i j hn) h g
    · exact Set.disjoint_left.mp (md i j hn) h ((rmeet j i g h).symm ▸ rmark j)
    · exact Set.disjoint_left.mp (lAvoidU j i) g h
    · exact Set.disjoint_left.mp (md i j hn) ((rmeet i j h g).symm ▸ rmark i) g
    · exact Set.disjoint_left.mp (rd i j hn) h g

#print axioms strict_collar_attach_family
#print axioms WeakRailedAnnulus.toPointRailed
end
end Q23.Repair

namespace Q23.Repair
open Set AnnularSlit
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {m n : ℕ}

/-- The non-square point-contact pairing grid uses two extra physical
rows and no additional rails. Its central crop is exactly square; there
are two genuine rail collars outside it. -/
theorem rectangular_point_strict_linkage
    (R : RailedAnnulus A (2*n+4) (2*n+2)) (hm : m ≤ n)
    (hp : ∀ r t, (A.drawing.cycleImage (R.circle r).cycle ∩ A.drawing.pathImage (R.rail t)).Subsingleton) :
    ∃ e : Fin (2*n+2) ≃ Fin (2*n+2),
      ∀ (x y : Fin (m+1) ↪ Fin (2*n+2)),
        StrictMono (fun i : Fin m => cycleForwardDistance (2*n+2) (x 0) (x i.succ)) →
        StrictMono (fun i : Fin m => cycleForwardDistance (2*n+2) (y 0) (y i.succ)) →
        ∃ P : Fin (m+1) → GraphPath G,
          (∀ i, (P i).start = (R.rail (e (x i))).start ∧
            (P i).finish = (R.rail (e (y i))).finish ∧
            (P i).edgeSet ⊆ A.drawing.localEdges ∧
            A.drawing.pathInterior (P i) ⊆ A.openRegion) ∧
          (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  let c : Fin (2*n+4) := ⟨1,by omega⟩
  let d : Fin (2*n+4) := ⟨2*n+2,by omega⟩
  let o : Fin (2*n+4) := 0
  let z : Fin (2*n+4) := Fin.last (2*n+3)
  have hoc : o.val < c.val := by change 0 < 1; decide
  have hcd : c.val < d.val := by change 1 < 2*n+2; omega
  have hdz : d.val < z.val := by change 2*n+2 < 2*n+3; omega
  have hO' : (R.circle c).disk.closedDisk ⊆ A.outer.openDisk := by
    have h := R.nested o c hoc
    rwa [← (R.circle o).disk.interior_closedDisk_eq_openDisk,R.outer_boundary o rfl,
      A.outer.interior_closedDisk_eq_openDisk] at h
  have hI' : A.inner.closedDisk ⊆ (R.circle d).disk.openDisk := by
    have h := R.nested d z hdz
    rwa [R.inner_boundary z rfl] at h
  have hO := hO'.trans (open_le_closed'' A.outer)
  have hI := hI'.trans (open_le_closed'' (R.circle d).disk)
  let A' := A.between_cycles (R.circle c) (R.circle d) (R.nested c d hcd) hO hI
  let k := d.val-c.val+1
  have hk : k = 2*n+2 := by change 2*n+2-1+1 = 2*n+2; omega
  obtain ⟨W,hWrow,hW⟩ := positiveRiver_clipped_railed_exists R c d hcd hO hI
  have hWp (i : Fin k) (t : Fin (2*n+2)) :
      (A'.drawing.cycleImage (W.circle i).cycle ∩ A'.drawing.pathImage (W.rail t)).Subsingleton := by
    by_cases h0 : i.val = 0
    · rw [W.outer_contact_endpoint _ _ h0]
      exact subsingleton_singleton
    by_cases h1 : i.val+1 = k
    · rw [W.inner_contact_endpoint _ _ h1]
      exact subsingleton_singleton
    obtain ⟨F,hF⟩ := hW t
    rw [hF]
    have hphys := F.pathImage_restrict
    change (_ ∩ (A.drawing.restrictClosedAnnulus (R.circle c).disk (R.circle d).disk).pathImage F.P).Subsingleton
    rw [hphys]
    have hloc : (W.circle i).cycle.edgeSet ⊆
        (A.drawing.restrictClosedAnnulus (R.circle c).disk (R.circle d).disk).localEdges := (W.circle i).edges_local
    have hC := A.drawing.restrictClosedAnnulus_graphImage_eq _ _ (W.circle i).cycle.vertexSet _ hloc
    -- The retained circle has its original cycle identity.
    rw [show A'.drawing.cycleImage (W.circle i).cycle = A.drawing.cycleImage (W.circle i).cycle from hC]
    let r : Fin (2*n+4) := ⟨c.val+i.val,by have := i.isLt; dsimp [k] at *; have := d.isLt; omega⟩
    have hr : (W.circle i).cycle = (R.circle r).cycle := hWrow i
    rw [hr]
    have hsub : A.drawing.pathImage F.P ⊆ A.drawing.pathImage (R.rail t) := by
      rintro z (⟨v,hv,rfl⟩ | hz)
      · exact Or.inl ⟨v,clip_subset_railV R F hv,rfl⟩
      · obtain ⟨e,he⟩ := mem_iUnion.mp hz
        obtain ⟨he,hz⟩ := mem_iUnion.mp he
        exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨clip_subset_railE R F he,hz⟩⟩)
    intro p hp' q hq'
    exact hp r t ⟨hp'.1,hsub hp'.2⟩ ⟨hq'.1,hsub hq'.2⟩

  have hex : ∃ (B : RailedAnnulus A' k (2*n+2)),
      (∀ i t, (A'.drawing.cycleImage (B.circle i).cycle ∩ A'.drawing.pathImage (B.rail t)).Subsingleton) ∧
      ∀ j, ∃ F : PositiveRiverClippedRail R j c d, B.rail j = F.P := ⟨W,hWp,hW⟩
  rw [hk] at hex
  obtain ⟨B,hBsing,hB⟩ := hex
  have H : AnnularPointContact B.toWeakRailedAnnulus := ⟨hBsing⟩
  obtain ⟨e,C,⟨coord⟩,_,_,hCR,_,hSupp⟩ := actual_point_contact_coherent_grid H
  let left (t : Fin (2*n+2)) := Classical.choice (positiveRiver_clipped_rail_exists R t o c hoc)
  let right (t : Fin (2*n+2)) := Classical.choice (positiveRiver_clipped_rail_exists R t d z hdz)
  refine ⟨e,?_⟩
  intro x y hx hy
  obtain ⟨M,hM,hMd⟩ := coherent_grid_smaller_prescribed_linkage coord hm x y hx hy
  have mid_support (i : Fin (m+1)) :
      (M i).edgeSet ⊆ GridContactCollapse.strictOriginalEdges B := by
    intro e he
    have h := (hM i).2.2 he
    rw [hSupp] at h
    exact h
  have midlocal (i : Fin (m+1)) : (M i).edgeSet ⊆ A'.drawing.localEdges := by
    intro e he
    rcases mid_support i he with h | h
    · obtain ⟨r,hr⟩ := mem_iUnion.mp h
      exact (B.circle r).edges_local hr
    · obtain ⟨t,ht⟩ := mem_iUnion.mp h
      exact B.rail_edges_local t ht
  have midPos (i : Fin (m+1)) : 0 < (M i).length := by
    by_contra! h
    have he : (M i).start = (M i).finish := congrArg (M i).vertex
      (Fin.ext (by simpa using (Nat.eq_zero_of_le_zero h).symm))
    have ho := B.start_on_outer (e (x i))
    have hi := B.finish_on_inner (e (y i))
    rw [← hCR,← (hM i).1,he,(hM i).2.1,hCR] at ho
    exact not_open_of_boundary' _ ho (A'.inner_inside (closed_of_boundary' _ hi))
  let L (i : Fin (m+1)) := (left (e (x i))).P
  let U (i : Fin (m+1)) := (right (e (y i))).P
  have hL (i : Fin (m+1)) : (L i).finish = (M i).start := by
    obtain ⟨F,hF⟩ := hB (e (x i))
    rw [(hM i).1,hCR,hF]
    exact rail_clip_joins R hp (left (e (x i))) F
  have hU (i : Fin (m+1)) : (U i).start = (M i).finish := by
    obtain ⟨F,hF⟩ := hB (e (y i))
    rw [(hM i).2.1,hCR,hF]
    exact (rail_clip_joins R hp F (right (e (y i)))).symm
  have ls (i : Fin (m+1)) : (L i).start = (R.rail (e (x i))).start := clip_start_outer R _ rfl
  have rs (i : Fin (m+1)) : (U i).finish = (R.rail (e (y i))).finish := clip_finish_inner R _ rfl
  have ho := disk_boundary_eq_of_closed (R.outer_boundary o rfl)
  have hi := disk_boundary_eq_of_closed (R.inner_boundary z rfl)
  have hoo : (R.circle o).disk.openDisk = A.outer.openDisk := by
    rw [← (R.circle o).disk.interior_closedDisk_eq_openDisk,R.outer_boundary o rfl,
      A.outer.interior_closedDisk_eq_openDisk]
  have hiii := R.inner_boundary z rfl
  obtain ⟨P,hP,hPd⟩ := strict_collar_attach_family (R.circle c).disk (R.circle d).disk hO' hI'
    (R.nested c d hcd) L M U hL hU
    (fun i => ls i ▸ (R.start_on_outer (e (x i))))
    (fun i => rs i ▸ (R.finish_on_inner (e (y i))))
    (fun i => by have h := (left (e (x i))).interior_inside; rw [openAnnulus,hoo] at h; exact h)
    (fun i => by have h := (right (e (y i))).interior_inside; rw [openAnnulus,hiii] at h; exact h)
    (fun i => ((R.circle c).mem_boundary_iff_vertex _).mpr
      ((left (e (x i))).finish_eq.symm ▸ (left (e (x i))).hi_to_d))
    (fun i => ((R.circle d).mem_boundary_iff_vertex _).mpr
      ((right (e (y i))).start_eq.symm ▸ (right (e (y i))).lo_to_c))
    (fun i => by
      have h := GridContactCollapse.strictOriginal_path_image_subset B (M i) (midPos i) (mid_support i)
      have he := restrict_kept_set A.drawing _ _ (M i) (midlocal i)
      exact he ▸ h)
    (fun i j h => (R.rails_disjoint _ _ (e.injective.ne (x.injective.ne h))).mono
      (clip_subset_railV R (left (e (x i)))) (clip_subset_railV R (left (e (x j)))))
    hMd
    (fun i j h => (R.rails_disjoint _ _ (e.injective.ne (y.injective.ne h))).mono
      (clip_subset_railV R (right (e (y i)))) (clip_subset_railV R (right (e (y j)))))
  refine ⟨P,fun i => ⟨(hP i).1.trans (ls i),(hP i).2.1.trans (rs i),?_,(hP i).2.2.2⟩,hPd⟩
  rw [(hP i).2.2.1]
  exact union_subset (union_subset
    ((clip_subset_railE R (left (e (x i)))).trans (R.rail_edges_local _))
    (fun _ h => (midlocal i h).1))
    ((clip_subset_railE R (right (e (y i)))).trans (R.rail_edges_local _))

#print axioms rectangular_point_strict_linkage
end
end Q23.Repair
