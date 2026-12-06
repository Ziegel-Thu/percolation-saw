import RepairDryWellVerticalGrid

open Set
namespace Q23.Repair

private theorem row_graphPath_edge_injective {G : FiniteMultigraph} (p : GraphPath G) :
    Function.Injective p.edge := by
  intro a b hab
  have ha := p.incidence a
  have hb := p.incidence b
  rw [← hab] at hb
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · apply Fin.ext
    have h := p.vertex_injective (ha1.symm.trans hb1)
    simpa using congrArg Fin.val h
  · have h1 := congrArg Fin.val (p.vertex_injective (ha1.symm.trans hb1))
    have h2 := congrArg Fin.val (p.vertex_injective (ha2.symm.trans hb2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · have h1 := congrArg Fin.val (p.vertex_injective (ha1.symm.trans hb1))
    have h2 := congrArg Fin.val (p.vertex_injective (ha2.symm.trans hb2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · apply Fin.ext
    have h := p.vertex_injective (ha1.symm.trans hb1)
    simpa using congrArg Fin.val h


/-- A single real circle realizes both horizontal row halves, including
the exclusion properties needed by the seven-layer rerouting argument. -/
theorem DryWell.horizontal_row_halves_with_contacts {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i j k : Fin W.legCount) (o : Fin w)
    (hi : (W.level i).val < o.val) (hj : (W.level j).val < o.val) (hk : (W.level k).val < o.val)
    (hij : i ≠ j) (hjk : j ≠ k)
    (hSj : W.ordinarySide j ⊆ W.ordinarySide i)
    (hSk : W.ordinarySide k ⊆ W.ordinarySide j) :
    ∃ p : GraphPath G, p.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet ∧
      D.drawing.pathImage p = (W.cycles.circle o).disk.boundary ∩ W.ordinarySide i ∧
      ∃ a b c d : Fin (p.length + 1), 0 < a.val ∧ a.val < b.val ∧ b.val < c.val ∧
        c.val < d.val ∧ d.val < p.length ∧
        pathCycleVertices (W.leg i) (W.cycles.circle o).cycle = {p.start,p.finish} ∧
        pathCycleVertices (W.leg j) (W.cycles.circle o).cycle = {p.vertex a,p.vertex d} ∧
        pathCycleVertices (W.leg k) (W.cycles.circle o).cycle = {p.vertex b,p.vertex c} ∧
        ∃ X : DryWellRowHalf W i j k o true, ∃ Y : DryWellRowHalf W i j k o false,
          X.first.start = p.start ∧ X.first.finish = p.vertex a ∧
          X.second.finish = p.vertex b ∧ Y.first.start = p.vertex c ∧
          Y.first.finish = p.vertex d ∧ Y.second.finish = p.finish ∧
          (∀ v ∈ X.first.vertexSet ∪ X.second.vertexSet,
            ∃ q : Fin (p.length+1), q.val ≤ b.val ∧ p.vertex q = v) ∧
          (∀ v ∈ Y.first.vertexSet ∪ Y.second.vertexSet,
            ∃ q : Fin (p.length+1), c.val ≤ q.val ∧ p.vertex q = v) := by
  obtain ⟨p,hp,himg,a,b,c,d,h₀,hab,hbc,hcd,hd,hI,hJ,hK,_,hOrd⟩ :=
    W.nested_three_row_contact_order i j k o hi hj hk hij hjk hSj hSk
  let z : Fin (p.length+1) := 0
  let l : Fin (p.length+1) := Fin.last p.length
  have vertexProps (t : Fin (p.length+1)) :
      p.vertex t ∈ (W.cycles.circle o).cycle.vertexSet ∧
        D.drawing.vertexPoint (p.vertex t) ∈ W.ordinarySide i := by
    have hm := (D.drawing.vertex_mem_pathImage_iff p _).mpr ⟨t,rfl⟩
    rw [himg] at hm
    exact ⟨((W.cycles.circle o).mem_boundary_iff_vertex _).mp hm.1,hm.2⟩
  have rowContact (l : Fin W.legCount) (s t : Fin (p.length+1))
      (he : pathCycleVertices (W.leg l) (W.cycles.circle o).cycle = {p.vertex s,p.vertex t})
      (u : Fin (p.length+1)) :
      p.vertex u ∈ (W.leg l).vertexSet ↔ u = s ∨ u = t := by
    constructor
    · intro h
      have hh : p.vertex u ∈ pathCycleVertices (W.leg l) (W.cycles.circle o).cycle :=
        ⟨h,(vertexProps u).1⟩
      rw [he,mem_insert_iff,mem_singleton_iff] at hh
      exact hh.imp (fun h => p.vertex_injective h) (fun h => p.vertex_injective h)
    · rintro (hu|hu)
      · rw [hu]
        exact (show p.vertex s ∈ pathCycleVertices (W.leg l) (W.cycles.circle o).cycle from
          he.symm ▸ Or.inl rfl).1
      · rw [hu]
        exact (show p.vertex t ∈ pathCycleVertices (W.leg l) (W.cycles.circle o).cycle from
          he.symm ▸ Or.inr rfl).1
  have cI := rowContact i z l
    (show pathCycleVertices (W.leg i) (W.cycles.circle o).cycle = {p.vertex z,p.vertex l} from hI)
  have cJ := rowContact j a d hJ
  have cK := rowContact k b c hK
  have piece (s t u : Fin (p.length+1)) (hst : s.val < t.val) (htu : t.val < u.val) :
      ∃ P Q : GraphPath G, 0 < P.length ∧ 0 < Q.length ∧
        P.start = p.vertex s ∧ P.finish = p.vertex t ∧
        Q.start = p.vertex t ∧ Q.finish = p.vertex u ∧
        P.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet ∧
        Q.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet ∧
        Disjoint P.edgeSet Q.edgeSet ∧ P.vertexSet ∩ Q.vertexSet ⊆ {P.finish} ∧
        ∀ v ∈ P.vertexSet ∪ Q.vertexSet,
          ∃ n : Fin (p.length+1), s.val ≤ n.val ∧ n.val ≤ u.val ∧ p.vertex n = v := by
    obtain ⟨P,hP,hPs,hPf,hPv,hPe⟩ := p.interval_exact s t hst.le
    obtain ⟨Q,hQ,hQs,hQf,hQv,hQe⟩ := p.interval_exact t u htu.le
    refine ⟨P,Q,by omega,by omega,hPs,hPf,hQs,hQf,?_,?_,?_,?_,?_⟩
    · rw [hPe]
      rintro _ ⟨n,_,_,hn⟩
      exact hp ⟨n,hn⟩
    · rw [hQe]
      rintro _ ⟨n,_,_,hn⟩
      exact hp ⟨n,hn⟩
    · rw [hPe,hQe]
      apply disjoint_left.mpr
      rintro e ⟨n,_,hn,he⟩ ⟨m,hm,_,hme⟩
      have heq := (row_graphPath_edge_injective p (he.trans hme.symm))
      subst m
      omega
    · rw [hPv,hQv]
      rintro v ⟨⟨n,_,hn,hne⟩,⟨m,hm,_,hme⟩⟩
      have heq := p.vertex_injective (hne.trans hme.symm)
      subst m
      have hnt : n = t := Fin.ext (by omega)
      exact mem_singleton_iff.mpr (hne.symm.trans ((congrArg p.vertex hnt).trans hPf.symm))
    · rw [hPv,hQv]
      rintro v (⟨n,h₁,h₂,h₃⟩|⟨n,h₁,h₂,h₃⟩)
      · exact ⟨n,h₁,h₂.trans htu.le,h₃⟩
      · exact ⟨n,hst.le.trans h₁,h₂,h₃⟩
  obtain ⟨P,Q,hP,hQ,hPz,hPa,hQa,hQb,hPe,hQe,hPQe,hPQv,hPQu⟩ := piece z a b h₀ hab
  obtain ⟨R,S,hR,hS,hRc,hRd,hSd,hSl,hRe,hSe,hRSe,hRSv,hRSu⟩ := piece c d l hcd hd
  let x : DryWellRowHalf W i j k o true := by
    refine ⟨P,Q,hP,hQ,hPa.trans hQa.symm,hPe,hQe,hPQe,hPQv,?_,?_,?_,?_⟩
    · simpa only [if_true,hPz] using (cI z).mpr (Or.inl rfl)
    · rw [hPa]; exact (cJ a).mpr (Or.inl rfl)
    · simpa only [if_true,hQb] using (cK b).mpr (Or.inl rfl)
    · intro v hv hnot
      obtain ⟨n,hn₀,hn₁,rfl⟩ := hPQu v hv
      have hnz : n ≠ z := by rintro rfl; exact hnot (Or.inl hPz.symm)
      have hna : n ≠ a := by rintro rfl; exact hnot (Or.inr (Or.inl hPa.symm))
      have hnb : n ≠ b := by rintro rfl; exact hnot (Or.inr (Or.inr hQb.symm))
      have hnl : n ≠ l := fun h => by rw [h] at hn₁; change p.length ≤ b.val at hn₁; omega
      have hnd : n ≠ d := fun h => by rw [h] at hn₁; omega
      have hnc : n ≠ c := fun h => by rw [h] at hn₁; omega
      refine ⟨(vertexProps n).1,fun h => ((cI n).mp h).elim hnz hnl,
        fun h => ((cJ n).mp h).elim hna hnd,fun h => ((cK n).mp h).elim hnb hnc,
        (vertexProps n).2,?_⟩
      intro h
      have hh := ((hOrd n).mp h).1
      exact hnb (Fin.ext (by omega))
  let y : DryWellRowHalf W i j k o false := by
    refine ⟨R,S,hR,hS,hRd.trans hSd.symm,hRe,hSe,hRSe,hRSv,?_,?_,?_,?_⟩
    · simpa only [Bool.false_eq_true,if_false,hRc] using (cK c).mpr (Or.inr rfl)
    · rw [hRd]; exact (cJ d).mpr (Or.inr rfl)
    · simpa only [Bool.false_eq_true,if_false,hSl] using (cI l).mpr (Or.inr rfl)
    · intro v hv hnot
      obtain ⟨n,hn₀,hn₁,rfl⟩ := hRSu v hv
      have hnc : n ≠ c := by rintro rfl; exact hnot (Or.inl hRc.symm)
      have hnd : n ≠ d := by rintro rfl; exact hnot (Or.inr (Or.inl hRd.symm))
      have hnl : n ≠ l := by rintro rfl; exact hnot (Or.inr (Or.inr hSl.symm))
      have hnz : n ≠ z := fun h => by rw [h] at hn₀; change c.val ≤ 0 at hn₀; omega
      have hna : n ≠ a := fun h => by rw [h] at hn₀; omega
      have hnb : n ≠ b := fun h => by rw [h] at hn₀; omega
      refine ⟨(vertexProps n).1,fun h => ((cI n).mp h).elim hnz hnl,
        fun h => ((cJ n).mp h).elim hna hnd,fun h => ((cK n).mp h).elim hnb hnc,
        (vertexProps n).2,?_⟩
      intro h
      have hh := ((hOrd n).mp h).2
      exact hnc (Fin.ext (by omega))

  refine ⟨p,hp,himg,a,b,c,d,h₀,hab,hbc,hcd,hd,hI,hJ,hK,x,y,?_⟩
  refine ⟨hPz,hPa,hQb,hRc,hRd,hSl,?_,?_⟩
  · intro v hv
    obtain ⟨q,_,hq,hv'⟩ := hPQu v hv
    exact ⟨q,hq,hv'⟩
  · intro v hv
    obtain ⟨q,hq,_,hv'⟩ := hRSu v hv
    exact ⟨q,hq,hv'⟩

#print axioms DryWell.horizontal_row_halves_with_contacts

/-- Within a chosen physical enclosing frame, both arms of a nested leg
supply rank cuts. The two named cut incidences cannot be swapped from
row to row: each cut uses an actual single subinterval of the original leg. -/
theorem DryWell.aligned_nested_leg_rank_cuts_labelled {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i j : Fin W.legCount) (hij : i ≠ j) (hsub : W.ordinarySide j ⊆ W.ordinarySide i)
    (a b : Fin w) (hja : (W.level j).val < a.val) (hab : a.val < b.val)
    (R : JordanDisk) (J : JordanStripAlignedRows R)
    (hRo : R.openDisk = openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ interior (W.ordinarySide i))
    (hlo : range J.lower = (W.cycles.circle a).disk.boundary ∩ W.ordinarySide i)
    (hhi : range J.upper = (W.cycles.circle b).disk.boundary ∩ W.ordinarySide i)
    (hsid : range J.left ∪ range J.right =
      closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ D.drawing.pathImage (W.leg i)) :
    ∃ P Q : JordanStripRankCut J,
      Disjoint P.carrier Q.carrier ∧
      (P.carrier ∪ Q.carrier =
        closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ D.drawing.pathImage (W.leg j)) ∧
      (P.lo < Q.lo ↔ P.hi < Q.hi) ∧
      ∀ al ar bl br : Fin ((W.leg j).length+1),
        al.val < ar.val → bl.val < br.val →
        (∀ t, (W.leg j).vertex t ∈ (W.cycles.circle a).cycle.vertexSet ↔ t = al ∨ t = ar) →
        (∀ t, (W.leg j).vertex t ∈ (W.cycles.circle b).cycle.vertexSet ↔ t = bl ∨ t = br) →
        J.lower P.lo = D.drawing.vertexPoint ((W.leg j).vertex al) ∧
        J.lower Q.lo = D.drawing.vertexPoint ((W.leg j).vertex ar) ∧
        J.upper P.hi = D.drawing.vertexPoint ((W.leg j).vertex bl) ∧
        J.upper Q.hi = D.drawing.vertexPoint ((W.leg j).vertex br) := by
  let A := (W.cycles.circle a).disk
  let B := (W.cycles.circle b).disk
  obtain ⟨f,hf,himg,l₀,l₁,r₀,r₁,hL,hM,hR,hA,hB,hGeom,hopenL,hopenR⟩ :=
    W.outer_strip_leg_exact j a b hja hab
  have hLeg : D.drawing.pathImage (W.leg j) ⊆ W.ordinarySide i := by
    obtain ⟨S,_,_,hS,hSB,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk j
    have hp : D.drawing.pathImage (W.leg j) ⊆ S.boundary := hSB ▸ subset_union_right
    have hs : S.boundary ⊆ S.closedDisk := by
      rw [S.boundary_eq_closed_sdiff_open]
      exact sdiff_subset
    exact hp.trans (hs.trans (hS ▸ hsub))
  let L := f '' Icc l₀ l₁
  let U := f '' Icc r₀ r₁
  have hpLeg (t : UnitInterval) : f t ∈ D.drawing.pathImage (W.leg j) := himg ▸ ⟨t,rfl⟩
  have hAnn (p : Plane) (hp : p ∈ closedAnnulus B A) : p ∈ D.disk.openDisk :=
    W.cycles_strictly_inside b hp.1
  have off_bd (p : Plane) (ho : p ∈ D.disk.openDisk) : p ∉ D.disk.boundary := by
    rw [D.disk.boundary_eq_closed_sdiff_open]
    exact fun hp => hp.2 ho
  have legInside (k : Fin W.legCount) (p : Plane) (ho : p ∈ D.disk.openDisk)
      (hp : p ∈ D.drawing.pathImage (W.leg k)) : p ∈ D.drawing.pathInterior (W.leg k) := by
    refine ⟨hp,?_⟩
    rintro (he | he)
    · exact off_bd p ho ((show p = _ from he).symm ▸ W.leg_start_on_boundary k)
    · exact off_bd p ho ((mem_singleton_iff.mp he).symm ▸ W.leg_finish_on_boundary k)
  have hLegDis {p : Plane} (ho : p ∈ D.disk.openDisk)
      (hi : p ∈ D.drawing.pathImage (W.leg i)) (hj : p ∈ D.drawing.pathImage (W.leg j)) : False :=
    Set.disjoint_left.mp (W.legs_internally_disjoint i j hij) (legInside i p ho hi) (legInside j p ho hj)
  have proper {s t : UnitInterval} (hp : f '' Ioo s t ⊆ openAnnulus B A) :
      f '' Ioo s t ⊆ R.openDisk := by
    rintro _ ⟨u,hu,rfl⟩
    have hh := hp ⟨u,hu,rfl⟩
    have hDin : f u ∈ D.disk.openDisk := by
      apply W.cycles_strictly_inside b
      obtain ⟨z,_,hz⟩ := hh.1
      exact ⟨z,hz⟩
    rw [hRo]
    exact ⟨hh,W.interior_of_side_point_off_leg i hDin (hLeg (hpLeg u))
      (fun h => hLegDis hDin h (hpLeg u))⟩
  have hleft {Z : Set Plane} (hZ : Z ⊆ L ∪ U) : Disjoint (range J.left) Z := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have ha : p ∈ closedAnnulus B A ∩ D.drawing.pathImage (W.leg i) := hsid ▸ Or.inl hp
    have hb : p ∈ closedAnnulus B A ∩ D.drawing.pathImage (W.leg j) := hGeom.symm ▸ hZ hq
    exact hLegDis (hAnn p ha.1) ha.2 hb.2
  have hright {Z : Set Plane} (hZ : Z ⊆ L ∪ U) : Disjoint (range J.right) Z := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have ha : p ∈ closedAnnulus B A ∩ D.drawing.pathImage (W.leg i) := hsid ▸ Or.inr hp
    have hb : p ∈ closedAnnulus B A ∩ D.drawing.pathImage (W.leg j) := hGeom.symm ▸ hZ hq
    exact hLegDis (hAnn p ha.1) ha.2 hb.2
  have hLa : f l₁ ∈ range J.lower := hlo.symm ▸ ⟨(hA _).mpr (Or.inl rfl), hLeg (hpLeg _)⟩
  have hLb : f l₀ ∈ range J.upper := hhi.symm ▸ ⟨(hB _).mpr (Or.inl rfl), hLeg (hpLeg _)⟩
  have hUa : f r₀ ∈ range J.lower := hlo.symm ▸ ⟨(hA _).mpr (Or.inr rfl), hLeg (hpLeg _)⟩
  have hUb : f r₁ ∈ range J.upper := hhi.symm ▸ ⟨(hB _).mpr (Or.inr rfl), hLeg (hpLeg _)⟩
  obtain ⟨pl,hpl⟩ := hLa
  obtain ⟨ph,hph⟩ := hLb
  obtain ⟨ql,hql⟩ := hUa
  obtain ⟨qh,hqh⟩ := hUb
  have hLa : f l₁ ∈ range J.lower := ⟨pl,hpl⟩
  have hLb : f l₀ ∈ range J.upper := ⟨ph,hph⟩
  have hUa : f r₀ ∈ range J.lower := ⟨ql,hql⟩
  have hUb : f r₁ ∈ range J.upper := ⟨qh,hqh⟩
  have hlR (z : Plane) (hz : z ∈ range J.lower) : z ∈ R.boundary := by
    rw [J.boundary_exact]
    exact Or.inl (Or.inl hz)
  have huR (z : Plane) (hz : z ∈ range J.upper) : z ∈ R.boundary := by
    rw [J.boundary_exact]
    exact Or.inl (Or.inr hz)
  obtain ⟨XL⟩ := R.cut_at_path_interval f hf hL (huR _ hLb) (hlR _ hLa) (proper hopenL)
  obtain ⟨XU⟩ := R.cut_at_path_interval f hf hR (hlR _ hUa) (huR _ hUb) (proper hopenR)
  have hctL : range J.lower ∩ L = {J.lower pl} := by
    rw [hpl]
    ext p
    constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩
      have h : f s ∈ A.boundary ∩ W.ordinarySide i := hlo ▸ hp
      rcases (hA s).mp h.1 with rfl | he
      · rfl
      · exact ((not_le_of_gt hM) (he ▸ hs.2)).elim
    · rintro rfl
      exact ⟨hLa,⟨l₁,⟨hL.le,le_rfl⟩,rfl⟩⟩
  have hctH : range J.upper ∩ L = {J.upper ph} := by
    rw [hph]
    ext p
    constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩
      have h : f s ∈ B.boundary ∩ W.ordinarySide i := hhi ▸ hp
      rcases (hB s).mp h.1 with rfl | he
      · rfl
      · exact ((not_le_of_gt (hM.trans hR)) (he ▸ hs.2)).elim
    · rintro rfl
      exact ⟨hLb,⟨l₀,⟨le_rfl,hL.le⟩,rfl⟩⟩
  have hctUL : range J.lower ∩ U = {J.lower ql} := by
    rw [hql]
    ext p
    constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩
      have h : f s ∈ A.boundary ∩ W.ordinarySide i := hlo ▸ hp
      rcases (hA s).mp h.1 with he | rfl
      · exact ((not_le_of_gt hM) (he ▸ hs.1)).elim
      · rfl
    · rintro rfl
      exact ⟨hUa,⟨r₀,⟨le_rfl,hR.le⟩,rfl⟩⟩
  have hctUH : range J.upper ∩ U = {J.upper qh} := by
    rw [hqh]
    ext p
    constructor
    · rintro ⟨hp,⟨s,hs,rfl⟩⟩
      have h : f s ∈ B.boundary ∩ W.ordinarySide i := hhi ▸ hp
      rcases (hB s).mp h.1 with he | rfl
      · exact ((not_le_of_gt (hL.trans hM)) (he ▸ hs.1)).elim
      · rfl
    · rintro rfl
      exact ⟨hUb,⟨r₁,⟨hR.le,le_rfl⟩,rfl⟩⟩
  have ctr {Z : Set Plane} (hd : Disjoint (range J.left) Z) (he : Disjoint (range J.right) Z)
      {u v : Plane} (g : Path u v)
      (hgo : u = J.lowerStart ∧ v = J.lowerFinish ∨ u = J.upperStart ∧ v = J.upperFinish)
      (z : UnitInterval) (hz : g z ∈ Z) :
      0 < z ∧ z < 1 := by
    refine ⟨lt_of_le_of_ne z.property.1 ?_, lt_of_le_of_ne z.property.2 ?_⟩
    · rintro rfl
      rw [g.source] at hz
      rcases hgo with h | h
      · exact Set.disjoint_left.mp hd ⟨0,J.left.source.trans h.1.symm⟩ hz
      · exact Set.disjoint_left.mp hd ⟨1,J.left.target.trans h.1.symm⟩ hz
    · rintro rfl
      rw [g.target] at hz
      rcases hgo with h | h
      · exact Set.disjoint_left.mp he ⟨0,J.right.source.trans h.2.symm⟩ hz
      · exact Set.disjoint_left.mp he ⟨1,J.right.target.trans h.2.symm⟩ hz
  have Lsub : L ⊆ L ∪ U := subset_union_left
  have Usub : U ⊆ L ∪ U := subset_union_right
  have inL (t : UnitInterval) (hz : J.lower t ∈ L) :
      0 < t ∧ t < 1 :=
    ctr (hleft Lsub) (hright Lsub) J.lower (Or.inl ⟨rfl,rfl⟩) t hz
  have inLH (t : UnitInterval) (hz : J.upper t ∈ L) :
      0 < t ∧ t < 1 :=
    ctr (hleft Lsub) (hright Lsub) J.upper (Or.inr ⟨rfl,rfl⟩) t hz
  have inU (t : UnitInterval) (hz : J.lower t ∈ U) :
      0 < t ∧ t < 1 :=
    ctr (hleft Usub) (hright Usub) J.lower (Or.inl ⟨rfl,rfl⟩) t hz
  have inUH (t : UnitInterval) (hz : J.upper t ∈ U) :
      0 < t ∧ t < 1 :=
    ctr (hleft Usub) (hright Usub) J.upper (Or.inr ⟨rfl,rfl⟩) t hz
  have hpL : J.lower pl ∈ L := hpl.symm ▸ ⟨l₁,⟨hL.le,le_rfl⟩,rfl⟩
  have hpH : J.upper ph ∈ L := hph.symm ▸ ⟨l₀,⟨le_rfl,hL.le⟩,rfl⟩
  have hqL : J.lower ql ∈ U := hql.symm ▸ ⟨r₀,⟨le_rfl,hR.le⟩,rfl⟩
  have hqH : J.upper qh ∈ U := hqh.symm ▸ ⟨r₁,⟨hR.le,le_rfl⟩,rfl⟩
  let P : JordanStripRankCut J :=
    ⟨L,XL,pl,ph,(inL _ hpL).1,(inL _ hpL).2,(inLH _ hpH).1,(inLH _ hpH).2,
      hctL,hctH,hleft Lsub,hright Lsub⟩
  let Q : JordanStripRankCut J :=
    ⟨U,XU,ql,qh,(inU _ hqL).1,(inU _ hqL).2,(inUH _ hqH).1,(inUH _ hqH).2,
      hctUL,hctUH,hleft Usub,hright Usub⟩
  have hDis : Disjoint L U := by
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    obtain rfl := hf he
    exact not_le_of_gt hM (ht.1.trans hs.2)
  have hUd : U ⊆ R.closedDisk := by
    have h : U ⊆ XU.first.closedDisk ∩ XU.second.closedDisk := XU.closed_inter.symm ▸ subset_rfl
    exact fun z hz => XU.closed_union ▸ Or.inl (h hz).1
  have hUc : IsPreconnected U := isPreconnected_Icc.image _ f.continuous.continuousOn
  have hh := P.rank_consistent U hUd hUc hDis.symm ql qh hqL hqH
  refine ⟨P,Q,hDis,hGeom.symm,?_,?_⟩
  · rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨fun hp => (lt_irrefl _ (hp.trans h1)).elim,
        fun hp => (lt_irrefl _ (hp.trans h2)).elim⟩
    · exact ⟨fun _ => h2,fun _ => h1⟩
  · intro al ar bl br hal hbl ha hb
    have hl := W.leg_contact_points_match_graph_indices j a f hf himg l₁ r₀ hM hA al ar hal ha
    have hh := W.leg_contact_points_match_graph_indices j b f hf himg l₀ r₁
      (hL.trans (hM.trans hR)) hB bl br hbl hb
    exact ⟨hpl.trans hl.1,hql.trans hl.2,hph.trans hh.1,hqh.trans hh.2⟩



#print axioms DryWell.aligned_nested_leg_rank_cuts_labelled
/-- Reverse the orientation along the same physical half-row. The two
pieces and all the excluded-vertex properties are carried unchanged. -/
theorem DryWellRowHalf.reverse_half {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} {W : DryWell D T w}
    {i j k : Fin W.legCount} {o : Fin w} {left : Bool}
    (X : DryWellRowHalf W i j k o left) :
    ∃ Y : DryWellRowHalf W i j k o (!left),
      Y.first.start = X.second.finish ∧
      Y.first.finish = X.first.finish ∧
      Y.second.finish = X.first.start ∧
      Y.first.vertexSet = X.second.vertexSet ∧
      Y.second.vertexSet = X.first.vertexSet := by
  obtain ⟨P,hP,hPs,hPf,hPv,hPe⟩ := graphPath_reverse_exists X.second
  obtain ⟨Q,hQ,hQs,hQf,hQv,hQe⟩ := graphPath_reverse_exists X.first
  let Y : DryWellRowHalf W i j k o (!left) :=
    { first := P, second := Q, first_pos := hP.symm ▸ X.second_pos,
      second_pos := hQ.symm ▸ X.first_pos,
      joint := hPf.trans (X.joint.symm.trans hQs.symm),
      first_circle := hPe.symm ▸ X.second_circle,
      second_circle := hQe.symm ▸ X.first_circle,
      edges_disjoint := by rw [hPe,hQe]; exact X.edges_disjoint.symm,
      meet_only_joint := by rw [hPv,hQv,inter_comm,hPf,← X.joint]; exact X.meet_only_joint,
      contact_first := by rw [hPs]; cases left <;> exact X.contact_last,
      contact_middle := by rw [hPf,← X.joint]; exact X.contact_middle,
      contact_last := by rw [hQf]; cases left <;> exact X.contact_first,
      extra := by
        intro z hz hn
        apply X.extra z
        · rwa [hPv,hQv,union_comm] at hz
        · intro hz'
          apply hn
          rw [hPs,hPf,hQf,← X.joint]
          rcases hz' with h|h|h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Set.mem_singleton_iff.mp h) }
  exact ⟨Y,hPs,hPf.trans X.joint.symm,hQf,hPv,hQv⟩

/-- One exact physical row with the leading side anchored at a prescribed
outer leg vertex, and every nested contact named by its row parameter. -/
structure DryWellCoherentRow {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j k : Fin W.legCount)
    (o : Fin w) (early late : G.Vertex) where
  arc : Path (D.drawing.vertexPoint early) (D.drawing.vertexPoint late)
  arc_inj : Function.Injective arc
  arc_image : range arc = (W.cycles.circle o).disk.boundary ∩ W.ordinarySide i
  jL : UnitInterval
  jR : UnitInterval
  kL : UnitInterval
  kR : UnitInterval
  j_order : jL < jR
  k_order : kL < kR
  first : DryWellRowHalf W i j k o true
  second : DryWellRowHalf W i j k o false
  first_outer : first.first.start = early
  second_outer : second.second.finish = late
  first_middle : D.drawing.vertexPoint first.first.finish = arc jL
  second_middle : D.drawing.vertexPoint second.first.finish = arc jR
  first_inner : D.drawing.vertexPoint first.second.finish = arc kL
  second_inner : D.drawing.vertexPoint second.first.start = arc kR
  first_rank : ∀ v ∈ first.first.vertexSet ∪ first.second.vertexSet,
    ∃ t : UnitInterval, t ≤ kL ∧ arc t = D.drawing.vertexPoint v
  second_rank : ∀ v ∈ second.first.vertexSet ∪ second.second.vertexSet,
    ∃ t : UnitInterval, kR ≤ t ∧ arc t = D.drawing.vertexPoint v

/-- The real row can always be oriented with its source equal to the fixed
early contact of the enclosing leg; no arbitrary reorientation per layer
is allowed after this point. -/
theorem DryWell.coherent_row {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j k : Fin W.legCount) (o : Fin w)
    (hi : (W.level i).val < o.val) (hj : (W.level j).val < o.val) (hk : (W.level k).val < o.val)
    (hij : i ≠ j) (hjk : j ≠ k)
    (hSj : W.ordinarySide j ⊆ W.ordinarySide i)
    (hSk : W.ordinarySide k ⊆ W.ordinarySide j)
    (early late : G.Vertex) (_hne : early ≠ late)
    (houter : pathCycleVertices (W.leg i) (W.cycles.circle o).cycle = {early,late}) :
    Nonempty (DryWellCoherentRow W i j k o early late) := by
  classical
  obtain ⟨p,hp,himg,a,b,c,d,h₀,hab,hbc,hcd,hd,hI,_,_,P,Q,hPs,hPa,hPb,hQc,hQd,hQf,hPv,hQv⟩ :=
    W.horizontal_row_halves_with_contacts i j k o hi hj hk hij hjk hSj hSk
  have hpos : 0 < p.length := by omega
  have hh := (W.cycles.circle o).edges_local
  obtain ⟨f,hfi,hfim⟩ := D.drawing.drawn_path_arc p hpos (hp.trans hh)
  have ex (u : Fin (p.length+1)) : ∃ t : UnitInterval,
      f t = D.drawing.vertexPoint (p.vertex u) := by
    change _ ∈ range f
    exact hfim.symm ▸ Or.inl ⟨_,⟨u,rfl⟩,rfl⟩
  choose t ht using ex
  have hmono := D.drawing.graphPath_vertex_params_strictMono p (hp.trans hh) f hfi hfim t ht
  have hab' : t a < t d := hmono (hab.trans (hbc.trans hcd))
  have hbc' : t b < t c := hmono hbc
  have hpair : ({p.start,p.finish} : Set G.Vertex) = {early,late} := hI.symm.trans houter
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨hs,ht'⟩ | ⟨hs,ht'⟩
  · let g := f.cast (congrArg D.drawing.vertexPoint hs.symm) (congrArg D.drawing.vertexPoint ht'.symm)
    refine ⟨⟨g,hfi,hfim.trans himg,t a,t d,t b,t c,hab',hbc',P,Q,
      hPs.trans hs,hQf.trans ht',
      (congrArg D.drawing.vertexPoint hPa).trans (ht a).symm,
      (congrArg D.drawing.vertexPoint hQd).trans (ht d).symm,
      (congrArg D.drawing.vertexPoint hPb).trans (ht b).symm,
      (congrArg D.drawing.vertexPoint hQc).trans (ht c).symm,?_,?_⟩⟩
    · intro v hv
      obtain ⟨q,hq,hv'⟩ := hPv v hv
      exact ⟨t q,hmono.monotone hq,(ht q).trans (congrArg D.drawing.vertexPoint hv')⟩
    · intro v hv
      obtain ⟨q,hq,hv'⟩ := hQv v hv
      exact ⟨t q,hmono.monotone hq,(ht q).trans (congrArg D.drawing.vertexPoint hv')⟩
  · obtain ⟨P',hP's,hP'j,hP'f,hP'v,hP'w⟩ := Q.reverse_half
    obtain ⟨Q',hQ's,hQ'j,hQ'f,hQ'v,hQ'w⟩ := P.reverse_half
    let g := f.symm.cast (congrArg D.drawing.vertexPoint ht'.symm)
      (congrArg D.drawing.vertexPoint hs.symm)
    have h1 : unitInterval.symm (t d) < unitInterval.symm (t a) := by
      change 1 - (t d).val < 1 - (t a).val
      exact sub_lt_sub_left (show (t a).val < (t d).val from hab') (1:ℝ)
    have h2 : unitInterval.symm (t c) < unitInterval.symm (t b) := by
      change 1 - (t c).val < 1 - (t b).val
      exact sub_lt_sub_left (show (t b).val < (t c).val from hbc') (1:ℝ)
    have hF (u : Fin (p.length+1)) : g (unitInterval.symm (t u)) = D.drawing.vertexPoint (p.vertex u) := by
      change f (unitInterval.symm (unitInterval.symm (t u))) = _
      rw [unitInterval.symm_symm]
      exact ht u
    refine ⟨⟨g,hfi.comp unitInterval.symm_involutive.injective,
      (Path.symm_range f).trans (hfim.trans himg),
      unitInterval.symm (t d),unitInterval.symm (t a),unitInterval.symm (t c),unitInterval.symm (t b),
      h1,h2,P',Q',hP's.trans (hQf.trans ht'),hQ'f.trans (hPs.trans hs),
      (congrArg D.drawing.vertexPoint (hP'j.trans hQd)).trans (hF d).symm,
      (congrArg D.drawing.vertexPoint (hQ'j.trans hPa)).trans (hF a).symm,
      (congrArg D.drawing.vertexPoint (hP'f.trans hQc)).trans (hF c).symm,
      (congrArg D.drawing.vertexPoint (hQ's.trans hPb)).trans (hF b).symm,?_,?_⟩⟩
    · intro v hv
      rw [hP'v,hP'w,union_comm] at hv
      obtain ⟨q,hq,hv'⟩ := hQv v hv
      have hn : (t c).val ≤ (t q).val := hmono.monotone hq
      exact ⟨unitInterval.symm (t q),sub_le_sub_left hn (1:ℝ),
        (hF q).trans (congrArg D.drawing.vertexPoint hv')⟩
    · intro v hv
      rw [hQ'v,hQ'w,union_comm] at hv
      obtain ⟨q,hq,hv'⟩ := hPv v hv
      have hn : (t q).val ≤ (t b).val := hmono.monotone hq
      exact ⟨unitInterval.symm (t q),sub_le_sub_left hn (1:ℝ),
        (hF q).trans (congrArg D.drawing.vertexPoint hv')⟩

#print axioms DryWellRowHalf.reverse_half
#print axioms DryWell.coherent_row

/-- The actual strip between any two rows of the same globally oriented
row family. The row parameters are literally those already chosen in the
two coherent rows. -/
theorem DryWell.frame_of_coherent_rows {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i j k : Fin W.legCount) (a b : Fin w) (ha : (W.level i).val < a.val)
    (hab : a.val < b.val)
    (aL aR bL bR : Fin ((W.leg i).length+1))
    (haI : aL.val < aR.val) (hbI : bL.val < bR.val)
    (haC : ∀ u, (W.leg i).vertex u ∈ (W.cycles.circle a).cycle.vertexSet ↔ u = aL ∨ u = aR)
    (hbC : ∀ u, (W.leg i).vertex u ∈ (W.cycles.circle b).cycle.vertexSet ↔ u = bL ∨ u = bR)
    (A : DryWellCoherentRow W i j k a ((W.leg i).vertex aL) ((W.leg i).vertex aR))
    (B : DryWellCoherentRow W i j k b ((W.leg i).vertex bL) ((W.leg i).vertex bR)) :
    ∃ R : JordanDisk, ∃ J : JordanStripAlignedRows R,
      R.openDisk = openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ interior (W.ordinarySide i) ∧
      range J.lower = (W.cycles.circle a).disk.boundary ∩ W.ordinarySide i ∧
      range J.upper = (W.cycles.circle b).disk.boundary ∩ W.ordinarySide i ∧
      (range J.left ∪ range J.right =
        closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
        D.drawing.pathImage (W.leg i)) ∧
      (∀ t, J.lower t = A.arc t) ∧ (∀ t, J.upper t = B.arc t) := by
  obtain ⟨R,hRo,hRb⟩ := W.side_strip_boundary_exact i a b ha hab
  obtain ⟨f,hf,hImg,l₀,l₁,r₀,r₁,hL,hM,hR,hca,hcb,hside,_,_⟩ :=
    W.outer_strip_leg_exact i a b ha hab
  have hA := W.leg_contact_points_match_graph_indices i a f hf hImg l₁ r₀ hM hca aL aR haI haC
  have hB := W.leg_contact_points_match_graph_indices i b f hf hImg l₀ r₁
    (hL.trans (hM.trans hR)) hcb bL bR hbI hbC
  let J : JordanStripAlignedRows R :=
    { lowerStart := f l₁, lowerFinish := f r₀, upperStart := f l₀, upperFinish := f r₁
      lower := A.arc.cast hA.1 hA.2, upper := B.arc.cast hB.1 hB.2
      left := (f.subpath l₀ l₁).symm, right := f.subpath r₀ r₁
      lower_injective := A.arc_inj, upper_injective := B.arc_inj
      boundary_exact := by
        change R.boundary = (range A.arc ∪ range B.arc) ∪ _
        rw [Path.symm_range,f.range_subpath_of_le l₀ l₁ hL.le,
          f.range_subpath_of_le r₀ r₁ hR.le,← hside,A.arc_image,B.arc_image]
        rw [union_comm ((W.cycles.circle a).disk.boundary ∩ W.ordinarySide i)]
        exact hRb }
  refine ⟨R,J,hRo,A.arc_image,B.arc_image,?_,fun _ => rfl,fun _ => rfl⟩
  dsimp [J]
  rw [Path.symm_range,f.range_subpath_of_le l₀ l₁ hL.le,
    f.range_subpath_of_le r₀ r₁ hR.le,← hside]

/-- Compare the two contacts on each row. Once the smaller parameter on the
first row is labelled as an original arm, the smaller parameter on the
second row belongs to the same arm. -/
private theorem dryWell_rank_transfer
    {D : JordanDisk} {J : JordanStripAlignedRows D}
    (P Q : JordanStripRankCut J)
    (hRank : P.lo < Q.lo ↔ P.hi < Q.hi)
    (a₁ a₂ b₁ b₂ : UnitInterval) (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hA : ({J.lower a₁,J.lower a₂} : Set Plane) = {J.lower P.lo,J.lower Q.lo})
    (hB : ({J.upper b₁,J.upper b₂} : Set Plane) = {J.upper P.hi,J.upper Q.hi}) :
    (a₁ = P.lo ∧ a₂ = Q.lo ∧ b₁ = P.hi ∧ b₂ = Q.hi) ∨
      (a₁ = Q.lo ∧ a₂ = P.lo ∧ b₁ = Q.hi ∧ b₂ = P.hi) := by
  have ha' := Set.pair_eq_pair_iff.mp hA
  have hb' := Set.pair_eq_pair_iff.mp hB
  rcases ha' with h | h <;> rcases hb' with h' | h'
  · exact Or.inl ⟨J.lower_injective h.1,J.lower_injective h.2,J.upper_injective h'.1,J.upper_injective h'.2⟩
  · have hx := J.lower_injective h.1
    have hy := J.lower_injective h.2
    rw [hx,hy] at ha
    have hx' := J.upper_injective h'.1
    have hy' := J.upper_injective h'.2
    rw [hx',hy'] at hb
    exact (lt_irrefl _ ((hRank.mp ha).trans hb)).elim
  · have hx := J.lower_injective h.1
    have hy := J.lower_injective h.2
    rw [hx,hy] at ha
    have hx' := J.upper_injective h'.1
    have hy' := J.upper_injective h'.2
    rw [hx',hy'] at hb
    exact (lt_irrefl _ ((hRank.mpr hb).trans ha)).elim
  · exact Or.inr ⟨J.lower_injective h.1,J.lower_injective h.2,J.upper_injective h'.1,J.upper_injective h'.2⟩

#print axioms DryWell.frame_of_coherent_rows

/-- In two coherently oriented rows the first and last contact with a
particular nested leg belong to the same actual graph-path arms. -/
theorem DryWell.coherent_nested_rank {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i j k u : Fin W.legCount) (hiu : i ≠ u) (hsub : W.ordinarySide u ⊆ W.ordinarySide i)
    (a b : Fin w) (ha : (W.level i).val < a.val) (hua : (W.level u).val < a.val) (hab : a.val < b.val)
    (aL aR bL bR : Fin ((W.leg i).length+1))
    (haI : aL.val < aR.val) (hbI : bL.val < bR.val)
    (haC : ∀ t, (W.leg i).vertex t ∈ (W.cycles.circle a).cycle.vertexSet ↔ t = aL ∨ t = aR)
    (hbC : ∀ t, (W.leg i).vertex t ∈ (W.cycles.circle b).cycle.vertexSet ↔ t = bL ∨ t = bR)
    (A : DryWellCoherentRow W i j k a ((W.leg i).vertex aL) ((W.leg i).vertex aR))
    (B : DryWellCoherentRow W i j k b ((W.leg i).vertex bL) ((W.leg i).vertex bR))
    (α₁ α₂ β₁ β₂ : UnitInterval) (hα : α₁ < α₂) (hβ : β₁ < β₂)
    (hαL : A.arc α₁ ∈ D.drawing.pathImage (W.leg u))
    (hαR : A.arc α₂ ∈ D.drawing.pathImage (W.leg u))
    (hβL : B.arc β₁ ∈ D.drawing.pathImage (W.leg u))
    (hβR : B.arc β₂ ∈ D.drawing.pathImage (W.leg u))
    (al ar bl br : Fin ((W.leg u).length+1))
    (hal : al.val < ar.val) (hbl : bl.val < br.val)
    (hul : ∀ t, (W.leg u).vertex t ∈ (W.cycles.circle a).cycle.vertexSet ↔ t = al ∨ t = ar)
    (huh : ∀ t, (W.leg u).vertex t ∈ (W.cycles.circle b).cycle.vertexSet ↔ t = bl ∨ t = br) :
    (A.arc α₁ = D.drawing.vertexPoint ((W.leg u).vertex al) ∧
      A.arc α₂ = D.drawing.vertexPoint ((W.leg u).vertex ar) ∧
      B.arc β₁ = D.drawing.vertexPoint ((W.leg u).vertex bl) ∧
      B.arc β₂ = D.drawing.vertexPoint ((W.leg u).vertex br)) ∨
    (A.arc α₁ = D.drawing.vertexPoint ((W.leg u).vertex ar) ∧
      A.arc α₂ = D.drawing.vertexPoint ((W.leg u).vertex al) ∧
      B.arc β₁ = D.drawing.vertexPoint ((W.leg u).vertex br) ∧
      B.arc β₂ = D.drawing.vertexPoint ((W.leg u).vertex bl)) := by
  obtain ⟨R,J,hRo,hlo,hhi,hsid,hJA,hJB⟩ :=
    W.frame_of_coherent_rows i j k a b ha hab aL aR bL bR haI hbI haC hbC A B
  obtain ⟨P,Q,_,_,hRank,hlabels⟩ := W.aligned_nested_leg_rank_cuts_labelled
    i u hiu hsub a b hua hab R J hRo hlo hhi hsid
  obtain ⟨hPa,hQa,hPb,hQb⟩ := hlabels al ar bl br hal hbl hul huh
  have label (c : Fin w) (l r : Fin ((W.leg u).length+1))
      (hc : ∀ t, (W.leg u).vertex t ∈ (W.cycles.circle c).cycle.vertexSet ↔ t = l ∨ t = r)
      {p : Plane} (hpL : p ∈ D.drawing.pathImage (W.leg u))
      (hpC : p ∈ (W.cycles.circle c).disk.boundary) :
      p = D.drawing.vertexPoint ((W.leg u).vertex l) ∨
        p = D.drawing.vertexPoint ((W.leg u).vertex r) := by
    have hd : Disjoint (W.leg u).edgeSet (W.cycles.circle c).cycle.edgeSet :=
      (W.circle_edges_unused c).symm.mono_left (W.leg_edges_in_spanning u)
    rw [← (W.cycles.circle c).image_eq_boundary] at hpC
    have hp : p ∈ D.drawing.pathImage (W.leg u) ∩ D.drawing.cycleImage (W.cycles.circle c).cycle :=
      ⟨hpL,hpC⟩
    rw [drawing_path_cycle_inter_of_edge_disjoint _ _ _ hd] at hp
    obtain ⟨z,⟨⟨n,hn⟩,hz⟩,he⟩ := hp
    subst z
    rcases (hc n).mp hz with rfl | rfl
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  have hAc (s : UnitInterval) : A.arc s ∈ (W.cycles.circle a).disk.boundary :=
    (A.arc_image ▸ (show A.arc s ∈ range A.arc from ⟨s,rfl⟩)).1
  have hBc (s : UnitInterval) : B.arc s ∈ (W.cycles.circle b).disk.boundary :=
    (B.arc_image ▸ (show B.arc s ∈ range B.arc from ⟨s,rfl⟩)).1
  have hα₁ := label a al ar hul hαL (hAc α₁)
  have hα₂ := label a al ar hul hαR (hAc α₂)
  have hβ₁ := label b bl br huh hβL (hBc β₁)
  have hβ₂ := label b bl br huh hβR (hBc β₂)
  have hA' : ({J.lower α₁,J.lower α₂} : Set Plane) = {J.lower P.lo,J.lower Q.lo} := by
    rw [hJA,hJA,hPa,hQa]
    rcases hα₁ with h₁ | h₁ <;> rcases hα₂ with h₂ | h₂
    · exact (hα.ne (A.arc_inj (h₁.trans h₂.symm))).elim
    · rw [h₁,h₂]
    · rw [h₁,h₂,Set.pair_comm]
    · exact (hα.ne (A.arc_inj (h₁.trans h₂.symm))).elim
  have hB' : ({J.upper β₁,J.upper β₂} : Set Plane) = {J.upper P.hi,J.upper Q.hi} := by
    rw [hJB,hJB,hPb,hQb]
    rcases hβ₁ with h₁ | h₁ <;> rcases hβ₂ with h₂ | h₂
    · exact (hβ.ne (B.arc_inj (h₁.trans h₂.symm))).elim
    · rw [h₁,h₂]
    · rw [h₁,h₂,Set.pair_comm]
    · exact (hβ.ne (B.arc_inj (h₁.trans h₂.symm))).elim
  rcases dryWell_rank_transfer P Q hRank α₁ α₂ β₁ β₂ hα hβ hA' hB' with
    ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact Or.inl ⟨(hJA _).symm.trans (h₁ ▸ hPa), (hJA _).symm.trans (h₂ ▸ hQa),
      (hJB _).symm.trans (h₃ ▸ hPb), (hJB _).symm.trans (h₄ ▸ hQb)⟩
  · exact Or.inr ⟨(hJA _).symm.trans (h₁ ▸ hQa), (hJA _).symm.trans (h₂ ▸ hPa),
      (hJB _).symm.trans (h₃ ▸ hQb), (hJB _).symm.trans (h₄ ▸ hPb)⟩

#print axioms DryWell.coherent_nested_rank

/-- The contacts of one physical leg at the four selected levels, always
labelled by increasing original path index at each level. -/
structure DryWellNamedGridArms {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (u : Fin W.legCount)
    (level : Fin 4 → Fin w) where
  early : Fin 4 → Fin ((W.leg u).length+1)
  late : Fin 4 → Fin ((W.leg u).length+1)
  contact : ∀ r n, (W.leg u).vertex n ∈ (W.cycles.circle (level r)).cycle.vertexSet ↔
    n = early r ∨ n = late r
  early_before_late : ∀ r q, (early r).val < (late q).val
  early_order : StrictAnti early
  late_order : StrictMono late

theorem DryWell.named_grid_arms {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (u : Fin W.legCount)
    (level : Fin 4 → Fin w) (hlevel : StrictMono level)
    (hu : ∀ r, (W.level u).val < (level r).val) :
    Nonempty (DryWellNamedGridArms W u level) := by
  obtain ⟨t,_,l,r,hc,hm⟩ := W.arm_contact_indices u
  exact ⟨⟨fun n => l (level n) (hu n),fun n => r (level n) (hu n),
    fun n => (hc (level n) (hu n)).2.2,
    fun n q => (hc (level n) (hu n)).1.trans (hc (level q) (hu q)).2.1,
    fun n q hn => (hm (level n) (level q) (hu n) (hu q) (hlevel hn)).1,
    fun n q hn => (hm (level n) (level q) (hu n) (hu q) (hlevel hn)).2⟩⟩

namespace DryWellNamedGridArms

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex}
  {w : ℕ} {W : DryWell D T w} {u : Fin W.legCount} {level : Fin 4 → Fin w}
  (A : DryWellNamedGridArms W u level)

def arm (early : Bool) (q : Fin 4) : Fin ((W.leg u).length+1) :=
  if early then A.early q else A.late q

theorem arm_order (b : Bool) : StrictMono (A.arm b) ∨ StrictAnti (A.arm b) := by
  cases b
  · exact Or.inl A.late_order
  · exact Or.inr A.early_order

theorem arm_separated (b : Bool) :
    (∀ r q, (A.arm b r).val < (A.arm (!b) q).val) ∨
    (∀ r q, (A.arm (!b) q).val < (A.arm b r).val) := by
  cases b
  · exact Or.inr (fun r q => A.early_before_late q r)
  · exact Or.inl A.early_before_late

theorem arm_contact (b : Bool) (r : Fin 4) (t : Fin ((W.leg u).length+1)) :
    (W.leg u).vertex t ∈ (W.cycles.circle (level r)).cycle.vertexSet ↔
      t = A.arm b r ∨ t = A.arm (!b) r := by
  cases b
  · exact (A.contact r t).trans or_comm
  · exact A.contact r t

theorem pair_eq (r : Fin 4) :
    pathCycleVertices (W.leg u) (W.cycles.circle (level r)).cycle =
      {(W.leg u).vertex (A.early r),(W.leg u).vertex (A.late r)} := by
  ext v
  constructor
  · rintro ⟨⟨q,rfl⟩,hq⟩
    rcases (A.contact r q).mp hq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨_,rfl⟩,(A.contact r _).mpr (Or.inl rfl)⟩
    · exact ⟨⟨_,rfl⟩,(A.contact r _).mpr (Or.inr rfl)⟩

end DryWellNamedGridArms

/-- Transport matching to a distinguished reference row. If the two actual
vertices there belong to different arms, that same assignment extends to
all four physical rows. -/
private theorem dryWell_transport_coherent_pair {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (u : Fin W.legCount) (level : Fin 4 → Fin w) (A : DryWellNamedGridArms W u level)
    (leftVertex rightVertex : Fin 4 → G.Vertex)
    (hAgree : ∀ r : Fin 4, 0 < r.val →
      ∃ b : Bool,
        leftVertex 0 = (W.leg u).vertex (A.arm b 0) ∧
        rightVertex 0 = (W.leg u).vertex (A.arm (!b) 0) ∧
        leftVertex r = (W.leg u).vertex (A.arm b r) ∧
        rightVertex r = (W.leg u).vertex (A.arm (!b) r)) :
    ∃ b : Bool, ∀ r,
      leftVertex r = (W.leg u).vertex (A.arm b r) ∧
      rightVertex r = (W.leg u).vertex (A.arm (!b) r) := by
  obtain ⟨b,hbL,hbR,_,_⟩ := hAgree 1 (by decide)
  refine ⟨b,?_⟩
  intro r
  by_cases hr : r = 0
  · subst r; exact ⟨hbL,hbR⟩
  · obtain ⟨b',hb'L,_,hl,hr'⟩ := hAgree r (Nat.pos_of_ne_zero (fun h => hr (Fin.ext h)))
    have hidx := (W.leg u).vertex_injective (hbL.symm.trans hb'L)
    have hbe : b = b' := by
      cases b <;> cases b'
      · rfl
      · change A.late 0 = A.early 0 at hidx
        exact ((A.early_before_late 0 0).ne (congrArg Fin.val hidx.symm)).elim
      · change A.early 0 = A.late 0 at hidx
        exact ((A.early_before_late 0 0).ne (congrArg Fin.val hidx)).elim
      · rfl
    subst b'
    exact ⟨hl,hr'⟩

#print axioms DryWell.named_grid_arms
#print axioms DryWellNamedGridArms.pair_eq

/-- Both actual four-row grids have coherent original path indices on all
three columns, with row orientations fixed by the first/last contacts of
the enclosing leg. -/
theorem DryWell.coherent_grid_arm_seeds_and_rows {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j k : Fin W.legCount)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hSj : W.ordinarySide j ⊆ W.ordinarySide i)
    (hSk : W.ordinarySide k ⊆ W.ordinarySide j)
    (level : Fin 4 → Fin w) (hLevel : StrictMono level)
    (hLevelI : ∀ r, (W.level i).val < (level r).val)
    (hLevelJ : ∀ r, (W.level j).val < (level r).val)
    (hLevelK : ∀ r, (W.level k).val < (level r).val)
    (hLevelBound : ∀ r, (level r).val ≤ (W.level i).val + 6) :
    ∃ I : DryWellNamedGridArms W i level, ∃ K : DryWellNamedGridArms W k level,
    ∃ row : ∀ r : Fin 4, DryWellCoherentRow W i j k (level r)
      ((W.leg i).vertex (I.early r)) ((W.leg i).vertex (I.late r)),
    ∃ F : DryWellGridArmSeed W i j k true, ∃ E : DryWellGridArmSeed W i j k false,
    ∃ kFlag : Bool,
      (∀ r, (row r).first.second.finish = (W.leg k).vertex (K.arm kFlag r) ∧
        (row r).second.first.start = (W.leg k).vertex (K.arm (!kFlag) r)) ∧
      (∀ r, (F.row r).first = (row r).first.first ∧
        (F.row r).second = (row r).first.second ∧
        (E.row r).first = (row r).second.first ∧
        (E.row r).second = (row r).second.second) := by
  classical
  obtain ⟨I⟩ := W.named_grid_arms i level hLevel hLevelI
  obtain ⟨J⟩ := W.named_grid_arms j level hLevel hLevelJ
  obtain ⟨K⟩ := W.named_grid_arms k level hLevel hLevelK
  have rows (r : Fin 4) : Nonempty (DryWellCoherentRow W i j k (level r)
      ((W.leg i).vertex (I.early r)) ((W.leg i).vertex (I.late r))) :=
    W.coherent_row i j k (level r) (hLevelI r) (hLevelJ r) (hLevelK r) hij hjk hSj hSk _ _
      (fun h => (I.early_before_late r r).ne (congrArg Fin.val ((W.leg i).vertex_injective h)))
      (I.pair_eq r)
  let row (r : Fin 4) := Classical.choice (rows r)
  have propJ (r : Fin 4) (hr : 0 < r.val) :
      ∃ b : Bool,
        (row 0).first.first.finish = (W.leg j).vertex (J.arm b 0) ∧
        (row 0).second.first.finish = (W.leg j).vertex (J.arm (!b) 0) ∧
        (row r).first.first.finish = (W.leg j).vertex (J.arm b r) ∧
        (row r).second.first.finish = (W.leg j).vertex (J.arm (!b) r) := by
    have h (q : Fin 4) :
        (row q).arc (row q).jL ∈ D.drawing.pathImage (W.leg j) ∧
        (row q).arc (row q).jR ∈ D.drawing.pathImage (W.leg j) := by
      rw [← (row q).first_middle,← (row q).second_middle]
      exact ⟨Or.inl ⟨_,(row q).first.contact_middle,rfl⟩,Or.inl ⟨_,(row q).second.contact_middle,rfl⟩⟩
    have hx := W.coherent_nested_rank i j k j hij hSj (level 0) (level r) (hLevelI 0)
      (hLevelJ 0) (hLevel (show (0 : Fin 4) < r from hr)) (I.early 0) (I.late 0) (I.early r) (I.late r)
      (I.early_before_late 0 0) (I.early_before_late r r) (I.contact 0) (I.contact r)
      (row 0) (row r) (row 0).jL (row 0).jR (row r).jL (row r).jR
      (row 0).j_order (row r).j_order (h 0).1 (h 0).2 (h r).1 (h r).2
      (J.early 0) (J.late 0) (J.early r) (J.late r) (J.early_before_late 0 0) (J.early_before_late r r)
      (J.contact 0) (J.contact r)
    have tr (q : Fin 4) :
        D.drawing.vertexPoint (row q).first.first.finish = (row q).arc (row q).jL ∧
        D.drawing.vertexPoint (row q).second.first.finish = (row q).arc (row q).jR :=
      ⟨(row q).first_middle,(row q).second_middle⟩
    rcases hx with ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩
    · exact ⟨true,D.drawing.vertex_injective ((tr 0).1.trans ha),
        D.drawing.vertex_injective ((tr 0).2.trans hb),
        D.drawing.vertex_injective ((tr r).1.trans hc),
        D.drawing.vertex_injective ((tr r).2.trans hd)⟩
    · exact ⟨false,D.drawing.vertex_injective ((tr 0).1.trans ha),
        D.drawing.vertex_injective ((tr 0).2.trans hb),
        D.drawing.vertex_injective ((tr r).1.trans hc),
        D.drawing.vertex_injective ((tr r).2.trans hd)⟩
  have propK (r : Fin 4) (hr : 0 < r.val) :
      ∃ b : Bool,
        (row 0).first.second.finish = (W.leg k).vertex (K.arm b 0) ∧
        (row 0).second.first.start = (W.leg k).vertex (K.arm (!b) 0) ∧
        (row r).first.second.finish = (W.leg k).vertex (K.arm b r) ∧
        (row r).second.first.start = (W.leg k).vertex (K.arm (!b) r) := by
    have h (q : Fin 4) :
        (row q).arc (row q).kL ∈ D.drawing.pathImage (W.leg k) ∧
        (row q).arc (row q).kR ∈ D.drawing.pathImage (W.leg k) := by
      rw [← (row q).first_inner,← (row q).second_inner]
      exact ⟨Or.inl ⟨_,(row q).first.contact_last,rfl⟩,Or.inl ⟨_,(row q).second.contact_first,rfl⟩⟩
    have hx := W.coherent_nested_rank i j k k hik (hSk.trans hSj) (level 0) (level r) (hLevelI 0)
      (hLevelK 0) (hLevel (show (0 : Fin 4) < r from hr)) (I.early 0) (I.late 0) (I.early r) (I.late r)
      (I.early_before_late 0 0) (I.early_before_late r r) (I.contact 0) (I.contact r)
      (row 0) (row r) (row 0).kL (row 0).kR (row r).kL (row r).kR
      (row 0).k_order (row r).k_order (h 0).1 (h 0).2 (h r).1 (h r).2
      (K.early 0) (K.late 0) (K.early r) (K.late r) (K.early_before_late 0 0) (K.early_before_late r r)
      (K.contact 0) (K.contact r)
    have tr (q : Fin 4) :
        D.drawing.vertexPoint (row q).first.second.finish = (row q).arc (row q).kL ∧
        D.drawing.vertexPoint (row q).second.first.start = (row q).arc (row q).kR :=
      ⟨(row q).first_inner,(row q).second_inner⟩
    rcases hx with ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩
    · exact ⟨true,D.drawing.vertex_injective ((tr 0).1.trans ha),
        D.drawing.vertex_injective ((tr 0).2.trans hb),
        D.drawing.vertex_injective ((tr r).1.trans hc),
        D.drawing.vertex_injective ((tr r).2.trans hd)⟩
    · exact ⟨false,D.drawing.vertex_injective ((tr 0).1.trans ha),
        D.drawing.vertex_injective ((tr 0).2.trans hb),
        D.drawing.vertex_injective ((tr r).1.trans hc),
        D.drawing.vertex_injective ((tr r).2.trans hd)⟩
  obtain ⟨jFlag,hJ⟩ := dryWell_transport_coherent_pair W j level J
    (fun r => (row r).first.first.finish) (fun r => (row r).second.first.finish) propJ
  obtain ⟨kFlag,hK⟩ := dryWell_transport_coherent_pair W k level K
    (fun r => (row r).first.second.finish) (fun r => (row r).second.first.start) propK
  let legs (left : Bool) : Fin 3 → Fin W.legCount :=
    if left then ![i,j,k] else ![k,j,i]
  let flag (left : Bool) : Fin 3 → Bool :=
    if left then ![true,jFlag,kFlag] else ![!kFlag,!jFlag,false]
  have legs_inj (b : Bool) : Function.Injective (legs b) := by
    intro c d he
    cases b <;> fin_cases c <;> fin_cases d <;> simp [legs] at he ⊢ <;>
      all_goals first | exact (hij he).elim | exact (hij he.symm).elim |
        exact (hjk he).elim | exact (hjk he.symm).elim |
        exact (hik he).elim | exact (hik he.symm).elim
  let dataFalse (c : Fin 3) : DryWellNamedGridArms W (legs false c) level := by
    refine Fin.cases ?_ (fun c => ?_) c
    · exact K
    · refine Fin.cases ?_ (fun c => ?_) c
      · exact J
      · refine Fin.cases ?_ (fun c => c.elim0) c
        exact I
  let dataTrue (c : Fin 3) : DryWellNamedGridArms W (legs true c) level := by
    refine Fin.cases ?_ (fun c => ?_) c
    · exact I
    · refine Fin.cases ?_ (fun c => ?_) c
      · exact J
      · refine Fin.cases ?_ (fun c => c.elim0) c
        exact K
  let data : (b : Bool) → (c : Fin 3) → DryWellNamedGridArms W (legs b c) level
    | false,c => dataFalse c
    | true,c => dataTrue c
  let selectedRow : (b : Bool) → (r : Fin 4) → DryWellRowHalf W i j k (level r) b
    | false,r => (row r).second
    | true,r => (row r).first
  let seed (b : Bool) : DryWellGridArmSeed W i j k b :=
    { level := level, level_injective := hLevel.injective, level_le := hLevelBound
      row := selectedRow b
      leg := legs b, leg_injective := legs_inj b
      idx := fun c => (data b c).arm (flag b c)
      other := fun c => (data b c).arm (!(flag b c))
      contact_exact := fun c => (data b c).arm_contact (flag b c)
      one_arm := fun c => (data b c).arm_separated (flag b c)
      arm_order := fun c => (data b c).arm_order (flag b c)
      first_start := by
        intro r
        cases b
        · exact (hK r).2
        · exact (row r).first_outer
      first_finish := by
        intro r
        cases b
        · exact (hJ r).2
        · exact (hJ r).1
      second_finish := by
        intro r
        cases b
        · exact (row r).second_outer
        · exact (hK r).1 }
  exact ⟨I,K,row,seed true,seed false,kFlag,hK,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

/-- Both coherent seeds, forgetting the row association certificate only
when it is not needed for lateral witness transport. -/
theorem DryWell.coherent_grid_arm_seeds {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j k : Fin W.legCount)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hSj : W.ordinarySide j ⊆ W.ordinarySide i)
    (hSk : W.ordinarySide k ⊆ W.ordinarySide j)
    (level : Fin 4 → Fin w) (hLevel : StrictMono level)
    (hLevelI : ∀ r, (W.level i).val < (level r).val)
    (hLevelJ : ∀ r, (W.level j).val < (level r).val)
    (hLevelK : ∀ r, (W.level k).val < (level r).val)
    (hLevelBound : ∀ r, (level r).val ≤ (W.level i).val + 6) :
    Nonempty (DryWellGridArmSeed W i j k true × DryWellGridArmSeed W i j k false) := by
  obtain ⟨_,_,_,F,E,_,_,_⟩ := W.coherent_grid_arm_seeds_and_rows i j k hij hjk hik hSj hSk
    level hLevel hLevelI hLevelJ hLevelK hLevelBound
  exact ⟨⟨F,E⟩⟩

/-- The two genuine physical row/column grids, with no coherence hypotheses
left over. The remaining step toward the full seven-layer theorem concerns
independence of their extra-contact witnesses, not the grid construction. -/
theorem DryWell.coherent_side_grids {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j k : Fin W.legCount)
    (hij : (W.level j).val = (W.level i).val + 1)
    (hjk : (W.level k).val = (W.level j).val + 1)
    (hSj : W.ordinarySide j ⊆ W.ordinarySide i)
    (hSk : W.ordinarySide k ⊆ W.ordinarySide j)
    (hroom : (W.level i).val + 7 < w) :
    Nonempty (DryWellSideGrid W i j k × DryWellSideGrid W i j k) := by
  let level (r : Fin 4) : Fin w := ⟨(W.level i).val + 3 + r.val,by have := r.isLt; omega⟩
  have h₁ : i ≠ j := by rintro rfl; omega
  have h₂ : j ≠ k := by rintro rfl; omega
  have h₃ : i ≠ k := by rintro rfl; omega
  obtain ⟨F,E⟩ := W.coherent_grid_arm_seeds i j k h₁ h₂ h₃ hSj hSk level
    (by intro r q h; change (W.level i).val+3+r.val < (W.level i).val+3+q.val; exact Nat.add_lt_add_left h _)
    (by intro r; change _ < (W.level i).val+3+r.val; omega)
    (by intro r; change _ < (W.level i).val+3+r.val; omega)
    (by intro r; change _ < (W.level i).val+3+r.val; omega)
    (by intro r; change (W.level i).val+3+r.val ≤ _; have := r.isLt; omega)
  obtain ⟨A⟩ := F.sideGrid
  obtain ⟨B⟩ := E.sideGrid
  exact ⟨⟨A,B⟩⟩

#print axioms DryWell.coherent_grid_arm_seeds
#print axioms DryWell.coherent_side_grids

/-- One physically selected witness arm stays in the closed strip from its
given lower circle contact up to an actual upper-circle contact. At the
top circle the two arms meet tangentially; the sole boundary contact still
permits taking either outward arm. -/
theorem DryWell.witness_arm_interval {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (u : Fin W.legCount) (a b : Fin w)
    (hua : (W.level u).val ≤ a.val) (hab : a.val < b.val)
    (p : Plane) (hpL : p ∈ D.drawing.pathImage (W.leg u))
    (hpC : p ∈ (W.cycles.circle a).disk.boundary) :
    ∃ X : Set Plane, IsPreconnected X ∧ p ∈ X ∧
      X ⊆ closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
        D.drawing.pathImage (W.leg u) ∧
      (X ∩ (W.cycles.circle b).disk.boundary).Nonempty := by
  by_cases hlt : (W.level u).val < a.val
  · obtain ⟨f,_,hImg,l₀,l₁,r₀,r₁,hL,_,hR,hA,hB,hExact,_,_⟩ :=
      W.outer_strip_leg_exact u a b hlt hab
    obtain ⟨t,ht⟩ : p ∈ range f := hImg.symm ▸ hpL
    rw [← ht] at hpC
    rcases (hA t).mp hpC with h | h
    · refine ⟨f '' Icc l₀ l₁,isPreconnected_Icc.image _ f.continuous.continuousOn,
        ⟨l₁,⟨hL.le,le_rfl⟩,(congrArg f h).symm.trans ht⟩,
        hExact.symm ▸ subset_union_left,?_⟩
      exact ⟨f l₀,⟨l₀,⟨le_rfl,hL.le⟩,rfl⟩,(hB _).mpr (Or.inl rfl)⟩
    · refine ⟨f '' Icc r₀ r₁,isPreconnected_Icc.image _ f.continuous.continuousOn,
        ⟨r₀,⟨le_rfl,hR.le⟩,(congrArg f h).symm.trans ht⟩,
        hExact.symm ▸ subset_union_right,?_⟩
      exact ⟨f r₁,⟨r₁,⟨hR.le,le_rfl⟩,rfl⟩,(hB _).mpr (Or.inr rfl)⟩
  · have ha : a = W.level u := Fin.ext (by omega)
    subst a
    obtain ⟨f,hf,hImg,t,ht,l,r,hc,_⟩ := W.arm_contact_parameters u
    let A := (W.cycles.circle (W.level u)).disk
    let B := (W.cycles.circle b).disk
    let hb := hab
    have hA : ∀ s, f s ∈ A.boundary ↔ s = t := by
      intro s
      constructor
      · intro hs
        obtain ⟨v,hv⟩ := Set.ncard_eq_one.mp (W.top_contact u)
        have hd : Disjoint (W.leg u).edgeSet (W.cycles.circle (W.level u)).cycle.edgeSet :=
          (W.circle_edges_unused (W.level u)).symm.mono_left (W.leg_edges_in_spanning u)
        have hContact : range f ∩ A.boundary = {D.drawing.vertexPoint v} := by
          rw [hImg,show A = (W.cycles.circle (W.level u)).disk from rfl,
            ← (W.cycles.circle (W.level u)).image_eq_boundary,
            drawing_path_cycle_inter_of_edge_disjoint _ _ _ hd]
          change D.drawing.vertexPoint '' pathCycleVertices (W.leg u) (W.cycles.circle (W.level u)).cycle = _
          rw [hv,image_singleton]
        have hs' : f s ∈ range f ∩ A.boundary := ⟨⟨s,rfl⟩,hs⟩
        have ht' : f t ∈ range f ∩ A.boundary := ⟨⟨t,rfl⟩,ht⟩
        rw [hContact] at hs' ht'
        exact hf ((mem_singleton_iff.mp hs').trans (mem_singleton_iff.mp ht').symm)
      · rintro rfl
        exact ht
    have hout (c : Fin w) {x : Plane} (hx : x ∈ D.disk.boundary) :
        x ∉ (W.cycles.circle c).disk.closedDisk := by
      intro h
      rw [D.disk.boundary_eq_closed_sdiff_open] at hx
      exact hx.2 (W.cycles_strictly_inside c h)
    have ht0 : (0 : UnitInterval) < t := by
      refine lt_of_le_of_ne t.property.1 ?_
      intro he
      have hh := (hA 0).mpr he
      rw [f.source,A.boundary_eq_closed_sdiff_open] at hh
      exact hout _ (W.leg_start_on_boundary u) hh.1
    have hleft (s : UnitInterval) (hs : s < t) : f s ∉ A.closedDisk := by
      let Y := f '' Iio t
      have hY : IsPreconnected Y := isPreconnected_Iio.image _ f.continuous.continuousOn
      have hdis : Disjoint Y A.boundary := by
        apply disjoint_left.mpr
        rintro _ ⟨q,hq,rfl⟩ hh
        exact (ne_of_lt hq) ((hA _).mp hh)
      exact A.connected_avoids_boundary_outside Y hY hdis
        ⟨_,⟨0,ht0,f.source⟩,hout _ (W.leg_start_on_boundary u)⟩ ⟨s,hs,rfl⟩
    have htb : f t ∈ B.openDisk := by
      apply W.cycles.nesting _ _ hab
      rw [A.boundary_eq_closed_sdiff_open] at ht
      exact ht.1
    have hB := B.path_sides_of_two_contacts f (l b hb) (r b hb) t
      (hc b hb).1 (hc b hb).2.1 (hout _ (W.leg_start_on_boundary u))
      (hout _ (W.leg_finish_on_boundary u)) htb (hc b hb).2.2
    obtain ⟨s,hs⟩ : p ∈ range f := hImg.symm ▸ hpL
    have hst : s = t := (hA s).mp (hs.symm ▸ hpC)
    subst s
    let q := l b hb
    have hq : f q ∈ B.boundary := ((hc b hb).2.2 q).mpr (Or.inl rfl)
    refine ⟨f '' Icc q t,isPreconnected_Icc.image _ f.continuous.continuousOn,
      ⟨t,⟨(hc b hb).1.le,le_rfl⟩,hs⟩,?_,⟨f q,⟨q,⟨le_rfl,(hc b hb).1.le⟩,rfl⟩,hq⟩⟩
    rintro z ⟨s,⟨hsq,hst⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,hImg ▸ ⟨s,rfl⟩⟩
    · by_contra hn
      rcases (hB.2 s).mp hn with h|h
      · exact not_lt_of_ge hsq h
      · exact not_lt_of_ge (hst.trans (hc b hb).2.1.le) h
    · by_cases he : s = t
      · subst s
        rw [A.boundary_eq_closed_sdiff_open] at ht
        exact ht.2
      · intro ho
        apply hleft s (lt_of_le_of_ne hst he)
        obtain ⟨z,_,hz⟩ := ho
        exact ⟨z,hz⟩

#print axioms DryWell.witness_arm_interval

/-- The witness arm cannot change rank across the enclosing leg's strip.
The selected comparator is an actual arm of the inner leg. This also
covers a witness encountered at its singleton top contact. -/
theorem DryWell.rank_transport_witness {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i k u : Fin W.legCount) (hiu : i ≠ u) (hku : k ≠ u)
    (hsub : W.ordinarySide u ⊆ W.ordinarySide i)
    (a b : Fin w) (hua : (W.level u).val ≤ a.val) (hab : a.val < b.val)
    (R : JordanDisk) (J : JordanStripAlignedRows R)
    (hRo : R.openDisk = openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩ interior (W.ordinarySide i))
    (hlo : range J.lower = (W.cycles.circle a).disk.boundary ∩ W.ordinarySide i)
    (hhi : range J.upper = (W.cycles.circle b).disk.boundary ∩ W.ordinarySide i)
    (P : JordanStripRankCut J)
    (hP : P.carrier ⊆ closedAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∩
      D.drawing.pathImage (W.leg k))
    (t : UnitInterval) (ht : J.lower t ∈ D.drawing.pathImage (W.leg u)) :
    ∃ q : UnitInterval, J.upper q ∈ D.drawing.pathImage (W.leg u) ∧
      ((t < P.lo ∧ q < P.hi) ∨ (P.lo < t ∧ P.hi < q)) := by
  let A := (W.cycles.circle a).disk
  let B := (W.cycles.circle b).disk
  have hta : J.lower t ∈ A.boundary :=
    (hlo ▸ (show J.lower t ∈ range J.lower from ⟨t,rfl⟩)).1
  have hUL : D.drawing.pathImage (W.leg u) ⊆ W.ordinarySide i := by
    obtain ⟨Z,_,_,hZ,hZB,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk u
    have hbor : D.drawing.pathImage (W.leg u) ⊆ Z.boundary := hZB ▸ subset_union_right
    have hbc : Z.boundary ⊆ Z.closedDisk := by rw [Z.boundary_eq_closed_sdiff_open]; exact sdiff_subset
    exact hbor.trans (hbc.trans (hZ ▸ hsub))
  have hBound (p : Plane) (ho : p ∈ D.disk.openDisk) : p ∉ D.disk.boundary := by
    rw [D.disk.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 ho
  have hInt (v : Fin W.legCount) (p : Plane) (ho : p ∈ D.disk.openDisk)
      (hp : p ∈ D.drawing.pathImage (W.leg v)) :
      p ∈ D.drawing.pathInterior (W.leg v) := by
    refine ⟨hp,?_⟩
    rintro (h|h)
    · exact hBound p ho ((show p = _ from h).symm ▸ W.leg_start_on_boundary v)
    · exact hBound p ho ((Set.mem_singleton_iff.mp h).symm ▸ W.leg_finish_on_boundary v)
  obtain ⟨X,hX,htX,hXs,⟨z,hzX,hzB⟩⟩ := W.witness_arm_interval u a b hua hab _ ht hta
  have hXinside (p : Plane) (hp : p ∈ X) : p ∈ D.disk.openDisk :=
    W.cycles_strictly_inside b (hXs hp).1.1
  have hXdis (v : Fin W.legCount) (hvu : v ≠ u) :
      Disjoint X (D.drawing.pathImage (W.leg v)) := by
    apply Set.disjoint_left.mpr
    intro p hp hu
    exact Set.disjoint_left.mp (W.legs_internally_disjoint v u hvu)
      (hInt v p (hXinside p hp) hu) (hInt u p (hXinside p hp) (hXs hp).2)
  have hXD : X ⊆ R.closedDisk := by
    intro p hp
    have hu := hXs hp
    have ho := hUL hu.2
    by_cases hb : p ∈ B.boundary
    · have hh : p ∈ range J.upper := hhi.symm ▸ ⟨hb,ho⟩
      have hb : p ∈ R.boundary := J.boundary_exact ▸ Or.inl (Or.inr hh)
      rw [R.boundary_eq_closed_sdiff_open] at hb
      exact hb.1
    · by_cases ha : p ∈ A.boundary
      · have hh : p ∈ range J.lower := hlo.symm ▸ ⟨ha,ho⟩
        have hb : p ∈ R.boundary := J.boundary_exact ▸ Or.inl (Or.inl hh)
        rw [R.boundary_eq_closed_sdiff_open] at hb
        exact hb.1
      · have hob : p ∈ B.openDisk := by
          by_contra hn
          exact hb (B.boundary_eq_closed_sdiff_open.symm ▸ ⟨hu.1.1,hn⟩)
        have hoa : p ∉ A.closedDisk := by
          intro hh
          exact ha (A.boundary_eq_closed_sdiff_open.symm ▸ ⟨hh,hu.1.2⟩)
        have hj := W.interior_of_side_point_off_leg i (hXinside p hp) ho
          (fun h => Set.disjoint_left.mp (hXdis i hiu) hp h)
        have hR : p ∈ R.openDisk := hRo.symm ▸ ⟨⟨hob,hoa⟩,hj⟩
        obtain ⟨q,_,hq⟩ := hR
        exact ⟨q,hq⟩
  have hz : z ∈ range J.upper := hhi.symm ▸ ⟨hzB,hUL (hXs hzX).2⟩
  obtain ⟨q,rfl⟩ := hz
  have hd : Disjoint X P.carrier :=
    (hXdis k hku).mono_right (hP.trans inter_subset_right)
  exact ⟨q,(hXs hzX).2,P.rank_consistent X hXD hX hd t q htX hzX⟩

#print axioms DryWell.rank_transport_witness

theorem DryWell.coherent_row_transport_witness {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i j k u : Fin W.legCount) (hik : i ≠ k) (hiu : i ≠ u) (hku : k ≠ u)
    (hsubk : W.ordinarySide k ⊆ W.ordinarySide i) (hsubu : W.ordinarySide u ⊆ W.ordinarySide i)
    (a b : Fin w) (ha : (W.level i).val < a.val) (hka : (W.level k).val < a.val)
    (hua : (W.level u).val ≤ a.val) (hab : a.val < b.val)
    (aL aR bL bR : Fin ((W.leg i).length+1))
    (haI : aL.val < aR.val) (hbI : bL.val < bR.val)
    (haC : ∀ t, (W.leg i).vertex t ∈ (W.cycles.circle a).cycle.vertexSet ↔ t = aL ∨ t = aR)
    (hbC : ∀ t, (W.leg i).vertex t ∈ (W.cycles.circle b).cycle.vertexSet ↔ t = bL ∨ t = bR)
    (A : DryWellCoherentRow W i j k a ((W.leg i).vertex aL) ((W.leg i).vertex aR))
    (B : DryWellCoherentRow W i j k b ((W.leg i).vertex bL) ((W.leg i).vertex bR))
    (al ar bl br : Fin ((W.leg k).length+1))
    (hal : al.val < ar.val) (hbl : bl.val < br.val)
    (hkl : ∀ t, (W.leg k).vertex t ∈ (W.cycles.circle a).cycle.vertexSet ↔ t = al ∨ t = ar)
    (hkh : ∀ t, (W.leg k).vertex t ∈ (W.cycles.circle b).cycle.vertexSet ↔ t = bl ∨ t = br)
    (α β : UnitInterval) (flag : Bool)
    (hα : A.arc α = D.drawing.vertexPoint ((W.leg k).vertex (if flag then al else ar)))
    (hβ : B.arc β = D.drawing.vertexPoint ((W.leg k).vertex (if flag then bl else br)))
    (t : UnitInterval) (ht : A.arc t ∈ D.drawing.pathImage (W.leg u)) :
    ∃ q : UnitInterval, B.arc q ∈ D.drawing.pathImage (W.leg u) ∧
      ((t < α ∧ q < β) ∨ (α < t ∧ β < q)) := by
  obtain ⟨R,J,hRo,hlo,hhi,hsid,hJA,hJB⟩ :=
    W.frame_of_coherent_rows i j k a b ha hab aL aR bL bR haI hbI haC hbC A B
  obtain ⟨P,Q,_,hUnion,_,hlabel⟩ := W.aligned_nested_leg_rank_cuts_labelled i k hik hsubk
    a b hka hab R J hRo hlo hhi hsid
  obtain ⟨hPa,hQa,hPb,hQb⟩ := hlabel al ar bl br hal hbl hkl hkh
  let C := if flag then P else Q
  have heA : C.lo = α := by
    apply J.lower_injective
    rw [hJA α,hα]
    cases flag
    · exact hQa
    · exact hPa
  have heB : C.hi = β := by
    apply J.upper_injective
    rw [hJB β,hβ]
    cases flag
    · exact hQb
    · exact hPb
  have hsubC : C.carrier ⊆ closedAnnulus (W.cycles.circle b).disk
      (W.cycles.circle a).disk ∩ D.drawing.pathImage (W.leg k) := by
    rw [← hUnion]
    cases flag
    · exact subset_union_right
    · exact subset_union_left
  have hht : J.lower t ∈ D.drawing.pathImage (W.leg u) := hJA t ▸ ht
  obtain ⟨q,hq,hr⟩ := W.rank_transport_witness i k u hiu hku hsubu a b hua hab R J
    hRo hlo hhi C hsubC t hht
  rw [heA,heB] at hr
  exact ⟨q,hJB q ▸ hq,hr⟩

private theorem dryWell_interior_vertex_unique_leg {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (u v : Fin W.legCount) (z : G.Vertex)
    (hz : D.drawing.vertexPoint z ∈ D.disk.openDisk)
    (hu : z ∈ (W.leg u).vertexSet) (hv : z ∈ (W.leg v).vertexSet) : u = v := by
  by_contra h
  have int (k : Fin W.legCount) (hk : z ∈ (W.leg k).vertexSet) :
      D.drawing.vertexPoint z ∈ D.drawing.pathInterior (W.leg k) := by
    refine ⟨Or.inl ⟨z,hk,rfl⟩,?_⟩
    intro hh
    have hb : D.drawing.vertexPoint z ∈ D.disk.boundary := by
      rcases hh with hh | hh
      · exact (show D.drawing.vertexPoint z = _ from hh).symm ▸ W.leg_start_on_boundary k
      · exact (mem_singleton_iff.mp hh).symm ▸ W.leg_finish_on_boundary k
    rw [D.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hz
  exact Set.disjoint_left.mp (W.legs_internally_disjoint u v h) (int u hu) (int v hv)

private theorem dryWell_leg_subset_side_closure {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (u : Fin W.legCount) :
    D.drawing.pathImage (W.leg u) ⊆ closure (interior (W.ordinarySide u)) := by
  obtain ⟨A,_,_,hA,hAB,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk u
  rw [hA,A.interior_closedDisk_eq_openDisk,A.closure_openDisk]
  have h : D.drawing.pathImage (W.leg u) ⊆ A.boundary := hAB ▸ subset_union_right
  rw [A.boundary_eq_closed_sdiff_open] at h
  exact h.trans sdiff_subset

#print axioms DryWell.coherent_row_transport_witness

private theorem dryWell_extra_in_horizontal {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    {W : DryWell D T w} {i j k : Fin W.legCount} (F : DryWellSideGrid W i j k)
    (v : G.Vertex) (hv : v ∈ F.mesh.vertices) (hn : v ∉ F.mesh.columnVertices) :
    ∃ r : Fin 4, v ∈ (F.mesh.segment (.horizontal r 0)).vertexSet ∪
      (F.mesh.segment (.horizontal r 1)).vertexSet := by
  obtain ⟨s,hs⟩ := hv
  cases s with
  | vertical r c => exact (hn ⟨r,c,hs⟩).elim
  | horizontal r c =>
    fin_cases c
    · exact ⟨r,Or.inl hs⟩
    · exact ⟨r,Or.inr hs⟩

/-- Exact two-side grid statement. In addition to building both geometrically
coherent grids, transport each possible extra contact to the common outer
row before proving that the two witness legs have disjoint side interiors. -/
theorem DryWell.two_side_grids_closed {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j k : Fin W.legCount)
    (hij : (W.level j).val = (W.level i).val + 1)
    (hjk : (W.level k).val = (W.level j).val + 1)
    (hsubj : W.ordinarySide j ⊂ W.ordinarySide i)
    (hsubk : W.ordinarySide k ⊂ W.ordinarySide j)
    (hroom : (W.level i).val + 7 < w) :
    Nonempty (DryWellTwoSideGrids W i j k) := by
  let level (r : Fin 4) : Fin w := ⟨(W.level i).val + 3 + r.val,by have := r.isLt; omega⟩
  have hLevel : StrictMono level := by
    intro r q h
    change (W.level i).val+3+r.val < (W.level i).val+3+q.val
    exact Nat.add_lt_add_left h _
  have hi (r : Fin 4) : (W.level i).val < (level r).val := by
    change _ < (W.level i).val+3+r.val
    omega
  have hj (r : Fin 4) : (W.level j).val < (level r).val := by
    change _ < (W.level i).val+3+r.val
    omega
  have hk (r : Fin 4) : (W.level k).val < (level r).val := by
    change _ < (W.level i).val+3+r.val
    omega
  have hbounds (r : Fin 4) : (level r).val ≤ (W.level i).val + 6 := by
    change (W.level i).val+3+r.val ≤ _
    have := r.isLt
    omega
  have h₁ : i ≠ j := by rintro rfl; omega
  have h₂ : j ≠ k := by rintro rfl; omega
  have h₃ : i ≠ k := by rintro rfl; omega
  obtain ⟨I,K,rows,F,E,kFlag,hK,hRows⟩ := W.coherent_grid_arm_seeds_and_rows i j k h₁ h₂ h₃
    hsubj.le hsubk.le level hLevel hi hj hk hbounds
  obtain ⟨L,hLrows⟩ := F.sideGrid_labelled
  obtain ⟨R,hRrows⟩ := E.sideGrid_labelled
  let top : Fin 4 := 3
  let A := rows top
  have kLpoint (r : Fin 4) :
      (rows r).arc (rows r).kL =
        D.drawing.vertexPoint ((W.leg k).vertex (K.arm kFlag r)) :=
    (rows r).first_inner.symm.trans (congrArg D.drawing.vertexPoint (hK r).1)
  have kRpoint (r : Fin 4) :
      (rows r).arc (rows r).kR =
        D.drawing.vertexPoint ((W.leg k).vertex (K.arm (!kFlag) r)) :=
    (rows r).second_inner.symm.trans (congrArg D.drawing.vertexPoint (hK r).2)
  have tCircle (r : Fin 4) (t : UnitInterval) :
      (rows r).arc t ∈ (W.cycles.circle (level r)).disk.boundary :=
    ((rows r).arc_image ▸ (show (rows r).arc t ∈ range (rows r).arc from ⟨t,rfl⟩)).1
  have tInside (r : Fin 4) (t : UnitInterval) : (rows r).arc t ∈ D.disk.openDisk := by
    have hh := tCircle r t
    rw [(W.cycles.circle (level r)).disk.boundary_eq_closed_sdiff_open] at hh
    exact W.cycles_strictly_inside (level r) hh.1
  have kInside (p : Plane) (hp : p ∈ D.drawing.pathImage (W.leg k)) :
      p ∈ W.ordinarySide k := by
    obtain ⟨S,_,_,hS,hSB,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk k
    have h : p ∈ S.boundary := hSB ▸ Or.inr hp
    rw [S.boundary_eq_closed_sdiff_open] at h
    exact hS.symm ▸ h.1
  have kContact (t : UnitInterval) (ht : A.arc t ∈ D.drawing.pathImage (W.leg k)) :
      t = A.kL ∨ t = A.kR := by
    let C := W.cycles.circle (level top)
    have hd : Disjoint (W.leg k).edgeSet C.cycle.edgeSet :=
      (W.circle_edges_unused (level top)).symm.mono_left (W.leg_edges_in_spanning k)
    have htC := tCircle top t
    change A.arc t ∈ C.disk.boundary at htC
    rw [← C.image_eq_boundary] at htC
    have hp : A.arc t ∈ D.drawing.pathImage (W.leg k) ∩ D.drawing.cycleImage C.cycle := ⟨ht,htC⟩
    rw [drawing_path_cycle_inter_of_edge_disjoint _ _ _ hd] at hp
    obtain ⟨v,⟨⟨q,hq⟩,hv⟩,he⟩ := hp
    subst v
    rcases (K.arm_contact kFlag top q).mp hv with rfl | rfl
    · exact Or.inl (A.arc_inj (he.symm.trans (kLpoint top).symm))
    · exact Or.inr (A.arc_inj (he.symm.trans (kRpoint top).symm))
  obtain ⟨m,hmL,hmR⟩ := exists_between A.k_order
  have hMidOff : A.arc m ∉ D.drawing.pathImage (W.leg k) := by
    intro hp
    exact (kContact m hp).elim (ne_of_gt hmL) (ne_of_lt hmR)
  have hMid : A.arc m ∈ interior (W.ordinarySide k) := by
    apply W.interior_of_side_point_off_leg k (tInside top m) _ hMidOff
    let C := W.cycles.circle (level top)
    let Y := C.disk.boundary ∩ W.ordinarySide k
    have hY : Y ⊆ range A.arc := by
      rw [A.arc_image]
      exact inter_subset_inter_right _ (hsubk.le.trans hsubj.le)
    have hConn := (W.circle_row_preconnected k (level top)).preimage_of_isClosedMap
      A.arc_inj A.arc.continuous.isClosedMap hY
    have hpL : A.arc A.kL ∈ Y :=
      ⟨tCircle top _, kInside _ (kLpoint top ▸ (show
        D.drawing.vertexPoint ((W.leg k).vertex (K.arm kFlag top)) ∈
          D.drawing.pathImage (W.leg k) from Or.inl ⟨_,⟨_,rfl⟩,rfl⟩))⟩
    have hpR : A.arc A.kR ∈ Y :=
      ⟨tCircle top _, kInside _ (kRpoint top ▸ (show
        D.drawing.vertexPoint ((W.leg k).vertex (K.arm (!kFlag) top)) ∈
          D.drawing.pathImage (W.leg k) from Or.inl ⟨_,⟨_,rfl⟩,rfl⟩))⟩
    exact ((isPreconnected_iff_ordConnected.mp hConn).out hpL hpR ⟨hmL.le,hmR.le⟩).2
  have transport (side : Bool) (r : Fin 4) (u : Fin W.legCount)
      (hiu : i ≠ u) (hku : k ≠ u)
      (hu : (W.level u).val ≤ (level r).val) (hsub : W.ordinarySide u ⊆ W.ordinarySide i)
      (t : UnitInterval) (ht : (rows r).arc t ∈ D.drawing.pathImage (W.leg u))
      (hRank : if side then t < (rows r).kL else (rows r).kR < t) :
      ∃ q : UnitInterval, A.arc q ∈ W.ordinarySide u ∧
        (if side then q < A.kL else A.kR < q) := by
    have leg_in_side (p : Plane) (hp : p ∈ D.drawing.pathImage (W.leg u)) :
        p ∈ W.ordinarySide u := by
      obtain ⟨S,_,_,hS,hSB,_,_,_⟩ := W.ordinarySide_eq_crosscut_disk u
      have h : p ∈ S.boundary := hSB ▸ Or.inr hp
      rw [S.boundary_eq_closed_sdiff_open] at h
      exact hS.symm ▸ h.1
    by_cases hr : r = top
    · subst r
      exact ⟨t,leg_in_side _ ht,hRank⟩
    · have hrt : r < top := lt_of_le_of_ne (by change r.val ≤ 3; have := r.isLt; omega) hr
      let α := if side then (rows r).kL else (rows r).kR
      let β := if side then A.kL else A.kR
      let flag := if side then kFlag else !kFlag
      have hα : (rows r).arc α =
          D.drawing.vertexPoint ((W.leg k).vertex (if flag then K.early r else K.late r)) := by
        cases side
        · exact kRpoint r
        · exact kLpoint r
      have hβ : A.arc β =
          D.drawing.vertexPoint ((W.leg k).vertex (if flag then K.early top else K.late top)) := by
        cases side
        · exact kRpoint top
        · exact kLpoint top
      obtain ⟨q,hq,hqr⟩ := W.coherent_row_transport_witness i j k u h₃ hiu hku
        (hsubk.le.trans hsubj.le) hsub (level r) (level top) (hi r) (hk r) hu (hLevel hrt)
        (I.early r) (I.late r) (I.early top) (I.late top) (I.early_before_late r r)
        (I.early_before_late top top) (I.contact r) (I.contact top) (rows r) A
        (K.early r) (K.late r) (K.early top) (K.late top) (K.early_before_late r r)
        (K.early_before_late top top) (K.contact r) (K.contact top) α β flag hα hβ t ht
      refine ⟨q,leg_in_side _ hq,?_⟩
      cases side
      · change (rows r).kR < t at hRank
        exact (hqr.resolve_left (fun h => lt_irrefl _ (hRank.trans h.1))).2
      · change t < (rows r).kL at hRank
        exact (hqr.resolve_right (fun h => lt_irrefl _ (hRank.trans h.1))).2
  refine ⟨⟨L,R,?_⟩⟩
  intro v hv v' hv' hvc hv'c u u' hu hu'
  obtain ⟨u₀,hu₀,_,hsubu,hku⟩ := L.lateral_of_extra hij hjk hsubk v hv hvc
  obtain ⟨u₁,hu₁,_,hsubu',hku'⟩ := R.lateral_of_extra hij hjk hsubk v' hv' hv'c
  have he₀ := dryWell_interior_vertex_unique_leg W u₀ u v (L.grid_in_disk v hv) hu₀ hu
  have he₁ := dryWell_interior_vertex_unique_leg W u₁ u' v' (R.grid_in_disk v' hv') hu₁ hu'
  subst u₀; subst u₁
  obtain ⟨r,hr⟩ := dryWell_extra_in_horizontal L v hv hvc
  obtain ⟨s,hs⟩ := dryWell_extra_in_horizontal R v' hv' hv'c
  rw [(hLrows r).1,(hLrows r).2,(hRows r).1,(hRows r).2.1] at hr
  rw [(hRrows s).1,(hRrows s).2,(hRows s).2.2.1,(hRows s).2.2.2] at hs
  obtain ⟨p,hpr,hpv⟩ := (rows r).first_rank v hr
  obtain ⟨q,hqs,hqv⟩ := (rows s).second_rank v' hs
  obtain ⟨_,hvi,_,hvk,_,_⟩ := L.extra_contact v hv hvc
  obtain ⟨_,hv'i,_,hv'k,_,_⟩ := R.extra_contact v' hv' hv'c
  have hpr' : p < (rows r).kL := lt_of_le_of_ne hpr (fun he => by
    rw [he,kLpoint r] at hpv
    exact hvk ⟨_,D.drawing.vertex_injective hpv⟩)
  have hqs' : (rows s).kR < q := lt_of_le_of_ne hqs (fun he => by
    rw [← he,kRpoint s] at hqv
    exact hv'k ⟨_,D.drawing.vertex_injective hqv⟩)
  have hLevelu : (W.level u).val ≤ (level r).val := by
    by_contra! h
    have hc := (tCircle r p)
    rw [hpv] at hc
    have hp : v ∈ pathCycleVertices (W.leg u) (W.cycles.circle (level r)).cycle :=
      ⟨hu,((W.cycles.circle (level r)).mem_boundary_iff_vertex v).mp hc⟩
    rw [W.no_inner_contact u (level r) h] at hp
    exact hp
  have hLevelu' : (W.level u').val ≤ (level s).val := by
    by_contra! h
    have hc := (tCircle s q)
    rw [hqv] at hc
    have hp : v' ∈ pathCycleVertices (W.leg u') (W.cycles.circle (level s)).cycle :=
      ⟨hu',((W.cycles.circle (level s)).mem_boundary_iff_vertex v').mp hc⟩
    rw [W.no_inner_contact u' (level s) h] at hp
    exact hp
  have hiu : i ≠ u := fun h => hvi (h ▸ hu)
  have hiu' : i ≠ u' := fun h => hv'i (h ▸ hu')
  have hkuN : k ≠ u := fun h => hvk (h ▸ hu)
  have hkuN' : k ≠ u' := fun h => hv'k (h ▸ hu')
  obtain ⟨α,hα,hαL⟩ := transport true r u hiu hkuN hLevelu hsubu.le p
    (hpv.symm ▸ Or.inl ⟨v,hu,rfl⟩) hpr'
  obtain ⟨β,hβ,hβR⟩ := transport false s u' hiu' hkuN' hLevelu' hsubu'.le q
    (hqv.symm ▸ Or.inl ⟨v',hu',rfl⟩) hqs'
  have hOff (z : Fin W.legCount)
      (hd : Disjoint (interior (W.ordinarySide z)) (interior (W.ordinarySide k))) :
      A.arc m ∉ D.drawing.pathImage (W.leg z) := by
    intro hh
    exact Set.disjoint_left.mp (hd.closure_left isOpen_interior)
      (dryWell_leg_subset_side_closure W z hh) hMid
  exact W.witness_independence_of_ordered_row i k u u' (level top)
    hsubu.le hsubu'.le hku hku' A.arc A.arc_inj A.arc_image
    α m β (hαL.trans hmL).le (hmR.trans hβR).le hα hβ hMid (hOff u hku) (hOff u' hku')

#print axioms DryWell.two_side_grids_closed
theorem DryWell.grid_yields_two_lateral_legs_closed {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (hgrid : GridReroutingStatement)
    (W : DryWell D T w) (i j k : Fin W.legCount)
    (hij : (W.level j).val = (W.level i).val + 1)
    (hjk : (W.level k).val = (W.level j).val + 1)
    (hsubj : W.ordinarySide j ⊂ W.ordinarySide i)
    (hsubk : W.ordinarySide k ⊂ W.ordinarySide j)
    (hroom : (W.level i).val + 7 < w) :
    DryWellLateralWitnesses W i k := by
  obtain ⟨F⟩ := W.two_side_grids_closed i j k hij hjk hsubj hsubk hroom
  obtain ⟨v,hv,hvc⟩ := F.left.extra_vertex_exists hgrid
  obtain ⟨v',hv',hvc'⟩ := F.right.extra_vertex_exists hgrid
  obtain ⟨u,hu,huq,huS,huK⟩ := F.left.lateral_of_extra hij hjk hsubk v hv hvc
  obtain ⟨u',hu',huq',huS',huK'⟩ := F.right.lateral_of_extra hij hjk hsubk v' hv' hvc'
  exact ⟨u,u',huq,huq',huS.le,huS'.le,huK,huK',F.independent v hv v' hv' hvc hvc' u u' hu hu'⟩

/-- Exact seven-layer branching, discharged using the established 4-by-3
local rerouting theorem and the synchronized physical witness geometry. -/
theorem DryWell.seven_layer_three_branches_closed {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) :
    ∀ i : Fin W.legCount, (W.level i).val + 7 < w →
      ∃ branch : Fin 3 → Fin W.legCount, Function.Injective branch ∧
        ∀ a : Fin 3, (W.level (branch a)).val = (W.level i).val + 7 ∧
          W.ordinarySide (branch a) ⊆ W.ordinarySide i := by
  exact W.seven_layer_from_lateral (W.grid_yields_two_lateral_legs_closed (@grid_four_by_three_reroute))

#print axioms DryWell.grid_yields_two_lateral_legs_closed
#print axioms DryWell.seven_layer_three_branches_closed

end Q23.Repair
