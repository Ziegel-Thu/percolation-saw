import RepairAnnularPhysicalCut
import RepairAnnularExactCrosscutSides
import RepairAnnularFourRims
import RepairAnnularChartFromMarked
open Set
namespace Q23.Repair.AnnularSlit
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_annulus_signed_chart (O I : JordanDisk) (hn : I.closedDisk ⊆ O.openDisk)
    {p q u v : Plane} (L : Path p u) (R : Path q v)
    (Li : Function.Injective L) (Ri : Function.Injective R)
    (hLR : Disjoint (range L) (range R))
    (hLo : range L ∩ O.boundary = {p}) (hRo : range R ∩ O.boundary = {q})
    (hLi : range L ∩ I.closedDisk = {u}) (hRi : range R ∩ I.closedDisk = {v})
    (hLen : range L ⊆ closedAnnulus O I) (hRen : range R ⊆ closedAnnulus O I)
    (hu : u ∈ I.boundary) (hv : v ∈ I.boundary) : Nonempty (SignedAnnulusChart O I) := by
  have lp : p ∈ range L := ⟨0,L.source⟩
  have lu : u ∈ range L := ⟨1,L.target⟩
  have rq : q ∈ range R := ⟨0,R.source⟩
  have rv : v ∈ range R := ⟨1,R.target⟩
  have hpq : p ≠ q := fun e => Set.disjoint_left.mp hLR lp (e.symm ▸ rq)
  have huv : u ≠ v := fun e => Set.disjoint_left.mp hLR lu (e.symm ▸ rv)
  have hp : p ∈ O.boundary := (show p ∈ range L ∩ O.boundary from hLo.symm ▸ mem_singleton _).2
  have hq : q ∈ O.boundary := (show q ∈ range R ∩ O.boundary from hRo.symm ▸ mem_singleton _).2
  have ic : I.boundary ⊆ I.closedDisk := by rw [I.boundary_eq_closed_sdiff_open]; exact sdiff_subset
  have oi : Disjoint O.boundary I.boundary := by
    apply Set.disjoint_left.mpr; intro z hz hzi
    rw [O.boundary_eq_closed_sdiff_open] at hz; exact hz.2 (hn (ic hzi))
  have hpu : p ≠ u := fun e => Set.disjoint_left.mp oi hp (e.symm ▸ hu)
  have hpv : p ≠ v := fun e => Set.disjoint_left.mp oi hp (e.symm ▸ hv)
  have hqu : q ≠ u := fun e => Set.disjoint_left.mp oi hq (e.symm ▸ hu)
  have hqv : q ≠ v := fun e => Set.disjoint_left.mp oi hq (e.symm ▸ hv)
  obtain ⟨U,U',Uj,Uj',hU,hUU⟩ := two_physical_rim_paths O hp hq hpq
  obtain ⟨B,B',P,S,W,V,Bi,Bi',hB,hBB,hcut,hcover,hover,hbound⟩ :=
    physical_annulus_marked_cut O I hn L R Li Ri hLR hLo hRo hLi hRi hLen hRen hu hv
  let K := range L ∪ range R
  have oe : {p,q} ⊆ K := by
    rintro z (rfl|rfl)
    · exact Or.inl lp
    · exact Or.inr rq
  have drop (X Y : Set Plane) (hsX : X ⊆ O.boundary) (hsY : Y ⊆ O.boundary)
      (he : X ∪ P = Y ∪ P) : X ∪ K = Y ∪ K := by
    ext z; constructor
    · rintro (hx|hk)
      · rcases (show z ∈ Y ∪ P from he ▸ Or.inl hx) with hy|hz
        · exact Or.inl hy
        · exact Or.inr (oe (hcut ▸ ⟨hsX hx,hz⟩))
      · exact Or.inr hk
    · rintro (hy|hk)
      · rcases (show z ∈ X ∪ P from he.symm ▸ Or.inl hy) with hx|hz
        · exact Or.inl hx
        · exact Or.inr (oe (hcut ▸ ⟨hsY hy,hz⟩))
      · exact Or.inr hk
  have houter := S.boundaries_from_original_arcs (range U) (range U') p q hU hcut
    ⟨0,U.source⟩ ⟨1,U.target⟩ ⟨0,U'.source⟩ ⟨1,U'.target⟩
    (path_open_range_connected U Uj) (path_open_range_connected U' Uj')
  have bclosed (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open]; exact sdiff_subset
  have rims (D E : JordanDisk) (X Y H M : Set Plane)
      (hDE : D.closedDisk ∩ E.closedDisk = K) (hXY : X ∪ Y = H)
      (hY : Y ⊆ E.closedDisk) (hK : H ∩ K ⊆ M) (hM : M ⊆ X) :
      H ∩ D.closedDisk ⊆ X := by
    rintro z ⟨hz,hd⟩
    rcases (show z ∈ X ∪ Y from hXY.symm ▸ hz) with hx|hy
    · exact hx
    · exact hM (hK ⟨hz,hDE ▸ ⟨hd,hY hy⟩⟩)
  have Oseam : O.boundary ∩ K ⊆ ({p,q} : Set Plane) := by
    rintro z ⟨hz,hl|hr⟩
    · exact Or.inl (mem_singleton_iff.mp (hLo ▸ ⟨hl,hz⟩))
    · exact Or.inr (mem_singleton_iff.mp (hRo ▸ ⟨hr,hz⟩))
  have Iseam : I.boundary ∩ K ⊆ ({u,v} : Set Plane) := by
    rintro z ⟨hz,hl|hr⟩
    · exact Or.inl (mem_singleton_iff.mp (hLi ▸ ⟨hl,ic hz⟩))
    · exact Or.inr (mem_singleton_iff.mp (hRi ▸ ⟨hr,ic hz⟩))
  have build (A A' : Path p q) (Aj : Function.Injective A) (Aj' : Function.Injective A')
      (Ac : range A ∪ range A' = O.boundary)
      (hW : W.boundary = range A ∪ K ∪ range B)
      (hV : V.boundary = range A' ∪ K ∪ range B') : Nonempty (SignedAnnulusChart O I) := by
    let e : Fin 4 ↪ Plane := ⟨![p,q,v,u], by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hpq,hpu,hpv,hqu,hqv,huv,Ne.symm]⟩
    let e' : Fin 4 ↪ Plane := ⟨![q,p,u,v], by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hpq,hpu,hpv,hqu,hqv,huv,Ne.symm]⟩
    have sb : range B ⊆ I.boundary := hB ▸ subset_union_left
    have sb' : range B' ⊆ I.boundary := hB ▸ subset_union_right
    have sa : range A ⊆ O.boundary := Ac ▸ subset_union_left
    have sa' : range A' ⊆ O.boundary := Ac ▸ subset_union_right
    have hs {x y : Plane} (P : Path x y) (h : Function.Injective P) : Function.Injective P.symm :=
      h.comp unitInterval.symm_bijective.injective
    have outerMeet {H T : Set Plane} {x : Plane} (hH : H ⊆ O.boundary)
        (hT : T ∩ O.boundary = {x}) : H ∩ T ⊆ {x} := fun _ hz => hT ▸ ⟨hz.2,hH hz.1⟩
    have innerMeet {H T : Set Plane} {x : Plane} (hH : H ⊆ I.boundary)
        (hT : T ∩ I.closedDisk = {x}) : T ∩ H ⊆ {x} := fun _ hz => hT ▸ ⟨hz.1,ic (hH hz.2)⟩
    have hWB : ((range A ∪ range R) ∪ range B.symm) ∪ range L.symm = W.boundary := by
      rw [Path.symm_range,Path.symm_range,hW]; unfold K; ext z; simp only [mem_union]; tauto
    have hVB : ((range A'.symm ∪ range L) ∪ range B') ∪ range R.symm = V.boundary := by
      rw [Path.symm_range,Path.symm_range,hV]; unfold K; ext z; simp only [mem_union]; tauto
    have mCE : Disjoint (range A) (range B.symm) := by rw [Path.symm_range]; exact oi.mono sa sb
    have mCX : range A ∩ range L.symm ⊆ {p} := by rw [Path.symm_range]; exact outerMeet sa hLo
    have mYE : range R ∩ range B.symm ⊆ {v} := by rw [Path.symm_range]; exact innerMeet sb hRi
    have mYX : Disjoint (range R) (range L.symm) := by rw [Path.symm_range]; exact hLR.symm
    have mEX : range B.symm ∩ range L.symm ⊆ {u} := by
      rw [Path.symm_range,Path.symm_range,inter_comm]; exact innerMeet sb hLi
    have nCY : range A'.symm ∩ range L ⊆ {p} := by rw [Path.symm_range]; exact outerMeet sa' hLo
    have nCE : Disjoint (range A'.symm) (range B') := by rw [Path.symm_range]; exact oi.mono sa' sb'
    have nCX : range A'.symm ∩ range R.symm ⊆ {q} := by
      rw [Path.symm_range,Path.symm_range]; exact outerMeet sa' hRo
    have nYX : Disjoint (range L) (range R.symm) := by rw [Path.symm_range]; exact hLR
    have nEX : range B' ∩ range R.symm ⊆ {v} := by
      rw [Path.symm_range,inter_comm]; exact innerMeet sb' hRi
    let M := FourArcBoundary.ofFourPaths W e A R B.symm L.symm Aj Ri (hs B Bi) (hs L Li)
      hWB (outerMeet sa hRo) mCE mCX mYE mYX mEX
    let N := FourArcBoundary.ofFourPaths V e' A'.symm L B' R.symm (hs A' Aj') Li Bi' (hs R Ri)
      hVB nCY nCE nCX (innerMeet sb' hLi) nYX nEX
    have pairSub {x y : Plane} (T : Path x y) : ({x,y} : Set Plane) ⊆ range T := by
      rintro _ (rfl|rfl)
      · exact ⟨0,T.source⟩
      · exact ⟨1,T.target⟩
    have wc : range A ⊆ W.closedDisk := (show range A ⊆ W.boundary from hW ▸ (subset_union_left.trans subset_union_left)).trans (bclosed W)
    have vc : range A' ⊆ V.closedDisk := (show range A' ⊆ V.boundary from hV ▸ (subset_union_left.trans subset_union_left)).trans (bclosed V)
    have wb : range B ⊆ W.closedDisk := (show range B ⊆ W.boundary from hW ▸ subset_union_right).trans (bclosed W)
    have vb : range B' ⊆ V.closedDisk := (show range B' ⊆ V.boundary from hV ▸ subset_union_right).trans (bclosed V)
    have hover' : V.closedDisk ∩ W.closedDisk = K := (inter_comm _ _).trans hover
    apply TwoMarkedAnnularDisks.hasSignedChart (W := W) (V := V)
    refine ⟨M,N,hcover,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change W.closedDisk ∩ V.closedDisk = range R ∪ range L.symm
      rw [Path.symm_range,hover]; exact union_comm _ _
    · intro t; change R t = R (flipParam (flipParam t)); rw [flipParam_flip]
    · intro t; change L (flipParam (flipParam t)) = L t; rw [flipParam_flip]
    · rw [← Ac]
      exact union_subset (wc.trans subset_union_left) (vc.trans subset_union_right)
    · rw [← hB]
      exact union_subset (wb.trans subset_union_left) (vb.trans subset_union_right)
    · exact rims W V _ _ _ _ hover Ac vc Oseam (pairSub A)
    · change O.boundary ∩ V.closedDisk ⊆ range A'.symm
      rw [Path.symm_range]
      exact rims V W _ _ _ _ hover' ((union_comm _ _).trans Ac) wc Oseam (pairSub A')
    · change I.boundary ∩ W.closedDisk ⊆ range B.symm
      rw [Path.symm_range]; exact rims W V _ _ _ _ hover hB vb Iseam (pairSub B)
    · exact rims V W _ _ _ _ hover' ((union_comm _ _).trans hB) wb Iseam (pairSub B')
  have af : S.firstArc ⊆ O.boundary := S.boundary_union ▸ subset_union_left
  have as' : S.secondArc ⊆ O.boundary := S.boundary_union ▸ subset_union_right
  have au : range U ⊆ O.boundary := hU ▸ subset_union_left
  have au' : range U' ⊆ O.boundary := hU ▸ subset_union_right
  have us : range U' ∪ range U = O.boundary := (union_comm _ _).trans hU
  rcases houter with ⟨f,s⟩ | ⟨f,s⟩
  · have hf := drop _ _ af au (S.first_boundary.symm.trans f)
    have hs := drop _ _ as' au' (S.second_boundary.symm.trans s)
    rcases hbound with ⟨w,z⟩ | ⟨w,z⟩
    · exact build U U' Uj Uj' hU (by rwa [hf] at w) (by rwa [hs] at z)
    · exact build U' U Uj' Uj us (by rwa [hs] at w) (by rwa [hf] at z)
  · have hf := drop _ _ af au' (S.first_boundary.symm.trans f)
    have hs := drop _ _ as' au (S.second_boundary.symm.trans s)
    rcases hbound with ⟨w,z⟩ | ⟨w,z⟩
    · exact build U' U Uj' Uj us (by rwa [hf] at w) (by rwa [hs] at z)
    · exact build U U' Uj Uj' hU (by rwa [hs] at w) (by rwa [hf] at z)
#print axioms actual_annulus_signed_chart
end
end Q23.Repair.AnnularSlit
