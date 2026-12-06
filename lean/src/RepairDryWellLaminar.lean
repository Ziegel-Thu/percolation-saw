import RepairDryWellArc
import RepairObstacleOrder

namespace Q23.Repair
open Set

private theorem proper_leg_data {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    ∃ f : Path (D.drawing.vertexPoint (W.leg i).start) (D.drawing.vertexPoint (W.leg i).finish),
      Set.range f = D.drawing.pathImage (W.leg i) ∧
      ∀ t : UnitInterval, t ≠ 0 → t ≠ 1 → f t ∈ D.disk.openDisk := by
  obtain ⟨f,hf,hI⟩ := D.drawing.drawn_path_arc (W.leg i)
    (W.leg_nontrivial i) (W.leg_edges_local i)
  refine ⟨f,hI,?_⟩
  intro t h0 h1
  apply W.leg_interior_inside i
  refine ⟨hI ▸ ⟨t,rfl⟩,?_⟩
  intro h
  rcases h with h|h
  · exact h0 (hf ((Set.mem_singleton_iff.mp h).trans f.source.symm))
  · exact h1 (hf ((Set.mem_singleton_iff.mp h).trans f.target.symm))

private theorem open_subset_closed (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rintro x ⟨u,_,rfl⟩
  exact ⟨u,rfl⟩

private theorem leg_subset_closed {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    D.drawing.pathImage (W.leg i) ⊆ D.disk.closedDisk := by
  rintro x hx
  by_cases h : x ∈ ({D.drawing.vertexPoint (W.leg i).start,D.drawing.vertexPoint (W.leg i).finish} : Set Plane)
  · have hb : x ∈ D.disk.boundary := by
      rcases h with h|h
      · exact h.symm ▸ W.leg_start_on_boundary i
      · exact (Set.mem_singleton_iff.mp h).symm ▸ W.leg_finish_on_boundary i
    rw [D.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.1
  · exact open_subset_closed D.disk (W.leg_interior_inside i ⟨hx,h⟩)

private theorem leg_ends_not_open {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    Disjoint D.disk.openDisk
      {D.drawing.vertexPoint (W.leg i).start,D.drawing.vertexPoint (W.leg i).finish} := by
  apply Set.disjoint_left.mpr
  intro x hx h
  have hb : x ∈ D.disk.boundary := by
    rcases h with h|h
    · exact h.symm ▸ W.leg_start_on_boundary i
    · exact (Set.mem_singleton_iff.mp h).symm ▸ W.leg_finish_on_boundary i
  rw [D.disk.boundary_eq_closed_sdiff_open] at hb
  exact hb.2 hx

private theorem legs_meet_not_open {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount) (h : i ≠ j) :
    Disjoint D.disk.openDisk
      (D.drawing.pathImage (W.leg i) ∩ D.drawing.pathImage (W.leg j)) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨hi,hj⟩
  exact Set.disjoint_left.mp (W.legs_internally_disjoint i j h)
    ⟨hi,Set.disjoint_left.mp (leg_ends_not_open W i) hx⟩
    ⟨hj,Set.disjoint_left.mp (leg_ends_not_open W j) hx⟩

private theorem leg_connected_after_deleting {D : JordanDisk}
    {x y : Plane} (f : Path x y) (P : Set Plane)
    (h : ∀ t : UnitInterval, t ≠ 0 → t ≠ 1 → f t ∈ D.openDisk)
    (hP : Disjoint D.openDisk P) :
    IsConnected (Set.range f \ P) := by
  let I : Set UnitInterval := f ⁻¹' Pᶜ
  have hI : Set.OrdConnected I := by
    refine ⟨?_⟩
    intro a ha b hb t ht
    by_cases ht₀ : t = 0
    · have hac : a = t := le_antisymm ht.1 (ht₀.symm ▸ a.2.1)
      exact hac ▸ ha
    by_cases ht₁ : t = 1
    · have hbc : b = t := le_antisymm (ht₁.symm ▸ b.2.2) ht.2
      exact hbc ▸ hb
    exact Set.disjoint_left.mp hP (h t ht₀ ht₁)
  have hin : I.Nonempty := by
    let t : UnitInterval := ⟨1/2,by norm_num⟩
    exact ⟨t,Set.disjoint_left.mp hP (h t (by intro h; have := congrArg Subtype.val h; norm_num [t] at this)
      (by intro h; have := congrArg Subtype.val h; norm_num [t] at this))⟩
  have E : f '' I = Set.range f \ P := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,rfl⟩,ht⟩
    · rintro ⟨⟨t,rfl⟩,h⟩
      exact ⟨t,h,rfl⟩
  rw [← E]
  exact (show IsConnected I from ⟨hin,hI.isPreconnected⟩).image _ f.continuous.continuousOn

private theorem JordanDisk.punctured_boundary_locallyConnected (D : JordanDisk)
    (P : Set Plane) (hP : IsClosed P) :
    LocallyConnectedSpace (D.closedDisk \ P : Set Plane) := by
  letI : LocallyPathConnectedSpace D.closedDisk := D.closedDisk_locallyPathConnected
  let X := D.closedDisk \ P
  let f : X → D.closedDisk := fun x => ⟨x.val,x.2.1⟩
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.of_comp_iff (f:=f) (g:=(Subtype.val : D.closedDisk → Plane))
      Topology.IsEmbedding.subtypeVal).mp Topology.IsEmbedding.subtypeVal
  have hr : Set.range f = (Subtype.val : D.closedDisk → Plane) ⁻¹' Pᶜ := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.2.2
    · intro h
      exact ⟨⟨z,⟨z.2,h⟩⟩,Subtype.ext rfl⟩
  have ho : IsOpen (Set.range f) := hr ▸ hP.isOpen_compl.preimage continuous_subtype_val
  letI : LocallyPathConnectedSpace X := (show Topology.IsOpenEmbedding f from ⟨hf,ho⟩).locallyPathConnectedSpace
  infer_instance

/-- Two actual DryWell legs give laminar original component-closure sides.
Only their shared boundary points are removed in the intermediate ambient;
these points are already absent from each obstacle complement. -/
private theorem DryWell.side_comparison_from_components
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount) (hne : i ≠ j)
    (z : Plane) (hzK : z ∈ (W.cycles.circle ⟨0,W.w_positive⟩).disk.openDisk) :
    (Disjoint (interior (W.ordinarySide i)) (interior (W.ordinarySide j)) ∨
      W.ordinarySide i ⊂ W.ordinarySide j ∨ W.ordinarySide j ⊂ W.ordinarySide i) ∧
    ((D.drawing.pathImage (W.leg j) ∩
        connectedComponentIn (D.disk.closedDisk \ D.drawing.pathImage (W.leg i)) z).Nonempty →
      Disjoint (interior (W.ordinarySide i)) (interior (W.ordinarySide j)) ∨
        W.ordinarySide i ⊂ W.ordinarySide j) ∧
    ((D.drawing.pathImage (W.leg j) ∩ (W.ordinarySide i \ D.drawing.pathImage (W.leg i))).Nonempty →
      W.ordinarySide j ⊂ W.ordinarySide i) := by
  let L := D.drawing.pathImage (W.leg i)
  let M := D.drawing.pathImage (W.leg j)
  let P := L ∩ M
  let X := D.disk.closedDisk \ P
  let e : X → Plane := Subtype.val
  let A : Set X := e ⁻¹' L
  let B : Set X := e ⁻¹' M
  let K := (W.cycles.circle ⟨0,W.w_positive⟩).disk.openDisk
  have hP : Disjoint D.disk.openDisk P := legs_meet_not_open W i j hne
  have hox : D.disk.openDisk ⊆ X := fun z hz =>
    ⟨open_subset_closed D.disk hz,Set.disjoint_left.mp hP hz⟩
  have hX : IsPreconnected X := D.disk.openDisk_isPreconnected.subset_closure
    hox (by rw [D.disk.closure_openDisk]; exact Set.sdiff_subset)
  letI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hX
  obtain ⟨f,hf,hof⟩ := proper_leg_data W i
  obtain ⟨g,hg,hog⟩ := proper_leg_data W j
  have hL : IsClosed L := by rw [show L = Set.range f from hf.symm]; exact (isCompact_range f.continuous).isClosed
  have hM : IsClosed M := by rw [show M = Set.range g from hg.symm]; exact (isCompact_range g.continuous).isClosed
  letI : LocallyConnectedSpace X := D.disk.punctured_boundary_locallyConnected P (hL.inter hM)
  have he : Topology.IsEmbedding e := Topology.IsEmbedding.subtypeVal
  have hA : IsClosed A := hL.preimage he.continuous
  have hB : IsClosed B := hM.preimage he.continuous
  have img (S : Set Plane) (hS : S ⊆ D.disk.closedDisk) :
      e '' (e ⁻¹' S) = S \ P := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x.2.2⟩
    · rintro ⟨ha,hn⟩
      exact ⟨⟨a,⟨hS ha,hn⟩⟩,ha,rfl⟩
  have hAc' : IsConnected (e '' A) := by
    change IsConnected (e '' (e ⁻¹' L))
    rw [img L (leg_subset_closed W i),show L = Set.range f from hf.symm]
    exact leg_connected_after_deleting f P hof hP
  have hAc : IsConnected A := ⟨Set.image_nonempty.mp hAc'.nonempty,he.isInducing.isPreconnected_image.mp hAc'.isPreconnected⟩
  have hBc' : IsConnected (e '' B) := by
    change IsConnected (e '' (e ⁻¹' M))
    rw [img M (leg_subset_closed W j),show M = Set.range g from hg.symm]
    exact leg_connected_after_deleting g P hog hP
  have hBc : IsConnected B := ⟨Set.image_nonempty.mp hBc'.nonempty,he.isInducing.isPreconnected_image.mp hBc'.isPreconnected⟩
  have hAB : Disjoint A B := Set.disjoint_left.mpr (fun x hA hB => x.2.2 ⟨hA,hB⟩)
  have hKD : K ⊆ D.disk.openDisk := fun _ hx =>
    W.cycles_strictly_inside _ (open_subset_closed _ hx)
  let k : X := ⟨z,hox (hKD hzK)⟩
  have hKS (s : Fin W.legCount) : K ⊆ D.disk.closedDisk \ D.drawing.pathImage (W.leg s) :=
    fun x hx => ⟨open_subset_closed _ (hKD hx),
      fun h => Set.disjoint_left.mp (W.leg_avoids_innermost_open s) h hx⟩
  have hFkL : e '' Aᶜ = D.disk.closedDisk \ L := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.2.1,hx⟩
    · rintro ⟨ha,hn⟩
      exact ⟨⟨a,⟨ha,fun h => hn h.1⟩⟩,hn,rfl⟩
  have hFkM : e '' Bᶜ = D.disk.closedDisk \ M := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.2.1,hx⟩
    · rintro ⟨ha,hn⟩
      exact ⟨⟨a,⟨ha,fun h => hn h.2⟩⟩,hn,rfl⟩
  have hkA : k ∉ A := (hKS i hzK).2
  have hkB : k ∉ B := (hKS j hzK).2
  have hKp : IsPreconnected K := JordanDisk.openDisk_isPreconnected _
  have eL : W.ordinarySide i = obstacleAwayClosureImage e A k :=
    awaySide_eq_obstacleAwayClosureImage he _ _ _ _ _ hFkL hkA hzK hKp (hKS i)
  have eM : W.ordinarySide j = obstacleAwayClosureImage e B k :=
    awaySide_eq_obstacleAwayClosureImage he _ _ _ _ _ hFkM hkB hzK hKp (hKS j)
  constructor
  · rw [eL,eM]
    exact obstacle_away_closure_image_laminar he hA hB hAc hBc hAB hkA hkB
  · constructor
    · intro hcentral
      rw [eL,eM]
      apply obstacle_away_closure_image_of_central_contact he hA hB hAc hBc hAB hkA hkB
      obtain ⟨y,hyM,hyc⟩ := hcentral
      have hcomp := embedding_image_component_exact he Aᶜ hkA
      rw [hFkL] at hcomp
      change e '' obstacleCentral A k = connectedComponentIn (D.disk.closedDisk \ L) z at hcomp
      rw [← hcomp] at hyc
      obtain ⟨q,hq,rfl⟩ := hyc
      exact ⟨q,hyM,hq⟩
    · rintro ⟨x,hxM,hxside,hxL⟩
      rw [eL,eM]
      let q : X := ⟨x,⟨leg_subset_closed W j hxM,fun h => hxL h.1⟩⟩
      exact obstacle_away_closure_image_of_away_contact (q:=q) he hA hB hAc hBc hAB hkA hkB
        hxM (eL ▸ hxside)

theorem DryWell.ordinary_side_laminar_from_components
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount) (hne : i ≠ j) :
    Disjoint (interior (W.ordinarySide i)) (interior (W.ordinarySide j)) ∨
      W.ordinarySide i ⊂ W.ordinarySide j ∨ W.ordinarySide j ⊂ W.ordinarySide i := by
  let K := (W.cycles.circle ⟨0,W.w_positive⟩).disk
  let u : unitClosedDisk := ⟨(0,0),by norm_num [unitClosedDisk]⟩
  have hK : K.map u ∈ K.openDisk := ⟨u,by norm_num [u,unitOpenDisk],rfl⟩
  exact (W.side_comparison_from_components i j hne _ hK).1

/-- A leg reaching at least as deep as the reference leg has a contact in the
central component of the reference complement, not in an ordinary component. -/
theorem DryWell.lower_leg_has_central_contact
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount)
    (hne : i ≠ j) (hji : (W.level j).val ≤ (W.level i).val) (z : Plane)
    (hzK : z ∈ (W.cycles.circle ⟨0,W.w_positive⟩).disk.openDisk) :
    (D.drawing.pathImage (W.leg j) ∩
      connectedComponentIn (D.disk.closedDisk \ D.drawing.pathImage (W.leg i)) z).Nonempty := by
  let C := (W.cycles.circle (W.level i)).disk
  let L := D.drawing.pathImage (W.leg i)
  let M := D.drawing.pathImage (W.leg j)
  have hc : (pathCycleVertices (W.leg j) (W.cycles.circle (W.level j)).cycle).Nonempty := by
    by_contra! h
    have htop := W.top_contact j
    rw [h] at htop
    simp at htop
  obtain ⟨v,hvM,hvC⟩ := hc
  let y := D.drawing.vertexPoint v
  have hyM : y ∈ M := Or.inl ⟨v,hvM,rfl⟩
  have hyB : y ∈ (W.cycles.circle (W.level j)).disk.boundary := by
    rw [← (W.cycles.circle (W.level j)).image_eq_boundary]
    exact Or.inl ⟨v,hvC,rfl⟩
  have hyC : y ∈ (W.cycles.circle (W.level j)).disk.closedDisk := by
    rw [(W.cycles.circle (W.level j)).disk.boundary_eq_closed_sdiff_open] at hyB
    exact hyB.1
  have hyD : y ∈ D.disk.openDisk := W.cycles_strictly_inside _ hyC
  have hyNot : y ∉ L :=
    fun hyL => Set.disjoint_left.mp (legs_meet_not_open W i j hne) hyD ⟨hyL,hyM⟩
  have hyCi : y ∈ C.closedDisk := by
    rcases lt_or_eq_of_le hji with h|h
    · exact open_subset_closed _ (W.cycles.nesting _ _ h hyC)
    · change y ∈ (W.cycles.circle (W.level i)).disk.closedDisk
      rwa [← show W.level j = W.level i from Fin.ext h]
  have hzC : z ∈ C.openDisk := by
    by_cases h : (W.level i).val = 0
    · have he : W.level i = (⟨0,W.w_positive⟩ : Fin w) := Fin.ext h
      change z ∈ (W.cycles.circle (W.level i)).disk.openDisk
      simpa only [he] using hzK
    · exact W.cycles.nesting _ _ (Nat.pos_of_ne_zero h) (open_subset_closed _ hzK)
  let S := insert y C.openDisk
  have hS : IsPreconnected S := C.openDisk_isPreconnected.subset_closure
    (subset_insert _ _) (Set.insert_subset_iff.mpr ⟨C.closure_openDisk.symm ▸ hyCi,subset_closure⟩)
  have hSsub : S ⊆ D.disk.closedDisk \ L := by
    apply Set.insert_subset_iff.mpr
    refine ⟨⟨open_subset_closed _ hyD,hyNot⟩,?_⟩
    intro x hx
    refine ⟨open_subset_closed _ (W.cycles_strictly_inside _ (open_subset_closed _ hx)),?_⟩
    exact fun h => Set.disjoint_left.mp (W.leg_avoids_open_through_level i (W.level i) le_rfl) h hx
  exact ⟨y,hyM,hS.subset_connectedComponentIn (mem_insert_of_mem _ hzC) hSsub (mem_insert _ _)⟩

theorem DryWell.strict_level_from_nested_sides
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount)
    (hsub : W.ordinarySide j ⊂ W.ordinarySide i) : (W.level i).val < (W.level j).val := by
  have hne : i ≠ j := by
    intro h
    subst j
    exact (lt_irrefl _ hsub)
  by_contra! h
  let K := (W.cycles.circle ⟨0,W.w_positive⟩).disk
  let u : unitClosedDisk := ⟨(0,0),by norm_num [unitClosedDisk]⟩
  have hK : K.map u ∈ K.openDisk := ⟨u,by norm_num [u,unitOpenDisk],rfl⟩
  have hc := W.lower_leg_has_central_contact i j hne h _ hK
  rcases (W.side_comparison_from_components i j hne _ hK).2.1 hc with hd|hr
  · obtain ⟨p,hp⟩ := W.ordinary_side_from_crosscut j
    exact Set.disjoint_left.mp hd (interior_mono hsub.le hp) hp
  · exact (not_lt_of_ge hsub.le) hr

/-- Any contact of another leg on the away component forces strict nesting. -/
theorem DryWell.ordinary_side_nested_of_contact
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount) (hne : i ≠ j)
    (h : (D.drawing.pathImage (W.leg j) ∩ (W.ordinarySide i \ D.drawing.pathImage (W.leg i))).Nonempty) :
    W.ordinarySide j ⊂ W.ordinarySide i := by
  let K := (W.cycles.circle ⟨0,W.w_positive⟩).disk
  let u : unitClosedDisk := ⟨(0,0),by norm_num [unitClosedDisk]⟩
  have hK : K.map u ∈ K.openDisk := ⟨u,by norm_num [u,unitOpenDisk],rfl⟩
  exact (W.side_comparison_from_components i j hne _ hK).2.2 h

/-- A real contact strictly outside another closed ordinary side prevents
its leg from having an ordinary side nested in the other leg. -/
theorem DryWell.not_nested_of_outside_contact
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount) (hne : i ≠ j)
    (x : Plane) (hx : x ∈ D.drawing.pathImage (W.leg j))
    (hxL : x ∉ D.drawing.pathImage (W.leg i))
    (hout : x ∉ W.ordinarySide i) : ¬ W.ordinarySide j ⊂ W.ordinarySide i := by
  let K := (W.cycles.circle ⟨0,W.w_positive⟩).disk
  let u : unitClosedDisk := ⟨(0,0),by norm_num [unitClosedDisk]⟩
  let z := K.map u
  have hzK : z ∈ K.openDisk := ⟨u,by norm_num [u,unitOpenDisk],rfl⟩
  let F := D.disk.closedDisk \ D.drawing.pathImage (W.leg i)
  have hxF : x ∈ F := ⟨leg_subset_closed W j hx,hxL⟩
  have hKF : K.openDisk ⊆ F := by
    intro y hy
    refine ⟨open_subset_closed _ (W.cycles_strictly_inside _ (open_subset_closed _ hy)),?_⟩
    exact fun h => Set.disjoint_left.mp (W.leg_avoids_innermost_open i) h hy
  have hc : ¬ Disjoint (connectedComponentIn F x) K.openDisk := by
    intro h
    apply hout
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hxF,
      Set.mem_iUnion.mpr ⟨h,subset_closure (mem_connectedComponentIn hxF)⟩⟩⟩
  obtain ⟨y,hy,hyk⟩ := Set.not_disjoint_iff.mp hc
  have hyz := K.openDisk_isPreconnected.subset_connectedComponentIn hzK hKF hyk
  have hxc : x ∈ connectedComponentIn F z := by
    rw [connectedComponentIn_eq hyz,← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hxF
  have hc' : (D.drawing.pathImage (W.leg j) ∩ connectedComponentIn F z).Nonempty := ⟨x,hx,hxc⟩
  intro hrev
  rcases (W.side_comparison_from_components i j hne z hzK).2.1 hc' with hdis|hsub
  · obtain ⟨p,hp⟩ := W.ordinary_side_from_crosscut j
    exact Set.disjoint_left.mp hdis (interior_mono hrev.le hp) hp
  · exact (not_lt_of_ge hrev.le) hsub

#print axioms DryWell.not_nested_of_outside_contact
/-- The prepared DryWell successor is exactly one level deeper, and its
original closed ordinary side is strictly nested in its predecessor. -/
theorem DryWell.strict_successor {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount)
    (hi : (W.level i).val + 1 < w) :
    ∃ j, (W.level j).val = (W.level i).val + 1 ∧ W.ordinarySide j ⊂ W.ordinarySide i := by
  obtain ⟨j,hji,hsub,k,hk,hcontact⟩ := W.successor i hi
  have hc : (D.drawing.pathImage (W.leg j) ∩
      (W.ordinarySide i \ D.drawing.pathImage (W.leg i))).Nonempty := by
    obtain ⟨f,hImg,hf⟩ := proper_leg_data W j
    let t : UnitInterval := ⟨1/2,by norm_num⟩
    have ho := hf t (by intro h; have := congrArg Subtype.val h; norm_num [t] at this)
      (by intro h; have := congrArg Subtype.val h; norm_num [t] at this)
    have hj : f t ∈ D.drawing.pathImage (W.leg j) := hImg ▸ ⟨t,rfl⟩
    exact ⟨f t,hj,hsub hj,fun h => Set.disjoint_left.mp (legs_meet_not_open W i j hji.symm) ho ⟨h,hj⟩⟩
  have hm := W.ordinary_side_nested_of_contact i j hji.symm hc
  have hlt := W.strict_level_from_nested_sides i j hm
  have hle : (W.level j).val ≤ k.val := by
    by_contra! h
    rw [W.no_inner_contact j k h] at hcontact
    exact Set.not_nonempty_empty hcontact
  exact ⟨j,by omega,hm⟩

/-- Iterating the real nested successor preserves inclusion at every offset. -/
theorem DryWell.successor_at_level {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount)
    (n : ℕ) (hn : (W.level i).val + n < w) :
    ∃ j, (W.level j).val = (W.level i).val + n ∧ W.ordinarySide j ⊆ W.ordinarySide i := by
  induction n with
  | zero => exact ⟨i,by simp,subset_rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,hsub⟩ := ih (by omega)
    obtain ⟨b,hb,hstrict⟩ := W.strict_successor a (by omega)
    exact ⟨b,by omega,hstrict.le.trans hsub⟩

#print axioms DryWell.strict_successor
#print axioms DryWell.successor_at_level
#print axioms DryWell.ordinary_side_laminar_from_components
#print axioms DryWell.lower_leg_has_central_contact
#print axioms DryWell.strict_level_from_nested_sides
end Q23.Repair
