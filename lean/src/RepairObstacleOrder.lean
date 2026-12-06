import RepairPlane

namespace Q23.Repair
open Set

section
variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

def obstacleCentral (A : Set X) (k : X) : Set X :=
  connectedComponentIn Aᶜ k

def obstacleAway (A : Set X) (k : X) : Set X :=
  Aᶜ \ obstacleCentral A k

theorem obstacleCentral_open {A : Set X} (hA : IsClosed A) (x : X) :
    IsOpen (obstacleCentral A x) :=
  hA.isOpen_compl.connectedComponentIn

theorem obstacleCentral_closure_mem {A : Set X} (hA : IsClosed A) {x y : X}
    (h₁ : y ∈ closure (obstacleCentral A x)) (h₂ : y ∉ A) :
    y ∈ obstacleCentral A x := by
  have hC := obstacleCentral_open hA y
  have hy : y ∈ obstacleCentral A y := mem_connectedComponentIn h₂
  obtain ⟨z,hzy,hzx⟩ := mem_closure_iff.mp h₁ _ hC hy
  have ha := connectedComponentIn_eq hzy
  have hb := connectedComponentIn_eq hzx
  change y ∈ connectedComponentIn Aᶜ x
  rw [hb,← ha]
  exact hy

theorem obstacleAway_open {A : Set X} (hA : IsClosed A) (x : X) :
    IsOpen (obstacleAway A x) := by
  have h : obstacleAway A x = Aᶜ \ closure (obstacleCentral A x) := by
    ext y
    constructor
    · rintro ⟨hya,hyc⟩
      exact ⟨hya,fun h => hyc (obstacleCentral_closure_mem hA h hya)⟩
    · rintro ⟨hya,hyc⟩
      exact ⟨hya,fun h => hyc (subset_closure h)⟩
  rw [h]
  exact hA.isOpen_compl.sdiff isClosed_closure

private theorem obstacleCentral_touches [PreconnectedSpace X]
    {A : Set X} (hA : IsClosed A) (hn : A.Nonempty) {x : X} (hx : x ∉ A) :
    (closure (obstacleCentral A x) ∩ A).Nonempty := by
  classical
  by_contra h
  have hc : IsClosed (obstacleCentral A x) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    exact obstacleCentral_closure_mem hA hy (fun hya => h ⟨_,hy,hya⟩)
  have ho := obstacleCentral_open hA x
  have hcne : (obstacleCentral A x).Nonempty := ⟨x,mem_connectedComponentIn hx⟩
  obtain ⟨y,hy⟩ := hn
  have hUniv := (isClopen_iff.mp ⟨hc,ho⟩).resolve_left hcne.ne_empty
  have hya := connectedComponentIn_subset Aᶜ x (show y ∈ obstacleCentral A x by rw [hUniv]; trivial)
  exact hya hy

omit [LocallyConnectedSpace X] in
private theorem obstacle_absorb_touch {B C : Set X} {k z p : X}
    (hC : IsPreconnected C) (hCb : C ⊆ Bᶜ)
    (hcz : z ∈ C) (hcl : p ∈ closure C) (hpb : p ∉ B) (hp : p ∈ obstacleCentral B k) :
    z ∈ obstacleCentral B k := by
  have hsub : (insert p C : Set X) ⊆ closure C := by
    exact Set.insert_subset_iff.mpr ⟨hcl,subset_closure⟩
  have hP := hC.subset_closure (subset_insert p C) hsub
  have hpz := hP.subset_connectedComponentIn (mem_insert p C)
    (Set.insert_subset_iff.mpr ⟨hpb,hCb⟩) (mem_insert_of_mem p hcz)
  change z ∈ connectedComponentIn Bᶜ k
  rw [connectedComponentIn_eq hp]
  exact hpz

omit [LocallyConnectedSpace X] in
private theorem obstacle_locate {A B : Set X}
    (hB : IsPreconnected B) (hd : Disjoint B A) (k : X) :
    B ⊆ obstacleCentral A k ∨ B ⊆ obstacleAway A k := by
  classical
  by_cases h : (B ∩ obstacleCentral A k).Nonempty
  · obtain ⟨p,hpB,hpC⟩ := h
    left
    intro z hz
    change z ∈ connectedComponentIn Aᶜ k
    rw [connectedComponentIn_eq hpC]
    exact hB.subset_connectedComponentIn hpB
      (fun _ h => fun ha => Set.disjoint_left.mp hd h ha) hz
  · right
    intro z hz
    exact ⟨fun ha => Set.disjoint_left.mp hd hz ha,fun hc => h ⟨_,hz,hc⟩⟩

private theorem obstacle_nested_aux [PreconnectedSpace X] {A B : Set X} {k : X}
    (hA : IsClosed A) (hB : IsClosed B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hAc : IsPreconnected A) (hd : Disjoint A B)
    (hkA : k ∉ A) (hkB : k ∉ B)
    (haw : B ⊆ obstacleAway A k) :
    obstacleAway B k ⊆ obstacleAway A k ∧
        (obstacleAway A k ∩ obstacleCentral B k).Nonempty := by
  have hcc : obstacleCentral A k ⊆ obstacleCentral B k :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hkA)
      (fun z hz hzb => (haw hzb).2 hz)
  obtain ⟨p,hp,hpa⟩ := obstacleCentral_touches hA hAn hkA
  have hpB : p ∉ B := fun h => Set.disjoint_left.mp hd hpa h
  have hp' : p ∈ obstacleCentral B k := by
    have hh := closure_mono hcc hp
    exact obstacleCentral_closure_mem hB hh hpB
  have hAB : A ⊆ obstacleCentral B k := by
    intro z hz
    change z ∈ connectedComponentIn Bᶜ k
    rw [connectedComponentIn_eq hp']
    exact hAc.subset_connectedComponentIn hpa
      (fun _ ha hb => Set.disjoint_left.mp hd ha hb) hz
  refine ⟨fun _ hz => ⟨fun ha => hz.2 (hAB ha),fun ha => hz.2 (hcc ha)⟩,?_⟩
  obtain ⟨q,hq,hqB⟩ := obstacleCentral_touches hB hBn hkB
  exact mem_closure_iff.mp hq _ (obstacleAway_open hA k) (haw hqB)

private theorem obstacle_central_aux [PreconnectedSpace X] {A B : Set X} {k : X}
    (hA : IsClosed A) (hAn : A.Nonempty)
    (hAB : A ⊆ obstacleCentral B k) (hBA : B ⊆ obstacleCentral A k) :
    Disjoint (obstacleAway A k) (obstacleAway B k) := by
  apply Set.disjoint_left.mpr
  intro z hz hzb
  let C := obstacleCentral A z
  have hC : C ⊆ obstacleAway A k := by
    intro y hy
    refine ⟨connectedComponentIn_subset _ _ hy,?_⟩
    intro hb
    apply hz.2
    have h₁ := connectedComponentIn_eq hy
    have h₂ := connectedComponentIn_eq hb
    change z ∈ connectedComponentIn Aᶜ k
    rw [h₂,← h₁]
    exact mem_connectedComponentIn hz.1
  obtain ⟨q,hq,hqA⟩ := obstacleCentral_touches hA hAn hz.1
  have hqB := hAB hqA
  have hq' : q ∉ B := connectedComponentIn_subset _ _ hqB
  have hSub : C ⊆ Bᶜ := fun _ hy hb => (hC hy).2 (hBA hb)
  exact hzb.2 (obstacle_absorb_touch isPreconnected_connectedComponentIn hSub
    (mem_connectedComponentIn hz.1) hq hq' hqB)

/-- In a preconnected locally connected ambient space, disjoint connected
closed obstacles give laminar away regions relative to the same basepoint.
A nested pair comes with a point strictly on the respective central side. -/
theorem obstacle_away_laminar [PreconnectedSpace X] {A B : Set X} {k : X}
    (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A) (hBc : IsConnected B)
    (hd : Disjoint A B) (hkA : k ∉ A) (hkB : k ∉ B) :
    Disjoint (obstacleAway A k) (obstacleAway B k) ∨
    (obstacleAway A k ⊆ obstacleAway B k ∧ (obstacleAway B k ∩ obstacleCentral A k).Nonempty) ∨
    (obstacleAway B k ⊆ obstacleAway A k ∧ (obstacleAway A k ∩ obstacleCentral B k).Nonempty) := by
  rcases obstacle_locate hBc.isPreconnected hd.symm k with hBA|hBA
  · rcases obstacle_locate hAc.isPreconnected hd k with hAB|hAB
    · exact Or.inl (obstacle_central_aux hA hAc.nonempty hAB hBA)
    · exact Or.inr (Or.inl (obstacle_nested_aux hB hA hBc.nonempty hAc.nonempty
        hBc.isPreconnected hd.symm hkB hkA hAB))
  · exact Or.inr (Or.inr (obstacle_nested_aux hA hB hAc.nonempty hBc.nonempty
      hAc.isPreconnected hd hkA hkB hBA))

/-- Ambient closures of the individual away components. Closures are taken
after applying the embedding, so deleted common endpoints may be restored. -/
def obstacleAwayClosureImage {Y : Type*} [TopologicalSpace Y] (e : X → Y)
    (A : Set X) (k : X) : Set Y :=
  ⋃ x ∈ obstacleAway A k, closure (e '' obstacleCentral A x)

omit [LocallyConnectedSpace X] in
private theorem component_of_away_subset {A : Set X} {k x : X} (hx : x ∈ obstacleAway A k) :
    obstacleCentral A x ⊆ obstacleAway A k := by
  intro y hy
  refine ⟨connectedComponentIn_subset _ _ hy,?_⟩
  intro hc
  apply hx.2
  have h₁ := connectedComponentIn_eq hy
  have h₂ := connectedComponentIn_eq hc
  change x ∈ connectedComponentIn Aᶜ k
  rw [h₂,← h₁]
  exact mem_connectedComponentIn hx.1

omit [LocallyConnectedSpace X] in
theorem obstacleAwayClosureImage_subset_closure {Y : Type*} [TopologicalSpace Y]
    (e : X → Y) (A : Set X) (k : X) :
    obstacleAwayClosureImage e A k ⊆ closure (e '' obstacleAway A k) := by
  intro z hz
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hx,hz⟩ := Set.mem_iUnion.mp hx
  exact closure_mono (Set.image_mono (component_of_away_subset hx)) hz

omit [LocallyConnectedSpace X] in
private theorem closure_image_excludes {Y : Type*} [TopologicalSpace Y]
    {e : X → Y} (he : Topology.IsEmbedding e)
    {S U : Set X} (hU : IsOpen U) (hdis : Disjoint U S) {x : X} (hx : x ∈ U) :
    e x ∉ closure (e '' S) := by
  intro h
  have h' : x ∈ closure S := by
    rw [he.closure_eq_preimage_closure_image]
    exact h
  obtain ⟨z,hzU,hzS⟩ := mem_closure_iff.mp h' U hU hx
  exact Set.disjoint_left.mp hdis hzU hzS

private theorem away_image_strict_of_nested {Y : Type*} [TopologicalSpace Y]
    {e : X → Y} (he : Topology.IsEmbedding e) {A B : Set X} {k : X}
    (hA : IsClosed A) (hsub : obstacleAway A k ⊆ obstacleAway B k)
    (hex : (obstacleAway B k ∩ obstacleCentral A k).Nonempty) :
    obstacleAwayClosureImage e A k ⊂ obstacleAwayClosureImage e B k := by
  apply (Set.ssubset_iff_subset_ne).mpr
  refine ⟨?_,?_⟩
  ·
    intro z hz
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hx,hz⟩ := Set.mem_iUnion.mp hx
    have h := hsub hx
    have hcomp : obstacleCentral A x ⊆ obstacleCentral B x :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx.1)
        (fun _ hw => (hsub (component_of_away_subset hx hw)).1)
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨h,closure_mono (Set.image_mono hcomp) hz⟩⟩
  -- The strict witness lies on the larger away side, away from every closure on the smaller side.
  · intro heq
    obtain ⟨x,hxC,hxB⟩ := hex
    have hin : e x ∈ obstacleAwayClosureImage e B k :=
      Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hxC,subset_closure ⟨x,mem_connectedComponentIn hxC.1,rfl⟩⟩⟩
    have hout : e x ∉ obstacleAwayClosureImage e A k := by
      intro hx
      exact closure_image_excludes he (obstacleCentral_open hA k)
        (Set.disjoint_left.mpr (fun _ hc ha => ha.2 hc)) hxB
        (obstacleAwayClosureImage_subset_closure e A k hx)
    exact hout (heq.symm ▸ hin)

private theorem away_images_interiors_disjoint {Y : Type*} [TopologicalSpace Y]
    {e : X → Y} (he : Topology.IsEmbedding e) {A B : Set X} {k : X}
    (hA : IsClosed A) (h : Disjoint (obstacleAway A k) (obstacleAway B k)) :
    Disjoint (interior (obstacleAwayClosureImage e A k)) (interior (obstacleAwayClosureImage e B k)) := by
  apply Set.disjoint_left.mpr
  intro y hyA hyB
  have hy := obstacleAwayClosureImage_subset_closure e A k (interior_subset hyA)
  obtain ⟨z,hz,⟨x,hxa,rfl⟩⟩ := mem_closure_iff.mp hy _ isOpen_interior hyB
  exact closure_image_excludes he (obstacleAway_open hA k) h hxa
    (obstacleAwayClosureImage_subset_closure e B k (interior_subset hz))

theorem obstacle_away_closure_image_laminar [PreconnectedSpace X]
    {Y : Type*} [TopologicalSpace Y] {e : X → Y} (he : Topology.IsEmbedding e)
    {A B : Set X} {k : X}
    (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A) (hBc : IsConnected B)
    (hd : Disjoint A B) (hkA : k ∉ A) (hkB : k ∉ B) :
    Disjoint (interior (obstacleAwayClosureImage e A k)) (interior (obstacleAwayClosureImage e B k)) ∨
    obstacleAwayClosureImage e A k ⊂ obstacleAwayClosureImage e B k ∨
    obstacleAwayClosureImage e B k ⊂ obstacleAwayClosureImage e A k := by
  rcases obstacle_away_laminar hA hB hAc hBc hd hkA hkB with h | ⟨h,hw⟩ | ⟨h,hw⟩
  · exact Or.inl (away_images_interiors_disjoint he hA h)
  · exact Or.inr (Or.inl (away_image_strict_of_nested he hA h hw))
  · exact Or.inr (Or.inr (away_image_strict_of_nested he hB h hw))

theorem obstacle_away_closure_image_of_central_contact [PreconnectedSpace X]
    {Y : Type*} [TopologicalSpace Y] {e : X → Y} (he : Topology.IsEmbedding e)
    {A B : Set X} {k : X}
    (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A) (hBc : IsConnected B)
    (hd : Disjoint A B) (hkA : k ∉ A) (hkB : k ∉ B)
    (hcontact : (B ∩ obstacleCentral A k).Nonempty) :
    Disjoint (interior (obstacleAwayClosureImage e A k)) (interior (obstacleAwayClosureImage e B k)) ∨
    obstacleAwayClosureImage e A k ⊂ obstacleAwayClosureImage e B k := by
  have hBA : B ⊆ obstacleCentral A k := by
    rcases obstacle_locate hBc.isPreconnected hd.symm k with h|h
    · exact h
    · obtain ⟨z,hz,hc⟩ := hcontact
      exact ((h hz).2 hc).elim
  rcases obstacle_locate hAc.isPreconnected hd k with hAB|hAB
  · exact Or.inl (away_images_interiors_disjoint he hA
      (obstacle_central_aux hA hAc.nonempty hAB hBA))
  · obtain ⟨h,hw⟩ := obstacle_nested_aux hB hA hBc.nonempty hAc.nonempty
      hBc.isPreconnected hd.symm hkB hkA hAB
    exact Or.inr (away_image_strict_of_nested he hA h hw)

theorem obstacle_away_closure_image_of_away_contact [PreconnectedSpace X]
    {Y : Type*} [TopologicalSpace Y] {e : X → Y} (he : Topology.IsEmbedding e)
    {A B : Set X} {k q : X}
    (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A) (hBc : IsConnected B)
    (hd : Disjoint A B) (hkA : k ∉ A) (hkB : k ∉ B)
    (hqB : q ∈ B) (hq : e q ∈ obstacleAwayClosureImage e A k) :
    obstacleAwayClosureImage e B k ⊂ obstacleAwayClosureImage e A k := by
  have hC : q ∉ obstacleCentral A k := by
    intro h
    exact closure_image_excludes he (obstacleCentral_open hA k)
      (Set.disjoint_left.mpr (fun _ hc ha => ha.2 hc)) h
      (obstacleAwayClosureImage_subset_closure e A k hq)
  have hBA : B ⊆ obstacleAway A k := by
    rcases obstacle_locate hBc.isPreconnected hd.symm k with h|h
    · exact (hC (h hqB)).elim
    · exact h
  obtain ⟨h,hw⟩ := obstacle_nested_aux hA hB hAc.nonempty hBc.nonempty
    hAc.isPreconnected hd hkA hkB hBA
  exact away_image_strict_of_nested he hB h hw

#print axioms obstacle_away_closure_image_of_away_contact
#print axioms obstacle_away_closure_image_of_central_contact
#print axioms obstacle_away_closure_image_laminar

end

#print axioms obstacle_away_laminar

theorem embedding_image_component_exact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : Topology.IsEmbedding e) (S : Set X) {x : X} (hx : x ∈ S) :
    e '' connectedComponentIn S x = connectedComponentIn (e '' S) (e x) := by
  refine (he.continuous.image_connectedComponentIn_subset hx).antisymm ?_
  let V := connectedComponentIn (e '' S) (e x)
  have hR : V ⊆ Set.range e := fun _ hz =>
    (Set.image_subset_range e S) (connectedComponentIn_subset _ _ hz)
  let f : V → X := fun z => he.toHomeomorph.symm ⟨z.val,hR z.2⟩
  have hf : Continuous f := he.toHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hV : IsPreconnected V := isPreconnected_connectedComponentIn
  letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV
  have hInv (z : V) : e (f z) = z.val :=
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨z.val,hR z.2⟩)
  have hsub : Set.range f ⊆ S := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨a,ha,heq⟩ := connectedComponentIn_subset _ _ z.2
    obtain rfl : f z = a := he.injective ((hInv z).trans heq.symm)
    exact ha
  have hfx : x ∈ Set.range f := by
    let u : V := ⟨e x,mem_connectedComponentIn ⟨x,hx,rfl⟩⟩
    exact ⟨u,he.injective (hInv u)⟩
  intro z hz
  let w : V := ⟨z,hz⟩
  exact ⟨f w,(isPreconnected_range hf).subset_connectedComponentIn hfx hsub
    ⟨w,rfl⟩,hInv w⟩

/-- Transfer of the actual component-closure union under deleting common
obstacle points and passing to the remaining ambient subtype. -/
theorem awaySide_eq_obstacleAwayClosureImage
    {X : Type*} [TopologicalSpace X] {e : X → Plane} (he : Topology.IsEmbedding e)
    (S L K : Set Plane) (A : Set X) (k : X) (hF : e '' Aᶜ = S \ L)
    (hk : k ∉ A) (hkK : e k ∈ K)
    (hK : IsPreconnected K) (hKS : K ⊆ S \ L) :
    awaySide S L K = obstacleAwayClosureImage e A k := by
  have comp (x : X) (hx : x ∉ A) :
      e '' obstacleCentral A x = connectedComponentIn (S \ L) (e x) := by
    rw [← hF]
    exact embedding_image_component_exact he Aᶜ hx
  have hit (x : X) (hx : x ∉ A) :
      Disjoint (connectedComponentIn (S \ L) (e x)) K ↔ x ∉ obstacleCentral A k := by
    constructor
    · intro hd hxk
      have hkx : k ∈ obstacleCentral A x := by
        change k ∈ connectedComponentIn Aᶜ x
        rw [← connectedComponentIn_eq hxk]
        exact mem_connectedComponentIn hk
      exact Set.disjoint_left.mp hd (by rw [← comp x hx]; exact ⟨k,hkx,rfl⟩) hkK
    · intro h
      apply Set.disjoint_left.mpr
      intro y hy hyK
      have h' := hK.subset_connectedComponentIn hkK hKS hyK
      rw [← comp x hx] at hy
      rw [← comp k hk] at h'
      obtain ⟨v,hvx,hv⟩ := hy
      obtain ⟨w,hwk,hw⟩ := h'
      have huv := he.injective (hv.trans hw.symm)
      subst w
      apply h
      change x ∈ connectedComponentIn Aᶜ k
      rw [connectedComponentIn_eq hwk,← connectedComponentIn_eq hvx]
      exact mem_connectedComponentIn hx
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu,hz⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hd,hz⟩ := Set.mem_iUnion.mp hz
    rw [← hF] at hu
    obtain ⟨x,hx,rfl⟩ := hu
    refine Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨⟨hx,(hit x hx).mp hd⟩,?_⟩⟩
    rwa [comp x hx]
  · intro hz
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hx,hz⟩ := Set.mem_iUnion.mp hx
    have hu : e x ∈ S \ L := by rw [← hF]; exact ⟨x,hx.1,rfl⟩
    refine Set.mem_iUnion.mpr ⟨e x,Set.mem_iUnion.mpr ⟨hu,
      Set.mem_iUnion.mpr ⟨(hit x hx.1).mpr hx.2,?_⟩⟩⟩
    rwa [← comp x hx.1]

#print axioms awaySide_eq_obstacleAwayClosureImage
end Q23.Repair
