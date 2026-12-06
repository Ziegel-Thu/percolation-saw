import RepairPathOps
import RepairDrawingPathInclusion
import RepairLinkageCost
import RepairNormalizationData
import RepairLinkageSemiChords
import Schoenflies.MatchedArc
import RepairAdlerMinimalEar
import RepairConvexPerChordContact

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph}

private def slicePath (P : GraphPath G) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P.length) :
    GraphPath G where
  length := b-a
  vertex j := P.vertex ⟨a+j.val,by have := j.isLt; omega⟩
  edge j := P.edge ⟨a+j.val,by have := j.isLt; omega⟩
  vertex_injective := by
    intro i j h
    have he := congrArg Fin.val (P.vertex_injective h)
    apply Fin.ext
    change a+i.val = a+j.val at he
    omega
  incidence := by
    intro i
    exact P.incidence ⟨a+i.val,by have := i.isLt; omega⟩

private theorem slicePath_vertices (P : GraphPath G) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ P.length) :
    (slicePath P a b hab hb).vertexSet =
      {u | ∃ i : Fin (P.length+1), a ≤ i.val ∧ i.val ≤ b ∧ P.vertex i = u} := by
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    change i.val < b-a+1 at hi
    refine ⟨⟨a+i.val,by omega⟩,?_,?_,rfl⟩
    · change a ≤ a+i.val
      omega
    · change a+i.val ≤ b
      omega
  · rintro ⟨i,hi,hi',rfl⟩
    let k : Fin (b-a+1) := ⟨i.val-a,by omega⟩
    refine ⟨k,?_⟩
    apply congrArg P.vertex
    apply Fin.ext
    change a+(i.val-a) = i.val
    omega

private theorem slicePath_edges (P : GraphPath G) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ P.length) :
    (slicePath P a b hab hb).edgeSet =
      {e | ∃ i : Fin P.length, a ≤ i.val ∧ i.val < b ∧ P.edge i = e} := by
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    change i.val < b-a at hi
    refine ⟨⟨a+i.val,by omega⟩,?_,?_,rfl⟩
    · change a ≤ a+i.val
      omega
    · change a+i.val < b
      omega
  · rintro ⟨i,hi,hi',rfl⟩
    let k : Fin (b-a) := ⟨i.val-a,by omega⟩
    refine ⟨k,?_⟩
    apply congrArg P.edge
    apply Fin.ext
    change a+(i.val-a) = i.val
    omega


private theorem interval_edge_injective (p : GraphPath G) : Function.Injective p.edge := by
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

/-- Replace one indexed stretch of a path by a true shortcut meeting the
original path only at its endpoints. Edge and vertex tracking is on original
physical graph identities, not on a contraction or a length proxy. -/
theorem graphPath_replace_interval (p q : GraphPath G) (a b : Fin (p.length+1)) (hab : a < b)
    (hs : q.start = p.vertex a) (hf : q.finish = p.vertex b)
    (honly : p.vertexSet ∩ q.vertexSet ⊆ {p.vertex a,p.vertex b}) :
    ∃ r : GraphPath G, r.start = p.start ∧ r.finish = p.finish ∧
      r.vertexSet ⊆ p.vertexSet ∪ q.vertexSet ∧
      r.edgeSet = {e | ∃ k : Fin p.length, (k.val < a.val ∨ b.val ≤ k.val) ∧ p.edge k = e} ∪ q.edgeSet := by
  have hab' : a.val < b.val := hab
  have hal : a.val ≤ p.length := by have := a.isLt; omega
  have hbl : b.val ≤ p.length := by have := b.isLt; omega
  let A := slicePath p 0 a.val (by omega) hal
  let B := slicePath p b.val p.length hbl le_rfl
  have hAs : A.start = p.start := rfl
  have hAf : A.finish = p.vertex a := by
    change p.vertex _ = p.vertex a
    congr 1
    apply Fin.ext
    simp [A,slicePath]
  have hBs : B.start = p.vertex b := by
    change p.vertex _ = p.vertex b
    congr 1
  have hBf : B.finish = p.finish := by
    change p.vertex _ = p.vertex (Fin.last p.length)
    congr 1
    apply Fin.ext
    simp [B,slicePath]
    omega
  have hAv := slicePath_vertices p 0 a.val (by omega) hal
  have hBv := slicePath_vertices p b.val p.length hbl le_rfl
  change A.vertexSet = _ at hAv
  change B.vertexSet = _ at hBv
  have hAE := slicePath_edges p 0 a.val (by omega) hal
  have hBE := slicePath_edges p b.val p.length hbl le_rfl
  change A.edgeSet = _ at hAE
  change B.edgeSet = _ at hBE
  have hA' : A.vertexSet ⊆ p.vertexSet := by
    rw [hAv]
    rintro v ⟨k,_,_,rfl⟩
    exact ⟨k,rfl⟩
  have hB' : B.vertexSet ⊆ p.vertexSet := by
    rw [hBv]
    rintro v ⟨k,_,_,rfl⟩
    exact ⟨k,rfl⟩
  have hAq : A.vertexSet ∩ q.vertexSet = {A.finish} := by
    ext v
    constructor
    · rintro ⟨hAv',hqv⟩
      rcases honly ⟨hA' hAv',hqv⟩ with h | h
      · exact h.trans hAf.symm
      · rw [hAv] at hAv'
        obtain ⟨k,_,hk,hv⟩ := hAv'
        have h' : k = b := p.vertex_injective (hv.trans h)
        omega
    · rintro rfl
      exact ⟨⟨Fin.last A.length,rfl⟩,⟨0,hs.trans hAf.symm⟩⟩
  obtain ⟨U,_,hUs,hUf,hUv,hUe⟩ := graphPath_concat_exists A q (hAf.trans hs.symm) hAq
  have hUB : U.vertexSet ∩ B.vertexSet = {U.finish} := by
    ext v
    rw [hUv]
    constructor
    · rintro ⟨hv,hBv'⟩
      rcases hv with hv|hv
      · rw [hAv] at hv
        rw [hBv] at hBv'
        obtain ⟨k,_,hk,hv⟩ := hv
        obtain ⟨l,hl,_,hv'⟩ := hBv'
        have hkl : k = l := p.vertex_injective (hv.trans hv'.symm)
        omega
      · rcases honly ⟨hB' hBv',hv⟩ with h|h
        · rw [hBv] at hBv'
          obtain ⟨k,hk,_,hv'⟩ := hBv'
          have h' : k = a := p.vertex_injective (hv'.trans h)
          omega
        · exact h.trans (hUf.trans hf).symm
    · rintro rfl
      refine ⟨Or.inr ⟨Fin.last q.length,hUf.symm⟩,⟨0,?_⟩⟩
      exact hBs.trans (hUf.trans hf).symm
  obtain ⟨r,_,hrS,hrF,hRv,hRe⟩ :=
    graphPath_concat_exists U B (hUf.trans (hf.trans hBs.symm)) hUB
  refine ⟨r,hrS.trans (hUs.trans hAs),hrF.trans hBf,?_,?_⟩
  · rw [hRv,hUv]
    rintro v ((hv | hv) | hv)
    · exact Or.inl (hA' hv)
    · exact Or.inr hv
    · exact Or.inl (hB' hv)
  · rw [hRe,hUe,hAE,hBE]
    ext e
    constructor
    · rintro ((⟨k,_,hk,hke⟩ | hq) | ⟨k,hk,_,hke⟩)
      · exact Or.inl ⟨k,Or.inl hk,hke⟩
      · exact Or.inr hq
      · exact Or.inl ⟨k,Or.inr hk,hke⟩
    · rintro (⟨k,hk,hke⟩ | hq)
      · rcases hk with hk|hk
        · exact Or.inl (Or.inl ⟨k,Nat.zero_le _,hk,hke⟩)
        · exact Or.inr ⟨k,hk,k.isLt,hke⟩
      · exact Or.inl (Or.inr hq)

theorem graphPath_replace_interval_omits (p q : GraphPath G)
    (a b : Fin (p.length+1)) (hab : a < b)
    (hs : q.start = p.vertex a) (hf : q.finish = p.vertex b)
    (honly : p.vertexSet ∩ q.vertexSet ⊆ {p.vertex a,p.vertex b})
    (k : Fin p.length) (hak : a.val ≤ k.val) (hkb : k.val < b.val)
    (hkq : p.edge k ∉ q.edgeSet) :
    ∃ r : GraphPath G, r.start = p.start ∧ r.finish = p.finish ∧
      r.vertexSet ⊆ p.vertexSet ∪ q.vertexSet ∧ r.edgeSet ⊆ p.edgeSet ∪ q.edgeSet ∧
      p.edge k ∉ r.edgeSet := by
  obtain ⟨r,hS,hF,hV,hE⟩ := graphPath_replace_interval p q a b hab hs hf honly
  refine ⟨r,hS,hF,hV,?_,?_⟩
  · rw [hE]
    rintro e (⟨j,_,hj⟩ | hq)
    · exact Or.inl ⟨j,hj⟩
    · exact Or.inr hq
  · rw [hE]
    rintro (⟨j,hj,hje⟩ | hq)
    · have he : j = k := interval_edge_injective p hje
      subst j
      omega
    · exact hkq hq

#print axioms graphPath_replace_interval
#print axioms graphPath_replace_interval_omits

/-- A free shortcut with clear strict interior supplies a disjoint replacement
of the original paired path. An explicitly removed paid edge certifies that
the replacement is cheaper. -/
theorem graphPath_replacement_of_clear_shortcut
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L : PathLinkage G) (i : Fin L.count) (q : GraphPath G)
    (a b : Fin ((L.path i).length+1)) (hab : a < b)
    (hs : q.start = (L.path i).vertex a) (hf : q.finish = (L.path i).vertex b)
    (hclear : Disjoint (D.drawing.pathInterior q) (L.image D.drawing))
    (hq : q.edgeSet ⊆ nestedCircleEdges C)
    (k : Fin (L.path i).length) (hak : a.val ≤ k.val) (hkb : k.val < b.val)
    (hpaid : (L.path i).edge k ∉ nestedCircleEdges C) :
    ∃ r : GraphPath G, r.start = (L.path i).start ∧ r.finish = (L.path i).finish ∧
      (∀ j, j ≠ i → Disjoint r.vertexSet (L.path j).vertexSet) ∧
      r.edgeSet ⊆ (L.path i).edgeSet ∪ nestedCircleEdges C ∧
      (L.path i).edge k ∉ r.edgeSet := by
  let p := L.path i
  let d := D.drawing
  have hfreeEnd {v : G.Vertex} (hqv : v ∈ q.vertexSet)
      (hLv : d.vertexPoint v ∈ L.image d) : v = q.start ∨ v = q.finish := by
    have hm := (d.vertex_mem_pathImage_iff q v).mpr hqv
    have hn : d.vertexPoint v ∈ ({d.vertexPoint q.start,d.vertexPoint q.finish} : Set Plane) := by
      by_contra hn
      exact disjoint_left.mp hclear ⟨hm,hn⟩ hLv
    exact hn.elim (fun h => Or.inl (d.vertex_injective h))
      (fun h => Or.inr (d.vertex_injective h))
  have honly : p.vertexSet ∩ q.vertexSet ⊆ {p.vertex a,p.vertex b} := by
    intro v hv
    have hLv : d.vertexPoint v ∈ L.image d :=
      mem_iUnion.mpr ⟨i,(d.vertex_mem_pathImage_iff p v).mpr hv.1⟩
    rcases hfreeEnd hv.2 hLv with h|h
    · exact Or.inl (h.trans hs)
    · exact Or.inr (h.trans hf)
  obtain ⟨r,hr₁,hr₂,hrV,hrE,hrOff⟩ :=
    graphPath_replace_interval_omits p q a b hab hs hf honly k hak hkb
      (fun h => hpaid (hq h))
  refine ⟨r,hr₁,hr₂,?_,hrE.trans (union_subset_union_right _ hq),hrOff⟩
  intro j hj
  refine disjoint_left.mpr (fun v hv hjv => ?_)
  have hsep := disjoint_left.mp (L.disjoint_vertices i j (Ne.symm hj))
  rcases hrV hv with hp | hqv
  · exact hsep hp hjv
  · have hLv : d.vertexPoint v ∈ L.image d :=
      mem_iUnion.mpr ⟨j,(d.vertex_mem_pathImage_iff (L.path j) v).mpr hjv⟩
    rcases hfreeEnd hqv hLv with hs'|hf'
    · exact hsep ⟨a,(hs'.trans hs).symm⟩ hjv
    · exact hsep ⟨b,(hf'.trans hf).symm⟩ hjv

private theorem edge_endpoint_mem_cycle_for_splice (P : GraphCycle G)
    {e : G.Edge} (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet ∧ G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨⟨i,h1.symm⟩,⟨_,h2.symm⟩⟩
  · exact ⟨⟨_,h1.symm⟩,⟨i,h2.symm⟩⟩

/-- An edge incident to the base circle, but not its edge, is paid. It
cannot be an edge of any different circle because their vertices are disjoint. -/
theorem not_nestedCircleEdges_of_incident_base
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (j : Fin n) (e : G.Edge) (v : G.Vertex) (hv : v ∈ (C.circle j).cycle.vertexSet)
    (hinc : G.IncidentAt e v) (hne : e ∉ (C.circle j).cycle.edgeSet) :
    e ∉ nestedCircleEdges C := by
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  by_cases hkj : k = j
  · exact hne (hkj ▸ hk)
  · have hd := disjoint_left.mp (C.vertices_disjoint k j hkj)
    obtain ⟨hs,hf⟩ := edge_endpoint_mem_cycle_for_splice _ hk
    exact hd (hinc.elim (fun h => h ▸ hs) (fun h => h ▸ hf)) hv

#print axioms graphPath_replacement_of_clear_shortcut
#print axioms not_nestedCircleEdges_of_incident_base

private theorem splice_path_image_mono (d : LocalDrawing G) (p q : GraphPath G)
    (hv : p.vertexSet ⊆ q.vertexSet) (he : p.edgeSet ⊆ q.edgeSet) :
    d.pathImage p ⊆ d.pathImage q := by
  rintro z (hz|hz)
  · left
    obtain ⟨v,hv',h⟩ := hz
    exact ⟨v,hv hv',h⟩
  · right
    obtain ⟨e,he'⟩ := mem_iUnion.mp hz
    obtain ⟨hE,hz⟩ := mem_iUnion.mp he'
    exact mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he hE,hz⟩⟩

/-- The indexed original graph slice between two graph vertices coincides
with any certified simple subarc of the whole path having those endpoints. -/
private theorem slicePath_image_eq_arc (d : LocalDrawing G) (p : GraphPath G)
    (hlocal : ∀ e : G.Edge, e ∈ d.localEdges)
    (a b : Fin (p.length+1)) (hab : a < b)
    (U : Set Plane) (hU : U ⊆ d.pathImage p)
    (hAU : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' U)
      (Q23.External.planeHomeomorph.symm (d.vertexPoint (p.vertex a)))
      (Q23.External.planeHomeomorph.symm (d.vertexPoint (p.vertex b)))) :
    d.pathImage (slicePath p a.val b.val (by exact hab.le) (by have := b.isLt; omega)) = U := by
  have hab' : a.val < b.val := hab
  have hb' : b.val ≤ p.length := Nat.le_of_lt_succ b.isLt
  let H := Q23.External.planeHomeomorph
  let q := slicePath p a.val b.val hab.le hb'
  have hq : 0 < q.length := by change 0 < b.val-a.val; omega
  have hp : 0 < p.length := by omega
  have hqS : q.start = p.vertex a := by
    change p.vertex _ = p.vertex a
    congr 1
  have hqF : q.finish = p.vertex b := by
    change p.vertex _ = p.vertex b
    congr 1
    apply Fin.ext
    simp [q,slicePath]
    omega
  have hs : d.pathImage q ⊆ d.pathImage p := by
    apply splice_path_image_mono
    · change (slicePath _ _ _ _ _).vertexSet ⊆ _
      rw [slicePath_vertices]
      rintro v ⟨k,_,_,rfl⟩
      exact ⟨k,rfl⟩
    · change (slicePath _ _ _ _ _).edgeSet ⊆ _
      rw [slicePath_edges]
      rintro e ⟨k,_,_,rfl⟩
      exact ⟨k,rfl⟩
  obtain ⟨F,hF,hRF⟩ := d.drawn_path_arc p hp (fun e _ => hlocal e)
  obtain ⟨f,hf,hrf⟩ := d.drawn_path_arc q hq (fun e _ => hlocal e)
  have hA := Path.q23_schoenflies_isArcBetween F hF
  have hB := Path.q23_schoenflies_isArcBetween f hf
  rw [hRF] at hA
  rw [hrf,hqS,hqF] at hB
  exact H.surjective.preimage_injective
    (hB.eq_of_subset_arc hAU hA (preimage_mono hs) (preimage_mono hU))

/-- The first original edge of a strict boundary-to-boundary arc is paid. -/
theorem paid_edge_of_base_departure
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L : PathLinkage G) (i : Fin L.count) (j : Fin n)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (a b : Fin ((L.path i).length+1)) (hab : a < b)
    (hbase : (L.path i).vertex a ∈ (C.circle j).cycle.vertexSet)
    (U : Set Plane) (hU : U ⊆ D.drawing.pathImage (L.path i))
    (hAU : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' U)
      (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint ((L.path i).vertex a)))
      (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint ((L.path i).vertex b))))
    (hOutside : U \ {D.drawing.vertexPoint ((L.path i).vertex a),
      D.drawing.vertexPoint ((L.path i).vertex b)} ⊆ (C.circle j).disk.boundaryᶜ) :
    ∃ k : Fin (L.path i).length, k.val = a.val ∧
      (L.path i).edge k ∉ nestedCircleEdges C := by
  let p := L.path i
  let d := D.drawing
  have hab' : a.val < b.val := hab
  have hb' : b.val ≤ p.length := Nat.le_of_lt_succ b.isLt
  let k : Fin p.length := ⟨a.val,by omega⟩
  let e := p.edge k
  let s := slicePath p a.val b.val hab.le hb'
  have hEq : d.pathImage s = U := slicePath_image_eq_arc d p hlocal a b hab U hU hAU
  have heS : e ∈ s.edgeSet := by
    change e ∈ (slicePath _ _ _ _ _).edgeSet
    rw [slicePath_edges]
    exact ⟨k,le_rfl,hab',rfl⟩
  have hne : e ∉ (C.circle j).cycle.edgeSet := by
    intro hEc
    let t : UnitInterval := ⟨1/2,by norm_num⟩
    have ht0 : t ≠ intervalZero := by
      intro hh
      have := congrArg Subtype.val hh
      norm_num [t,intervalZero] at this
    have ht1 : t ≠ intervalOne := by
      intro hh
      have := congrArg Subtype.val hh
      norm_num [t,intervalOne] at this
    let z := d.edgeArc e (hlocal e) t
    have hzI : z ∈ d.edgeImage e := mem_iUnion.mpr ⟨hlocal e,t,rfl⟩
    have hzU : z ∈ U := hEq ▸ Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨heS,hzI⟩⟩)
    have hzB : z ∈ (C.circle j).disk.boundary := (C.circle j).image_eq_boundary ▸
      Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hEc,hzI⟩⟩)
    apply hOutside ⟨hzU,?_⟩ hzB
    rintro (h|h)
    · exact d.arc_avoids_vertices _ _ _ ht0 ht1 _ h
    · exact d.arc_avoids_vertices _ _ _ ht0 ht1 _ h
  have hinc : G.IncidentAt e (p.vertex a) := by
    rcases p.incidence k with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hPaid := not_nestedCircleEdges_of_incident_base C j e _ hbase hinc hne
  exact ⟨k,rfl,hPaid⟩

/-- Replacing an exterior ear by a clear original base-circle path drops at
least the first edge of the ear: its midpoint is off the base boundary, and
its initial vertex is on the base, so that edge is off every nested circle. -/
theorem graphPath_replacement_of_exterior_ear
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L : PathLinkage G) (i : Fin L.count) (j : Fin n)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (q : GraphPath G) (hq : q.edgeSet ⊆ (C.circle j).cycle.edgeSet)
    (a b : Fin ((L.path i).length+1)) (hab : a < b)
    (hs : q.start = (L.path i).vertex a) (hf : q.finish = (L.path i).vertex b)
    (hbase : (L.path i).vertex a ∈ (C.circle j).cycle.vertexSet)
    (hclear : Disjoint (D.drawing.pathInterior q) (L.image D.drawing))
    (U : Set Plane) (hU : U ⊆ D.drawing.pathImage (L.path i))
    (hAU : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' U)
      (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint ((L.path i).vertex a)))
      (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint ((L.path i).vertex b))))
    (hOutside : U \ {D.drawing.vertexPoint ((L.path i).vertex a),
      D.drawing.vertexPoint ((L.path i).vertex b)} ⊆ (C.circle j).disk.boundaryᶜ) :
    ∃ r : GraphPath G, r.start = (L.path i).start ∧ r.finish = (L.path i).finish ∧
      (∀ j, j ≠ i → Disjoint r.vertexSet (L.path j).vertexSet) ∧
      r.edgeSet ⊆ (L.path i).edgeSet ∪ nestedCircleEdges C ∧
      ∃ e ∈ (L.path i).edgeSet, e ∉ r.edgeSet ∧ e ∉ nestedCircleEdges C := by
  have hab' : a.val < b.val := hab
  obtain ⟨k,hk,hPaid⟩ := paid_edge_of_base_departure C L i j hlocal a b hab hbase U hU hAU hOutside
  have hqFree : q.edgeSet ⊆ nestedCircleEdges C := fun _ h => mem_iUnion.mpr ⟨j,hq h⟩
  obtain ⟨r,hrS,hrF,hrD,hrE,hrem⟩ :=
    graphPath_replacement_of_clear_shortcut C L i q a b hab hs hf hclear hqFree
      k (by omega) (by omega) hPaid
  exact ⟨r,hrS,hrF,hrD,hrE,_,⟨k,rfl⟩,hrem,hPaid⟩

#print axioms graphPath_replacement_of_exterior_ear

/-- Graph-theoretic cheapest-linkage contradiction used in both the interior
successor shortcut and the exterior semicord shortcut. A real base-circle
path avoids all linkage except its ends and replaces a real subarc whose
strict interior is off the base boundary. -/
theorem CheapestPairedLinkage.no_clear_base_shortcut
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L : PathLinkage G) (hcheap : CheapestPairedLinkage C L)
    (i : Fin L.count) (j : Fin n)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (q : GraphPath G) (hq : q.edgeSet ⊆ (C.circle j).cycle.edgeSet)
    (hs : q.start ∈ (L.path i).vertexSet) (hf : q.finish ∈ (L.path i).vertexSet)
    (hne : q.start ≠ q.finish)
    (hsC : q.start ∈ (C.circle j).cycle.vertexSet) (hfC : q.finish ∈ (C.circle j).cycle.vertexSet)
    (hclear : Disjoint (D.drawing.pathInterior q) (L.image D.drawing))
    (U : Set Plane) (hU : U ⊆ D.drawing.pathImage (L.path i))
    (hAU : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' U)
      (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint q.start))
      (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint q.finish)))
    (hOutside : U \ {D.drawing.vertexPoint q.start,D.drawing.vertexPoint q.finish} ⊆
      (C.circle j).disk.boundaryᶜ) : False := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hf
  have hab : a ≠ b := fun h => hne (ha.symm.trans (h ▸ hb))
  have stop (u v : Fin ((L.path i).length+1)) (huv : u < v) (P : GraphPath G)
      (hPE : P.edgeSet ⊆ (C.circle j).cycle.edgeSet)
      (hs : P.start = (L.path i).vertex u) (hf : P.finish = (L.path i).vertex v)
      (hsC : P.start ∈ (C.circle j).cycle.vertexSet)
      (hPc : Disjoint (D.drawing.pathInterior P) (L.image D.drawing))
      (hA : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' U)
        (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint P.start))
        (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint P.finish)))
      (hO : U \ {D.drawing.vertexPoint P.start,D.drawing.vertexPoint P.finish} ⊆
        (C.circle j).disk.boundaryᶜ) : False := by
    rw [hs,hf] at hA hO
    obtain ⟨r,hrS,hrF,hrD,hrE,e,heP,hen,heo⟩ :=
      graphPath_replacement_of_exterior_ear C L i j hlocal P hPE u v huv
        hs hf (hs ▸ hsC) hPc U hU hA hO
    exact CheapestPairedLinkage.no_replacement C L hcheap i r hrS hrF hrD hrE e heP hen heo
  rcases lt_or_gt_of_ne hab with h|h
  · exact stop a b h q hq ha.symm hb.symm hsC hclear hAU hOutside
  · obtain ⟨r,_,hrs,hrf,hrv,hre⟩ := graphPath_reverse_exists q
    have hEq : D.drawing.pathInterior r = D.drawing.pathInterior q := by
      change D.drawing.graphImage r.vertexSet r.edgeSet \ _ = D.drawing.graphImage q.vertexSet q.edgeSet \ _
      rw [hrv,hre,hrs,hrf,Set.pair_comm]
    have hE : r.edgeSet ⊆ (C.circle j).cycle.edgeSet := hre ▸ hq
    have hA := hAU.reverse
    rw [← hrs,← hrf] at hA
    have hO : U \ {D.drawing.vertexPoint r.start,D.drawing.vertexPoint r.finish} ⊆
        (C.circle j).disk.boundaryᶜ := by
      rw [hrs,hrf,Set.pair_comm]
      exact hOutside
    exact stop b a h r hE (hrs.trans hb.symm) (hrf.trans ha.symm)
      (hrs ▸ hfC) (hEq ▸ hclear) hA hO

#print axioms CheapestPairedLinkage.no_clear_base_shortcut

/-- A free path connecting opposite sides of a paid linkage edge necessarily
meets a different linkage path. Self-contacts along that free path do not
block the argument: choose a closest pair of oppositely labeled contacts
and splice between them. -/
theorem CheapestPairedLinkage.no_free_bridge_avoiding_other_paths
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L : PathLinkage G) (hcheap : CheapestPairedLinkage C L) (i : Fin L.count)
    (Q : GraphPath G) (hQpos : 0 < Q.length) (hQfree : Q.edgeSet ⊆ nestedCircleEdges C)
    (a b : Fin ((L.path i).length+1)) (k : Fin (L.path i).length)
    (hak : a.val ≤ k.val) (hkb : k.val < b.val)
    (hPaid : (L.path i).edge k ∉ nestedCircleEdges C)
    (hQends : (Q.start = (L.path i).vertex a ∧ Q.finish = (L.path i).vertex b) ∨
      (Q.start = (L.path i).vertex b ∧ Q.finish = (L.path i).vertex a))
    (hOther : ∀ j, j ≠ i → Disjoint Q.vertexSet (L.path j).vertexSet) : False := by
  classical
  let Dst (m : ℕ) := ∃ u v : Fin (Q.length+1), u < v ∧ v.val-u.val = m ∧
    ∃ s t : Fin ((L.path i).length+1),
      s.val ≤ k.val ∧ k.val < t.val ∧
      ((Q.vertex u = (L.path i).vertex s ∧ Q.vertex v = (L.path i).vertex t) ∨
        (Q.vertex u = (L.path i).vertex t ∧ Q.vertex v = (L.path i).vertex s))
  have hex : ∃ m, Dst m := by
    refine ⟨Q.length,0,Fin.last Q.length,?_,by simp,a,b,hak,hkb,hQends⟩
    exact (show 0 < Q.length from hQpos)
  obtain ⟨u,v,huv,hm,s,t,hsk,hkt,hor⟩ := Nat.find_spec hex
  have huv' : u.val < v.val := huv
  have hst : s < t := (show s.val < t.val by omega)
  have hNoMiddle (w : Fin (Q.length+1)) (huw : u < w) (hwv : w < v) :
      Q.vertex w ∉ (L.path i).vertexSet := by
    have huw' : u.val < w.val := huw
    have hwv' : w.val < v.val := hwv
    rintro ⟨r,hr⟩
    by_cases hrk : r.val ≤ k.val
    · rcases hor with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · have hh : Dst (v.val-w.val) := ⟨w,v,hwv,rfl,r,t,hrk,hkt,Or.inl ⟨hr.symm,hv⟩⟩
        have := Nat.find_min' hex hh
        omega
      · have hh : Dst (w.val-u.val) := ⟨u,w,huw,rfl,r,t,hrk,hkt,Or.inr ⟨hu,hr.symm⟩⟩
        have := Nat.find_min' hex hh
        omega
    · have hkr : k.val < r.val := by omega
      rcases hor with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · have hh : Dst (w.val-u.val) := ⟨u,w,huw,rfl,s,r,hsk,hkr,Or.inl ⟨hu,hr.symm⟩⟩
        have := Nat.find_min' hex hh
        omega
      · have hh : Dst (v.val-w.val) := ⟨w,v,hwv,rfl,s,r,hsk,hkr,Or.inr ⟨hr.symm,hv⟩⟩
        have := Nat.find_min' hex hh
        omega
  let R := slicePath Q u.val v.val huv.le (Nat.le_of_lt_succ v.isLt)
  have hRs : R.start = Q.vertex u := by
    change Q.vertex _ = Q.vertex u
    congr 1
  have hRf : R.finish = Q.vertex v := by
    change Q.vertex _ = Q.vertex v
    congr 1
    apply Fin.ext
    simp [R,slicePath]
    omega
  have hRv : R.vertexSet ⊆ Q.vertexSet := by
    change (slicePath _ _ _ _ _).vertexSet ⊆ _
    rw [slicePath_vertices]
    rintro x ⟨w,_,_,rfl⟩
    exact ⟨w,rfl⟩
  have hRfree : R.edgeSet ⊆ nestedCircleEdges C := by
    change (slicePath _ _ _ _ _).edgeSet ⊆ _
    rw [slicePath_edges]
    rintro e ⟨w,_,_,rfl⟩
    exact hQfree ⟨w,rfl⟩
  have hRonly : (L.path i).vertexSet ∩ R.vertexSet ⊆
      {(L.path i).vertex s,(L.path i).vertex t} := by
    rintro x ⟨hxL,hxR⟩
    change x ∈ (slicePath _ _ _ _ _).vertexSet at hxR
    rw [slicePath_vertices] at hxR
    obtain ⟨w,huw,hwv,rfl⟩ := hxR
    by_cases hwu : w = u
    · subst w
      rcases hor with h|h
      · exact Or.inl h.1
      · exact Or.inr h.1
    by_cases hwv' : w = v
    · subst w
      rcases hor with h|h
      · exact Or.inr h.2
      · exact Or.inl h.2
    exact (hNoMiddle w (lt_of_le_of_ne huw (Ne.symm hwu)) (lt_of_le_of_ne hwv hwv') hxL).elim
  have stop (P : GraphPath G)
      (hs : P.start = (L.path i).vertex s) (hf : P.finish = (L.path i).vertex t)
      (hv : P.vertexSet = R.vertexSet) (he : P.edgeSet = R.edgeSet) : False := by
    have hPfree : P.edgeSet ⊆ nestedCircleEdges C := he ▸ hRfree
    have hPonly : (L.path i).vertexSet ∩ P.vertexSet ⊆ {(L.path i).vertex s,(L.path i).vertex t} :=
      hv ▸ hRonly
    obtain ⟨Z,hZs,hZf,hZv,hZe,hZoff⟩ := graphPath_replace_interval_omits
      (L.path i) P s t hst hs hf hPonly k hsk hkt (fun h => hPaid (hPfree h))
    have hZD (j : Fin L.count) (hj : j ≠ i) : Disjoint Z.vertexSet (L.path j).vertexSet := by
      refine disjoint_left.mpr fun x hx hxj => ?_
      rcases hZv hx with h|h
      · exact disjoint_left.mp (L.disjoint_vertices i j (Ne.symm hj)) h hxj
      · exact disjoint_left.mp (hOther j hj) (hRv (hv ▸ h)) hxj
    exact CheapestPairedLinkage.no_replacement C L hcheap i Z hZs hZf hZD
      (hZe.trans (union_subset_union_right _ hPfree)) _ ⟨k,rfl⟩ hZoff hPaid
  rcases hor with ⟨hs,hf⟩|⟨hs,hf⟩
  · exact stop R (hRs.trans hs) (hRf.trans hf) rfl rfl
  · obtain ⟨r,_,hrs,hrf,hrv,hre⟩ := graphPath_reverse_exists R
    exact stop r (hrs.trans (hRf.trans hf)) (hrf.trans (hRs.trans hs)) hrv hre

#print axioms CheapestPairedLinkage.no_free_bridge_avoiding_other_paths

/-- A shortcut on an actual base circle that bypasses a boundary-to-boundary
off-base arc must meet a different linkage path; meeting the same path
does not block a free bridge. -/
theorem CheapestPairedLinkage.free_base_bridge_hits_other_path
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L : PathLinkage G) (hcheap : CheapestPairedLinkage C L)
    (i : Fin L.count) (j : Fin n)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges)
    (q : GraphPath G) (hqpos : 0 < q.length) (hq : q.edgeSet ⊆ (C.circle j).cycle.edgeSet)
    (hs : q.start ∈ (L.path i).vertexSet) (hf : q.finish ∈ (L.path i).vertexSet)
    (hne : q.start ≠ q.finish)
    (hsC : q.start ∈ (C.circle j).cycle.vertexSet) (hfC : q.finish ∈ (C.circle j).cycle.vertexSet)
    (U : Set Plane) (hU : U ⊆ D.drawing.pathImage (L.path i))
    (hAU : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' U)
      (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint q.start))
      (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint q.finish)))
    (hOutside : U \ {D.drawing.vertexPoint q.start,D.drawing.vertexPoint q.finish} ⊆
      (C.circle j).disk.boundaryᶜ) :
    ∃ t : Fin L.count, t ≠ i ∧ (q.vertexSet ∩ (L.path t).vertexSet).Nonempty := by
  classical
  by_contra! hn
  have hOther : ∀ t, t ≠ i → Disjoint q.vertexSet (L.path t).vertexSet := by
    intro t ht
    refine disjoint_left.mpr fun x hq hx => ?_
    have h : x ∈ q.vertexSet ∩ (L.path t).vertexSet := ⟨hq,hx⟩
    rw [hn t ht] at h
    exact h
  have hQfree : q.edgeSet ⊆ nestedCircleEdges C := fun _ h => mem_iUnion.mpr ⟨j,hq h⟩
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hf
  have hab : a ≠ b := fun h => hne (ha.symm.trans (h ▸ hb))
  have finish (u v : Fin ((L.path i).length+1)) (huv : u < v)
      (hbase : (L.path i).vertex u ∈ (C.circle j).cycle.vertexSet)
      (hAU : Schoenflies.IsArcBetween (Q23.External.planeHomeomorph ⁻¹' U)
        (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint ((L.path i).vertex u)))
        (Q23.External.planeHomeomorph.symm (D.drawing.vertexPoint ((L.path i).vertex v))))
      (hO : U \ {D.drawing.vertexPoint ((L.path i).vertex u),
        D.drawing.vertexPoint ((L.path i).vertex v)} ⊆ (C.circle j).disk.boundaryᶜ)
      (hends : (q.start = (L.path i).vertex u ∧ q.finish = (L.path i).vertex v) ∨
        (q.start = (L.path i).vertex v ∧ q.finish = (L.path i).vertex u)) : False := by
    obtain ⟨k,hk,hPaid⟩ := paid_edge_of_base_departure C L i j hlocal u v huv hbase U hU hAU hO
    have huv' : u.val < v.val := huv
    exact CheapestPairedLinkage.no_free_bridge_avoiding_other_paths C L hcheap i q hqpos
      hQfree u v k hk.ge (by omega) hPaid hends hOther
  rcases lt_or_gt_of_ne hab with h|h
  · exact finish a b h (ha.symm ▸ hsC) (by simpa only [ha,hb] using hAU)
      (by simpa only [ha,hb] using hOutside) (Or.inl ⟨ha.symm,hb.symm⟩)
  · exact finish b a h (hb.symm ▸ hfC) (by simpa only [ha,hb] using hAU.reverse)
      (by simpa only [ha,hb,Set.pair_comm] using hOutside) (Or.inr ⟨ha.symm,hb.symm⟩)

#print axioms paid_edge_of_base_departure
#print axioms CheapestPairedLinkage.free_base_bridge_hits_other_path
end Q23.Repair
