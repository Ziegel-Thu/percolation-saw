import RepairSchoenfliesInside
import Schoenflies.PolyArcRealize
import Schoenflies.TwoArcs

open Set Metric
namespace Q23.Repair

local notation "E" => Schoenflies.Plane
local notation "I" => (Set.Icc (0 : ℝ) 1)
local notation "JCurve" => Schoenflies.IsJordanCurve
local notation "Arc" => Schoenflies.IsArcBetween

private theorem arc_two_loops {A P : Set E} {a b : E}
    (hP : Arc P a b) (hA : Arc A b a)
    (hmeet : ∀ z ∈ P, z ∈ A → z = a ∨ z = b) :
    ∃ f g : ℝ → E, Schoenflies.IsLoop (Schoenflies.concatenate f g) ∧
      f '' I = P ∧ g '' I = A := by
  obtain ⟨f,hfc,hfi,hfr,hf0,hf1⟩ := hP
  obtain ⟨g,hgc,hgi,hgr,hg0,hg1⟩ := hA
  refine ⟨f,g,Schoenflies.IsLoop.concatenate hfc hfi hgc hgi
    (hf1.trans hg0.symm) (hg1.trans hf0.symm) ?_,hfr,hgr⟩
  simpa only [hfr,hgr,hf0,hf1] using hmeet

private theorem loop_isJordanCurve {f : ℝ → E} (h : Schoenflies.IsLoop f) :
    JCurve (f '' I) := ⟨f,h,rfl⟩

/-- Any arc completed to a Jordan loop can be mapped to a polygonal arc
by an ambient homeomorphism, with no regularity assumed on the original arc. -/
theorem exists_ambient_homeomorph_polygonal_arc {A P : Set E} {a b : E}
    (hP : Arc P a b) (hA : Arc A b a)
    (hmeet : ∀ z ∈ P, z ∈ A → z = a ∨ z = b) :
    ∃ T : E ≃ₜ E,
      Schoenflies.IsPolygonal (T '' P) := by
  obtain ⟨f,g,hfg,hf,hg⟩ := arc_two_loops hP hA hmeet
  obtain ⟨u,v,huv,hu,hv⟩ := arc_two_loops
    Schoenflies.isArcBetween_upperSides Schoenflies.isArcBetween_lowerSides
    Schoenflies.upperSides_meet_lowerSides
  obtain ⟨e,he⟩ := hfg.exists_homeomorph huv
  obtain ⟨T,hT⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (loop_isJordanCurve hfg) (loop_isJordanCurve huv) e
  have htu (x : ℝ) (hx : x ∈ I) : T (f x) = u x := by
    have ht : x/2 ∈ I := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hle : x/2 ≤ 1/2 := by linarith [hx.2]
    have hEq := (hT ⟨Schoenflies.concatenate f g (x/2),mem_image_of_mem _ ht⟩).trans (he _ ht)
    simpa only [Schoenflies.concatenate_of_le hle,show 2*(x/2) = x by ring] using hEq
  have hImage : T '' P = Schoenflies.sideTop ∪ Schoenflies.sideLeft := by
    rw [← hf,← hu]
    ext z
    constructor
    · rintro ⟨w,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(htu x hx).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f x,⟨x,hx,rfl⟩,htu x hx⟩
  refine ⟨T,?_⟩
  rw [hImage]
  exact (Schoenflies.isPolygonal_segment _ _).union (Schoenflies.isPolygonal_segment _ _)
    ⟨Schoenflies.cornerNW,Schoenflies.isArcBetween_sideTop.right_mem,
      Schoenflies.isArcBetween_sideLeft.left_mem⟩

private theorem homeomorph_image_isBounded (T : E ≃ₜ E) (S : Set E) :
    Bornology.IsBounded (T '' S) ↔ Bornology.IsBounded S := by
  have one (h : E ≃ₜ E) (R : Set E) (hr : Bornology.IsBounded R) :
      Bornology.IsBounded (h '' R) := by
    obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:E)).mp hr
    exact ((isCompact_closedBall (0:E) r).image h.continuous).isBounded.subset (image_mono hr)
  constructor
  · intro h
    have hs := one T.symm (T '' S) h
    rw [← image_comp,Homeomorph.symm_comp_self,Set.image_id] at hs
    exact hs
  · exact one T S

private theorem homeomorph_image_inside (T : E ≃ₜ E) (C : Set E) :
    T '' Schoenflies.inside C = Schoenflies.inside (T '' C) := by
  have hc : T '' Cᶜ = (T '' C)ᶜ := T.image_compl C
  have hmem (x : E) : T x ∉ T '' C ↔ x ∉ C := by
    rw [← Set.mem_preimage,T.injective.preimage_image]
  ext y
  obtain ⟨x,rfl⟩ := T.surjective y
  constructor
  · rintro ⟨w,hw,hEq⟩
    obtain rfl := T.injective hEq
    have hh := T.image_connectedComponentIn (s := Cᶜ) hw.1
    rw [hc] at hh
    exact ⟨(hmem _).mpr hw.1,hh ▸ (homeomorph_image_isBounded T _).mpr hw.2⟩
  · intro hy
    have hx := (hmem _).mp hy.1
    have hh := T.image_connectedComponentIn (s := Cᶜ) (show x ∈ Cᶜ from hx)
    rw [hc] at hh
    exact ⟨x,⟨hx,(homeomorph_image_isBounded T _).mp (hh.symm ▸ hy.2)⟩,rfl⟩

private theorem homeomorph_image_arc (T : E ≃ₜ E) {A : Set E} {a b : E} (h : Arc A a b) :
    Arc (T '' A) (T a) (T b) := by
  obtain ⟨f,hf,hi,hr,h₀,h₁⟩ := h
  refine ⟨T ∘ f,T.continuous.comp_continuousOn hf,fun _ hx _ hy he => hi hx hy (T.injective he),
    ?_,congrArg T h₀,congrArg T h₁⟩
  rw [Set.image_comp,hr]

private theorem homeomorph_image_jordan (T : E ≃ₜ E) {C : Set E} (h : JCurve C) :
    JCurve (T '' C) := by
  obtain ⟨f,hf,hr⟩ := h
  refine ⟨T ∘ f, ⟨T.continuous.comp_continuousOn hf.continuousOn,congrArg T hf.closes,
    fun _ hx _ hy hh => hf.injOn hx hy (T.injective hh)⟩,?_⟩
  rw [Set.image_comp,hr]

/-- Crosscut components for arbitrary Jordan arcs. In the proof, an ambient
Schönflies homeomorphism makes only the crosscut polygonal; it need not make
the boundary of the surrounding domain polygonal. -/
theorem schoenflies_crosscut_exact {C P A₁ A₂ : Set E} {p q : E}
    (hC : JCurve C) (hP : Arc P p q) (hp : p ∈ C) (hq : q ∈ C)
    (hinside : P \ {p,q} ⊆ Schoenflies.inside C)
    (hcut : Schoenflies.IsCutPair C p q A₁ A₂) :
    Schoenflies.inside C \ P =
      Schoenflies.inside (A₁ ∪ P) ∪ Schoenflies.inside (A₂ ∪ P) ∧
    Disjoint (Schoenflies.inside (A₁ ∪ P)) (Schoenflies.inside (A₂ ∪ P)) ∧
    (Schoenflies.inside (A₁ ∪ P)).Nonempty ∧ (Schoenflies.inside (A₂ ∪ P)).Nonempty ∧
    (∀ z ∈ Schoenflies.inside (A₁ ∪ P), connectedComponentIn (Schoenflies.inside C \ P) z =
      Schoenflies.inside (A₁ ∪ P)) ∧
    (∀ z ∈ Schoenflies.inside (A₂ ∪ P), connectedComponentIn (Schoenflies.inside C \ P) z =
      Schoenflies.inside (A₂ ∪ P)) ∧
    closure (Schoenflies.inside (A₁ ∪ P)) ∩ C = A₁ ∧
    closure (Schoenflies.inside (A₂ ∪ P)) ∩ C = A₂ := by
  have hpmeet : ∀ z ∈ P, z ∈ A₁ → z = p ∨ z = q := by
    intro z hz hz₁
    by_contra! hn
    exact (hinside ⟨hz,by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using hn⟩).1
      (hcut.fst_subset hz₁)
  obtain ⟨T,hpoly⟩ := exists_ambient_homeomorph_polygonal_arc hP hcut.fst.reverse hpmeet
  have hins : T '' Schoenflies.inside C = Schoenflies.inside (T '' C) :=
    homeomorph_image_inside T C
  have hP' : Schoenflies.IsCrosscut (T '' C) (T '' P) (T p) (T q) := by
    refine ⟨homeomorph_image_jordan T hC,homeomorph_image_arc T hP,hpoly,
      mem_image_of_mem _ hp,mem_image_of_mem _ hq,?_⟩
    rw [← hins]
    rintro z ⟨⟨x,hx,rfl⟩,hnot⟩
    refine ⟨x,hinside ⟨hx,?_⟩,rfl⟩
    rintro (rfl | rfl)
    · exact hnot (Or.inl rfl)
    · exact hnot (Or.inr rfl)
  have hcut' : Schoenflies.IsCutPair (T '' C) (T p) (T q) (T '' A₁) (T '' A₂) := by
    refine ⟨homeomorph_image_arc T hcut.fst,homeomorph_image_arc T hcut.snd,?_,?_⟩
    · rw [← image_union,hcut.union_eq]
    · rw [← Set.image_inter T.injective,hcut.inter_eq]
      rw [Set.image_insert_eq,Set.image_singleton]
  obtain ⟨hc',hd',hn₁',hn₂',_,hcmp₁',hcmp₂',_,hcl₁',hcl₂'⟩ :=
    Schoenflies.general_crosscut' (fun _ => Schoenflies.jordan_curve_theorem) hP' hcut'
  have hI₁ : Schoenflies.inside (T '' A₁ ∪ T '' P) =
      T '' Schoenflies.inside (A₁ ∪ P) := by rw [← image_union,homeomorph_image_inside]
  have hI₂ : Schoenflies.inside (T '' A₂ ∪ T '' P) =
      T '' Schoenflies.inside (A₂ ∪ P) := by rw [← image_union,homeomorph_image_inside]
  rw [hI₁,hI₂,← hins,← Set.image_sdiff T.injective,← image_union] at hc'
  have hc := T.injective.image_injective hc'
  rw [hI₁,hI₂] at hd'
  have hd : Disjoint (Schoenflies.inside (A₁ ∪ P)) (Schoenflies.inside (A₂ ∪ P)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp hd' (mem_image_of_mem T hx) (mem_image_of_mem T hy)
  have cmp {A : Set E} (hI : Schoenflies.inside (T '' A ∪ T '' P) =
      T '' Schoenflies.inside (A ∪ P))
      (hcmp : ∀ z ∈ Schoenflies.inside (T '' A ∪ T '' P),
        connectedComponentIn (Schoenflies.inside (T '' C) \ T '' P) z =
          Schoenflies.inside (T '' A ∪ T '' P))
      (hsub : Schoenflies.inside (A ∪ P) ⊆ Schoenflies.inside C \ P) :
      ∀ z ∈ Schoenflies.inside (A ∪ P), connectedComponentIn (Schoenflies.inside C \ P) z =
        Schoenflies.inside (A ∪ P) := by
    intro z hz
    have h := hcmp (T z) (hI.symm ▸ mem_image_of_mem T hz)
    rw [hI,← hins,← Set.image_sdiff T.injective,← T.image_connectedComponentIn (hsub hz)] at h
    exact T.injective.image_injective h
  rw [hI₁] at hn₁'
  rw [hI₂] at hn₂'
  refine ⟨hc,hd,Set.Nonempty.of_image hn₁',Set.Nonempty.of_image hn₂',
    cmp hI₁ hcmp₁' (by rw [hc]; exact subset_union_left),
    cmp hI₂ hcmp₂' (by rw [hc]; exact subset_union_right),?_,?_⟩
  · rw [hI₁,← T.image_closure,← Set.image_inter T.injective] at hcl₁'
    exact T.injective.image_injective hcl₁'
  · rw [hI₂,← T.image_closure,← Set.image_inter T.injective] at hcl₂'
    exact T.injective.image_injective hcl₂'

#print axioms exists_ambient_homeomorph_polygonal_arc
#print axioms schoenflies_crosscut_exact
end Q23.Repair
