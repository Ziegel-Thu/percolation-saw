import RepairSchoenfliesInside
import Schoenflies.JordanSchoenflies
import Schoenflies.ModelCurve

open Set
namespace Q23.Repair.AnnularSlit
noncomputable section

/-- Compactly parametrized boundaries with the same parameter
identifications have a unique compatible homeomorphism. -/
theorem homeomorph_of_same_compact_fibers
    {T X Y : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : T → X) (g : T → Y) (hf : Continuous f) (hg : Continuous g)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (same : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : X ≃ₜ Y, ∀ a, e (f a) = g a := by
  let e (x : X) := g (Classical.choose (sf x))
  have he (a : T) : e (f a) = g a :=
    (same _ _).mp (Classical.choose_spec (sf (f a)))
  have ec : Continuous e :=
    ((hf.isClosedMap.isQuotientMap hf sf).continuous_iff).mpr
      (show Continuous (e ∘ f) from by rw [show e ∘ f = g from funext he]; exact hg)
  have einj : Function.Injective e := by
    intro x y h
    obtain ⟨a,rfl⟩ := sf x
    obtain ⟨b,rfl⟩ := sf y
    exact (same a b).mpr ((he a).symm.trans (h.trans (he b)))
  have eonto : Function.Surjective e := by
    intro y
    obtain ⟨a,rfl⟩ := sg y
    exact ⟨f a,he a⟩
  letI : CompactSpace X := sf.compactSpace hf
  exact ⟨(isHomeomorph_iff_continuous_bijective.mpr ⟨ec,einj,eonto⟩).homeomorph,he⟩

/-- Boundary of a quadrilateral on the actual Jordan disk. The sides
are traversed in order with their original parameters; the only
identifications are the shared consecutive endpoints. -/
structure FourArcBoundary (D : JordanDisk) where
  side : Fin 4 → UnitInterval → Plane
  cont : ∀ i, Continuous (side i)
  cover : (⋃ i, range (side i)) = D.boundary
  fibers : ∀ (i j : Fin 4) (t u : UnitInterval),
    side i t = side j u ↔
    (i = j ∧ t = u) ∨ (i+1 = j ∧ t = 1 ∧ u = 0) ∨ (j+1 = i ∧ t = 0 ∧ u = 1)

private abbrev targetPlane := Schoenflies.Plane
private abbrev F := Q23.External.planeHomeomorph

/-- Standard traversal: bottom, right, top, left. Both vertical sides
are parameterized linearly, with the second one traversed downwards. -/
private def squareX (i : Fin 4) (t : UnitInterval) : ℝ :=
  if i = 0 then 2*t.val-1 else if i = 1 then 1 else if i = 2 then 1-2*t.val else -1

private def squareY (i : Fin 4) (t : UnitInterval) : ℝ :=
  if i = 0 then -1 else if i = 1 then 2*t.val-1 else if i = 2 then 1 else 1-2*t.val

def squareSide (i : Fin 4) (t : UnitInterval) : targetPlane :=
  Schoenflies.Plane.mk (squareX i t) (squareY i t)

private theorem squareSide_fibers (i j : Fin 4) (t u : UnitInterval) :
    squareSide i t = squareSide j u ↔
    (i = j ∧ t = u) ∨ (i+1 = j ∧ t = 1 ∧ u = 0) ∨ (j+1 = i ∧ t = 0 ∧ u = 1) := by
  have heq (x y : targetPlane) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    constructor
    · intro h; exact ⟨congrArg (fun z : targetPlane => z 0) h,congrArg (fun z : targetPlane => z 1) h⟩
    · rintro ⟨h0,h1⟩
      apply PiLp.ext
      intro k
      fin_cases k <;> assumption
  have t0 : t.val = 0 ↔ t = 0 := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have t1 : t.val = 1 ↔ t = 1 := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have u0 : u.val = 0 ↔ u = 0 := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have u1 : u.val = 1 ↔ u = 1 := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have tu : t.val = u.val ↔ t = u := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp only [heq,squareSide,Schoenflies.Plane.mk_zero,Schoenflies.Plane.mk_one]
  fin_cases i <;> fin_cases j <;>
    norm_num [squareX,squareY,Fin.add_def] <;>
    simp only [← t0,← t1,← u0,← u1,← tu] <;> grind

private theorem squareSide_continuous (i : Fin 4) : Continuous (squareSide i) := by
  have hx : Continuous (squareX i) := by
    unfold squareX
    split_ifs <;> fun_prop
  have hy : Continuous (squareY i) := by
    unfold squareY
    split_ifs <;> fun_prop
  unfold squareSide Schoenflies.Plane.mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro k
  fin_cases k
  · exact hx
  · exact hy

theorem squareSide_cover : (⋃ i, range (squareSide i)) = Schoenflies.modelCurve := by
  rw [Schoenflies.modelCurve_eq_sides]
  ext p
  have he (x y : targetPlane) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    exact ⟨fun h => ⟨congrArg (fun z : targetPlane => z 0) h,congrArg (fun z : targetPlane => z 1) h⟩,fun ⟨h0,h1⟩ => by apply PiLp.ext; intro k; fin_cases k <;> assumption⟩
  simp only [mem_iUnion,mem_range,mem_union,Schoenflies.mem_sideTop,Schoenflies.mem_sideLeft,
    Schoenflies.mem_sideBottom,Schoenflies.mem_sideRight,abs_le]
  constructor
  · rintro ⟨i,t,rfl⟩
    have h0 := t.property.1
    have h1 := t.property.2
    fin_cases i <;> simp [squareSide,squareX,squareY] <;> grind
  · rintro ((hp | hp) | (hp | hp))
    · exact ⟨2,⟨(1-p 0)/2,by constructor <;> linarith [hp.2.1,hp.2.2]⟩,
        (he _ _).mpr ⟨by simp [squareSide,squareX,squareY]; ring,
          by simpa [squareSide,squareX,squareY] using hp.1.symm⟩⟩
    · exact ⟨3,⟨(1-p 1)/2,by constructor <;> linarith [hp.2.1,hp.2.2]⟩,
        (he _ _).mpr ⟨by simpa [squareSide,squareX,squareY] using hp.1.symm,
          by simp [squareSide,squareX,squareY]; ring⟩⟩
    · exact ⟨0,⟨(p 0+1)/2,by constructor <;> linarith [hp.2.1,hp.2.2]⟩,
        (he _ _).mpr ⟨by simp [squareSide,squareX,squareY]; ring,
          by simpa [squareSide,squareX,squareY] using hp.1.symm⟩⟩
    · exact ⟨1,⟨(p 1+1)/2,by constructor <;> linarith [hp.2.1,hp.2.2]⟩,
        (he _ _).mpr ⟨by simpa [squareSide,squareX,squareY] using hp.1.symm,
          by simp [squareSide,squareX,squareY]; ring⟩⟩

/-- Apply the repository's proved relative Schoenflies theorem to the
*specified* marked boundary homeomorphism. The interior extension
agrees with all four actual side parameters, including both seams. -/
theorem FourArcBoundary.exists_marked_square (D : JordanDisk) (S : FourArcBoundary D) :
    ∃ h : Schoenflies.Plane → Schoenflies.Plane,
      ContinuousOn h (F ⁻¹' D.closedDisk) ∧ InjOn h (F ⁻¹' D.closedDisk) ∧
      (∀ i t, h (F.symm (S.side i t)) = squareSide i t) ∧
      h '' (F ⁻¹' D.closedDisk) = Schoenflies.Plane.closedSquare 0 1 := by
  let f : Fin 4 × UnitInterval → (F ⁻¹' D.boundary : Set targetPlane) := fun it =>
    ⟨F.symm (S.side it.1 it.2),by
      change F (F.symm _) ∈ D.boundary
      rw [F.apply_symm_apply,← S.cover]
      exact mem_iUnion.mpr ⟨it.1,⟨it.2,rfl⟩⟩⟩
  let g : Fin 4 × UnitInterval → Schoenflies.modelCurve := fun it =>
    ⟨squareSide it.1 it.2,by rw [← squareSide_cover]; exact mem_iUnion.mpr ⟨it.1,⟨it.2,rfl⟩⟩⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply F.symm.continuous.comp
    exact continuous_prod_of_discrete_left.mpr S.cont
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_prod_of_discrete_left.mpr squareSide_continuous
  have sf : Function.Surjective f := by
    intro z
    have hz : F z.val ∈ D.boundary := z.property
    have hzs : F z.val ∈ ⋃ i, range (S.side i) := S.cover.symm ▸ hz
    obtain ⟨i,t,ht⟩ := mem_iUnion.mp hzs
    refine ⟨(i,t),Subtype.ext ?_⟩
    change F.symm (S.side i t) = z.val
    rw [ht,F.symm_apply_apply]
  have sg : Function.Surjective g := by
    intro z
    have hz := z.property
    have hzs : z.val ∈ ⋃ i, range (squareSide i) := squareSide_cover.symm ▸ hz
    obtain ⟨i,t,ht⟩ := mem_iUnion.mp hzs
    exact ⟨(i,t),Subtype.ext ht⟩
  have same (a b : Fin 4 × UnitInterval) : f a = f b ↔ g a = g b := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change F.symm (S.side a.1 a.2) = F.symm (S.side b.1 b.2) ↔
      squareSide a.1 a.2 = squareSide b.1 b.2
    rw [F.symm.injective.eq_iff,S.fibers,squareSide_fibers]
  obtain ⟨e,he⟩ := homeomorph_of_same_compact_fibers f g hf hg sf sg same
  obtain ⟨u,v,hu,hm⟩ := Schoenflies.exists_isHomeoOn_of_homeomorph e
  obtain ⟨h,h',hh,ha⟩ :=
    Schoenflies.squareExtension (F ⁻¹' D.boundary) u v D.boundary_isJordanCurve hu
  have hr : (F ⁻¹' D.boundary) ∪ Schoenflies.inside (F ⁻¹' D.boundary) = F ⁻¹' D.closedDisk := by
    rw [D.schoenflies_inside_eq,← Set.preimage_union]
    congr 1
    rw [D.boundary_eq_closed_sdiff_open,sdiff_union_self]
    exact union_eq_left.mpr (by rintro _ ⟨v,_,rfl⟩; exact ⟨v,rfl⟩)
  rw [hr] at hh
  exact ⟨h,hh.continuousOn,hh.bijOn.injOn,
    fun i t => (ha (f (i,t)).property).trans ((hm _ (f (i,t)).property).trans
      (congrArg Subtype.val (he (i,t)))),hh.image_eq⟩

#print axioms FourArcBoundary.exists_marked_square
end
end Q23.Repair.AnnularSlit
