import RepairAnnularBoundaryFrame
import RepairAnnularCylinderGlue
open Set
namespace Q23.Repair.AnnularSlit
noncomputable section
private abbrev F := Q23.External.planeHomeomorph

def flipParam (t : UnitInterval) : UnitInterval := ⟨1-t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩
@[simp] theorem flipParam_flip (t : UnitInterval) : flipParam (flipParam t) = t := by
  apply Subtype.ext; change 1-(1-t.val)=t.val; ring

structure MarkedUnitSquare (D : JordanDisk) (B : FourArcBoundary D) where
  f : Plane → ℝ × ℝ
  cont : ContinuousOn f D.closedDisk
  inj : InjOn f D.closedDisk
  bounds : ∀ p ∈ D.closedDisk, 0 ≤ (f p).1 ∧ (f p).1 ≤ 1 ∧ 0 ≤ (f p).2 ∧ (f p).2 ≤ 1
  side0 : ∀ t, f (B.side 0 t) = (t.val,0)
  side1 : ∀ t, f (B.side 1 t) = (1,t.val)
  side2 : ∀ t, f (B.side 2 t) = (1-t.val,1)
  side3 : ∀ t, f (B.side 3 t) = (0,1-t.val)

theorem FourArcBoundary.hasMarkedUnitSquare {D : JordanDisk} (B : FourArcBoundary D) :
    Nonempty (MarkedUnitSquare D B) := by
  obtain ⟨h,hc,hi,hs,hr⟩ := B.exists_marked_square D
  let Q (p : Plane) := h (F.symm p)
  let f (p : Plane) := (((Q p) 0+1)/2,((Q p) 1+1)/2)
  have hmap : MapsTo F.symm D.closedDisk (F ⁻¹' D.closedDisk) := by
    intro p hp; change F (F.symm p) ∈ D.closedDisk; rwa [F.apply_symm_apply]
  have hQ : ContinuousOn Q D.closedDisk := hc.comp F.symm.continuous.continuousOn hmap
  have hcoord (i : Fin 2) : ContinuousOn (fun p => (Q p) i) D.closedDisk :=
    (PiLp.continuous_apply _ _ i).continuousOn.comp hQ (mapsTo_univ _ _)
  refine ⟨⟨f, (((hcoord 0).add continuousOn_const).div_const 2).prodMk
    (((hcoord 1).add continuousOn_const).div_const 2), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp q hq he
    apply F.symm.injective (hi (hmap hp) (hmap hq) _)
    apply PiLp.ext; intro i; fin_cases i
    · change (Q p) 0 = (Q q) 0
      have h := congrArg Prod.fst he; change ((Q p) 0+1)/2 = ((Q q) 0+1)/2 at h; linarith
    · change (Q p) 1 = (Q q) 1
      have h := congrArg Prod.snd he; change ((Q p) 1+1)/2 = ((Q q) 1+1)/2 at h; linarith
  · intro p hp
    have hz : Q p ∈ Schoenflies.Plane.closedSquare 0 1 := hr ▸ ⟨F.symm p,hmap hp,rfl⟩
    have hh := Schoenflies.mem_closedSquare_zero_one.mp hz
    change max |(Q p) 0| |(Q p) 1| ≤ 1 at hh
    obtain ⟨h0,h1⟩ := max_le_iff.mp hh
    obtain ⟨h0l,h0h⟩ := abs_le.mp h0
    obtain ⟨h1l,h1h⟩ := abs_le.mp h1
    dsimp [f]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro t; dsimp [f,Q]; rw [hs]; apply Prod.ext
    · change (2*t.val-1+1)/2 = t.val; ring
    · change ((-1:ℝ)+1)/2 = 0; ring
  · intro t; dsimp [f,Q]; rw [hs]; apply Prod.ext
    · change ((1:ℝ)+1)/2 = 1; ring
    · change (2*t.val-1+1)/2 = t.val; ring
  · intro t; dsimp [f,Q]; rw [hs]; apply Prod.ext
    · change (1-2*t.val+1)/2 = 1-t.val; ring
    · change ((1:ℝ)+1)/2 = 1; ring
  · intro t; dsimp [f,Q]; rw [hs]; apply Prod.ext
    · change ((-1:ℝ)+1)/2 = 0; ring
    · change (1-2*t.val+1)/2 = 1-t.val; ring

structure TwoMarkedAnnularDisks (O I W V : JordanDisk) where
  A : FourArcBoundary W
  B : FourArcBoundary V
  cover : W.closedDisk ∪ V.closedDisk = closedAnnulus O I
  overlap : W.closedDisk ∩ V.closedDisk = range (A.side 1) ∪ range (A.side 3)
  pair1 : ∀ t, A.side 1 t = B.side 3 (flipParam t)
  pair0 : ∀ t, A.side 3 (flipParam t) = B.side 1 t
  outer_all : O.boundary ⊆ W.closedDisk ∪ V.closedDisk
  inner_all : I.boundary ⊆ W.closedDisk ∪ V.closedDisk
  outer_left : O.boundary ∩ W.closedDisk ⊆ range (A.side 0)
  outer_right : O.boundary ∩ V.closedDisk ⊆ range (B.side 0)
  inner_left : I.boundary ∩ W.closedDisk ⊆ range (A.side 2)
  inner_right : I.boundary ∩ V.closedDisk ⊆ range (B.side 2)

private theorem side_mem_closed {D : JordanDisk} (S : FourArcBoundary D) (i : Fin 4) (t : UnitInterval) :
    S.side i t ∈ D.closedDisk := by
  have hz : S.side i t ∈ D.boundary := S.cover ▸ mem_iUnion.mpr ⟨i,mem_range_self t⟩
  rw [D.boundary_eq_closed_sdiff_open] at hz; exact hz.1

theorem TwoMarkedAnnularDisks.hasSignedChart {O I W V : JordanDisk} (S : TwoMarkedAnnularDisks O I W V) :
    Nonempty (SignedAnnulusChart O I) := by
  obtain ⟨A⟩ := S.A.hasMarkedUnitSquare
  obtain ⟨B⟩ := S.B.hasMarkedUnitSquare
  have pair1 (t : UnitInterval) : B.f (S.A.side 1 t) = (0,t.val) := by
    rw [S.pair1,B.side3]; apply Prod.ext <;> dsimp [flipParam] <;> ring
  have pair0 (t : UnitInterval) : A.f (S.B.side 1 t) = (0,t.val) := by
    rw [← S.pair0,A.side3]; apply Prod.ext <;> dsimp [flipParam] <;> ring
  let a (p : Plane) := ((A.f p).1 * Real.pi,(A.f p).2)
  let b (p : Plane) := ((B.f p).1 * Real.pi + Real.pi,(B.f p).2)
  have hp := Real.pi_pos
  suffices h : Nonempty (RectangularAnnulusCharts O I W V) by obtain ⟨H⟩ := h; exact ⟨H.toSigned⟩
  refine ⟨{ left := a, right := b, cover := S.cover,
            left_cont := ((A.cont.fst.mul continuousOn_const).prodMk A.cont.snd),
            right_cont := ((B.cont.fst.mul continuousOn_const).add continuousOn_const).prodMk B.cont.snd,
            left_inj := ?_, right_inj := ?_, left_bounds := ?_, right_bounds := ?_,
            agree := ?_, seam_pi := ?_, seam_zero := ?_,
            outer_all := S.outer_all, inner_all := S.inner_all,
            outer_left := ?_, outer_right := ?_, inner_left := ?_, inner_right := ?_ }⟩
  · intro p hp' q hq' e; apply A.inj hp' hq'; apply Prod.ext
    · have h := congrArg Prod.fst e; change (A.f p).1 * _ = (A.f q).1 * _ at h
      exact mul_right_cancel₀ hp.ne' h
    · have eq := congrArg Prod.snd e
      exact eq
  · intro p hp' q hq' e; apply B.inj hp' hq'; apply Prod.ext
    · have h := congrArg Prod.fst e; change (B.f p).1 * Real.pi + Real.pi = (B.f q).1 * Real.pi + Real.pi at h
      exact mul_right_cancel₀ hp.ne' (add_right_cancel h)
    · have eq := congrArg Prod.snd e
      exact eq
  · intro p h; obtain ⟨h1,h2,h3,h4⟩ := A.bounds p h
    exact ⟨mul_nonneg h1 hp.le,by simpa using mul_le_mul_of_nonneg_right h2 hp.le,h3,h4⟩
  · intro p h; obtain ⟨h1,h2,h3,h4⟩ := B.bounds p h
    have hh := mul_nonneg h1 hp.le
    have hh' := mul_le_mul_of_nonneg_right h2 hp.le
    dsimp [b]; exact ⟨by linarith,by linarith,h3,h4⟩
  · intro p h; rw [S.overlap] at h
    rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · simp [a,b,A.side1,pair1]
    · have e := S.pair0 (flipParam t)
      rw [flipParam_flip] at e
      have ea : A.f (S.A.side 3 t) = (0,(flipParam t).val) := A.side3 t
      have eb : B.f (S.A.side 3 t) = (1,(flipParam t).val) := by rw [e,B.side1]
      simp only [a,b,ea,eb,zero_mul,one_mul]
      constructor
      · rw [show Real.pi + Real.pi = 2*Real.pi by ring]
        exact Circle.exp_eq_exp.mpr ⟨-1,by push_cast; ring⟩
      · trivial
  · intro p hp' q hq' x y ht
    obtain ⟨_,_,h0,h1⟩ := A.bounds p hp'
    let t : UnitInterval := ⟨(A.f p).2,h0,h1⟩
    have xl : (A.f p).1 = 1 := by
      change (A.f p).1 * Real.pi = Real.pi at x; nlinarith
    have yr : (B.f q).1 = 0 := by
      change (B.f q).1 * Real.pi + Real.pi = Real.pi at y; nlinarith
    have ep : p = S.A.side 1 t := A.inj hp' (side_mem_closed S.A 1 t)
      (by rw [A.side1]; exact Prod.ext xl rfl)
    have eq : q = S.B.side 3 (flipParam t) := B.inj hq' (side_mem_closed S.B 3 _)
      (by rw [← S.pair1,pair1]; exact Prod.ext yr ht.symm)
    exact ep.trans ((S.pair1 t).trans eq.symm)
  · intro p hp' q hq' x y ht
    obtain ⟨_,_,h0,h1⟩ := A.bounds p hp'
    let t : UnitInterval := ⟨(A.f p).2,h0,h1⟩
    have xl : (A.f p).1 = 0 := by
      change (A.f p).1 * Real.pi = 0 at x; nlinarith
    have yr : (B.f q).1 = 1 := by
      change (B.f q).1 * Real.pi + Real.pi = 2*Real.pi at y; nlinarith
    have ep : p = S.A.side 3 (flipParam t) := A.inj hp' (side_mem_closed S.A 3 _)
      (by rw [S.pair0,pair0]; exact Prod.ext xl rfl)
    have eq : q = S.B.side 1 t := B.inj hq' (side_mem_closed S.B 1 t)
      (by rw [B.side1]; exact Prod.ext yr ht.symm)
    exact ep.trans ((S.pair0 t).trans eq.symm)
  · intro p h; obtain ⟨t,rfl⟩ := S.outer_left h; simp [a,A.side0]
  · intro p h; obtain ⟨t,rfl⟩ := S.outer_right h; simp [b,B.side0]
  · intro p h; obtain ⟨t,rfl⟩ := S.inner_left h; simp [a,A.side2]
  · intro p h; obtain ⟨t,rfl⟩ := S.inner_right h; simp [b,B.side2]
#print axioms TwoMarkedAnnularDisks.hasSignedChart
end
end Q23.Repair.AnnularSlit
