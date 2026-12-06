import RepairHarrisCommonExitProbabilitySpec
import RepairHarrisGeometrySymmetry
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

open Set
namespace Q23.RepairPercolation.Harris

abbrev RotationPlane := ℝ × ℝ

private def turnEquiv (d : Bool) : Vertex ≃ Vertex where
  toFun := commonExitTurn d
  invFun v := (v.2,-v.1-(if d then 1 else 0))
  left_inv v := by
    apply Prod.ext <;> simp [commonExitTurn]
  right_inv v := by
    apply Prod.ext <;> simp [commonExitTurn]

private def realTurn : RotationPlane ≃ₗ[ℝ] RotationPlane where
  toFun p := (-p.2,p.1)
  invFun p := (p.2,-p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by apply Prod.ext <;> simp [add_comm]
  map_smul' c p := by apply Prod.ext <;> simp [smul_eq_mul]

private theorem turn_adj (d : Bool) (x y : Vertex) :
    latticeAdj (turnEquiv d x) (turnEquiv d y) ↔ latticeAdj x y := by
  change Int.natAbs ((-x.2-(if d then 1 else 0))-(-y.2-(if d then 1 else 0))) +
    Int.natAbs (x.1-y.1) = 1 ↔ _
  rw [show (-x.2-(if d then 1 else 0))-(-y.2-(if d then 1 else 0)) = -(x.2-y.2) by ring,
    Int.natAbs_neg,add_comm]
  rfl

private theorem turn_emb (d : Bool) (x : Vertex) :
    realTurn (exitPoint d x) = exitPoint d (turnEquiv d x) := by
  cases d <;> apply Prod.ext <;> simp [exitPoint,turnEquiv,commonExitTurn,realTurn] <;> ring

private theorem turn_closed (n : ℕ) (p : RotationPlane) :
    realTurn p ∈ commonClosedDisc n ↔ p ∈ commonClosedDisc n := by
  change (-p.2)^2+p.1^2 ≤ (exitRadius n)^2 ↔ p.1^2+p.2^2 ≤ (exitRadius n)^2
  rw [neg_sq,add_comm]

private theorem turn_arc (n : ℕ) (s : Fin 4) (p : RotationPlane) :
    realTurn p ∈ exitArc n (s+3) ↔ p ∈ exitArc n s := by
  fin_cases s
  · change ((-p.2)^2+p.1^2 = (exitRadius n)^2 ∧ p.1 < -|-p.2|) ↔
      (p.1^2+p.2^2 = (exitRadius n)^2 ∧ p.1 < -|p.2|)
    rw [abs_neg,neg_sq,add_comm]
  · change ((-p.2)^2+p.1^2 = (exitRadius n)^2 ∧ -p.2 < -|p.1|) ↔
      (p.1^2+p.2^2 = (exitRadius n)^2 ∧ |p.1| < p.2)
    rw [neg_sq,add_comm,neg_lt_neg_iff]
  · change ((-p.2)^2+p.1^2 = (exitRadius n)^2 ∧ |-p.2| < p.1) ↔
      (p.1^2+p.2^2 = (exitRadius n)^2 ∧ |p.2| < p.1)
    rw [abs_neg,neg_sq,add_comm]
  · change ((-p.2)^2+p.1^2 = (exitRadius n)^2 ∧ |p.1| < -p.2) ↔
      (p.1^2+p.2^2 = (exitRadius n)^2 ∧ p.2 < -|p.1|)
    rw [neg_sq,add_comm]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

private def rotateVert (d : Bool) : ℕ → Vertex ≃ Vertex
  | 0 => Equiv.refl _
  | k+1 => (rotateVert d k).trans (turnEquiv d)

private def rotatePlane : ℕ → RotationPlane ≃ₗ[ℝ] RotationPlane
  | 0 => LinearEquiv.refl _ _
  | k+1 => (rotatePlane k).trans realTurn

private theorem rotateVert_iter (d : Bool) (k : ℕ) (v : Vertex) :
    rotateVert d k v = (commonExitTurn d)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change commonExitTurn d (rotateVert d k v) = _
    rw [ih,Function.iterate_succ_apply']

private theorem rotate_adj (d : Bool) (k : ℕ) (x y : Vertex) :
    latticeAdj (rotateVert d k x) (rotateVert d k y) ↔ latticeAdj x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (turn_adj d (rotateVert d k x) (rotateVert d k y)).trans ih

private theorem rotate_emb (d : Bool) (k : ℕ) (v : Vertex) :
    rotatePlane k (exitPoint d v) = exitPoint d (rotateVert d k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change realTurn (rotatePlane k (exitPoint d v)) = _
    rw [ih]
    exact turn_emb d (rotateVert d k v)

private theorem rotate_closed (n k : ℕ) (p : RotationPlane) :
    rotatePlane k p ∈ commonClosedDisc n ↔ p ∈ commonClosedDisc n := by
  induction k with
  | zero => rfl
  | succ k ih => exact (turn_closed n (rotatePlane k p)).trans ih

private theorem rotate_arc (n k : ℕ) (s : Fin 4) (p : RotationPlane) :
    rotatePlane k p ∈ exitArc n (s+3*(Fin.ofNat 4 k)) ↔ p ∈ exitArc n s := by
  induction k with
  | zero => simp [rotatePlane]
  | succ k ih =>
    rw [show Fin.ofNat 4 (k+1) = Fin.ofNat 4 k + 1 from (Fin.ofNat_add k (1 : Fin 4)).symm,
      mul_add,mul_one,← add_assoc]
    exact (turn_arc n (s+3*(Fin.ofNat 4 k)) (rotatePlane k p)).trans ih

private theorem transport_exit
    {n : ℕ} {d : Bool} {s t : Fin 4} {ω η : Environment}
    (e : Vertex ≃ Vertex) (A : RotationPlane ≃ₗ[ℝ] RotationPlane)
    (emb : ∀ v, A (exitPoint d v) = exitPoint d (e v))
    (disc : ∀ p, A p ∈ commonClosedDisc n ↔ p ∈ commonClosedDisc n)
    (arc : ∀ p ∈ exitArc n s, A p ∈ exitArc n t)
    (hop : ∀ x y, openAdj ω x y → openAdj η (e x) (e y))
    (h : ω ∈ CommonExit n d s) : η ∈ CommonExit n d t := by
  obtain ⟨x,y,p,hxy,hp,hseg,hclip,f,inj,hstart,hf⟩ := h
  have imageSeg (u v : RotationPlane) :
      A '' segment ℝ u v = segment ℝ (A u) (A v) :=
    image_segment ℝ A.toLinearMap.toAffineMap u v
  have imageOpenSeg (u v : RotationPlane) :
      A '' openSegment ℝ u v = openSegment ℝ (A u) (A v) :=
    image_openSegment ℝ A.toLinearMap.toAffineMap u v
  refine ⟨e x,e y,A p,hop _ _ hxy,arc p hp,?_,?_,
    e ∘ f,e.injective.comp inj,congrArg e hstart,?_⟩
  · rw [← emb,← emb,← imageOpenSeg]
    exact mem_image_of_mem _ hseg
  · intro q hq
    obtain ⟨z,hz,rfl⟩ : q ∈ A '' segment ℝ p (exitPoint d y) := by
      rw [imageSeg,emb]
      exact hq.1
    exact fun hz' => hclip ⟨hz,fun hh => hq.2 (congrArg A hh)⟩ ((disc z).mp hz')
  · intro k
    refine ⟨hop _ _ (hf k).1,?_⟩
    change segment ℝ (exitPoint d (e (f k))) (exitPoint d (e (f (k+1)))) ⊆ _
    rw [← emb,← emb,← imageSeg]
    rintro _ ⟨z,hz,rfl⟩
    exact fun hz' => (hf k).2 hz ((disc z).mp hz')

/-- True clockwise sector covariance in the physical plane, including
the half-integral offset on the dual vertex labels. -/
theorem actual_common_exit_quarter_turn_covariance : CommonExitQuarterTurnCovariance := by
  intro n d s t
  let k : Fin 4 := s-t
  have hst : t = s+3*k := by
    have he : (3 : Fin 4) = -1 := by decide
    rw [he,neg_mul,one_mul]
    change t = s + -(s-t)
    abel
  let e := rotateVert d k.val
  let A := rotatePlane k.val
  let adj := rotate_adj d k.val
  refine ⟨k,e,adj,rotateVert_iter d k.val,hst,?_⟩
  have sector (p : RotationPlane) : A p ∈ exitArc n t ↔ p ∈ exitArc n s := by
    rw [hst]
    simpa only [A,Fin.ofNat_val_eq_self] using rotate_arc n k.val s p
  ext ω
  change Symmetry.pullback (Symmetry.edgeEquiv e adj) ω ∈ CommonExit n d s ↔
    ω ∈ CommonExit n d t
  constructor
  · exact transport_exit e A (rotate_emb d k.val) (rotate_closed n k.val)
      (fun p h => (sector p).mpr h) (fun x y => (Symmetry.openAdj_pullback e adj ω x y).mp)
  · have e' (v : Vertex) : A.symm (exitPoint d v) = exitPoint d (e.symm v) := by
      apply A.injective
      rw [A.apply_symm_apply,rotate_emb d k.val]
      exact congrArg (exitPoint d) (e.apply_symm_apply v).symm
    exact transport_exit e.symm A.symm e'
      (fun p => (by
        have h : A (A.symm p) ∈ commonClosedDisc n ↔ A.symm p ∈ commonClosedDisc n :=
          rotate_closed n k.val (A.symm p)
        simpa only [A.apply_symm_apply] using h.symm))
      (fun p h => (sector (A.symm p)).mp (by simpa only [A.apply_symm_apply] using h))
      (fun x y h => (Symmetry.openAdj_pullback e adj ω _ _).mpr (by
        simpa only [e.apply_symm_apply] using h))

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_common_exit_quarter_turn_covariance
