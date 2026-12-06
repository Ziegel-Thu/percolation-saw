import RepairHarrisCommonExitOuterCutSpec
import RepairHarrisCommonExitGeometryBase

open Set
namespace Q23.RepairPercolation.Harris
noncomputable section

private def shift (d : Bool) : ℝ := if d then 1/2 else 0

private theorem shift_nonneg (d : Bool) : 0 ≤ shift d := by cases d <;> norm_num [shift]
private theorem shift_le_half (d : Bool) : shift d ≤ 1/2 := by cases d <;> norm_num [shift]

private theorem exit_fst (d : Bool) (v : Vertex) : (exitPoint d v).1 = (v.1 : ℝ)+shift d := by
  cases d <;> simp [exitPoint,shift]

private theorem exit_snd (d : Bool) (v : Vertex) : (exitPoint d v).2 = (v.2 : ℝ)+shift d := by
  cases d <;> simp [exitPoint,shift]

private theorem coordinate_gap (a b : ℤ) (h : Int.natAbs (a-b) ≤ 1) :
    |(a : ℝ) - (b : ℝ)| ≤ 1 := by
  have hh : (Int.natAbs (a-b) : ℤ) ≤ 1 := by exact_mod_cast h
  rw [Int.natCast_natAbs] at hh
  exact_mod_cast hh

private theorem segment_coordinate_bound
    {a b x y p : ℝ} (hb : 0 ≤ b) (hab : a+b=1)
    (ha : 0 ≤ a) (he : a*x+b*y=p) (near : |x-y| ≤ 1) :
    |x-p| ≤ 1 := by
  have be : b ≤ 1 := by linarith
  have eq : x-p = b*(x-y) := by nlinarith [congrArg (fun r : ℝ => r*x) hab]
  rw [eq,abs_mul,abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left near hb).trans (by simpa using be)

private theorem endpoint_label_in_box_of_near_segment (d : Bool) (R : ℝ) (hR : 0 < R)
    (m : ℕ) (hm : R + 2 < (m : ℝ)) {x y : Vertex} (hxy : latticeAdj x y)
    {p : ExitPlane} (hp : p ∈ segment ℝ (exitPoint d x) (exitPoint d y))
    (hir : p.1^2+p.2^2 ≤ R^2) :
    x ∈ originBoxVertices m := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hp
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  change a*(exitPoint d x).1+b*(exitPoint d y).1=p.1 at e1
  change a*(exitPoint d x).2+b*(exitPoint d y).2=p.2 at e2
  unfold latticeAdj at hxy
  have near1 : |(exitPoint d x).1-(exitPoint d y).1| ≤ 1 := by
    rw [exit_fst,exit_fst,add_sub_add_right_eq_sub]
    exact coordinate_gap _ _ (by omega)
  have near2 : |(exitPoint d x).2-(exitPoint d y).2| ≤ 1 := by
    rw [exit_snd,exit_snd,add_sub_add_right_eq_sub]
    exact coordinate_gap _ _ (by omega)
  have dx := segment_coordinate_bound hb hab ha e1 near1
  have dy := segment_coordinate_bound hb hab ha e2 near2
  have px : |p.1| ≤ R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hR.le
  have py : |p.2| ≤ R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hR.le
  have rotx : (x.1 : ℝ) = ((exitPoint d x).1-p.1)+p.1-shift d := by rw [exit_fst]; ring
  have roty : (x.2 : ℝ) = ((exitPoint d x).2-p.2)+p.2-shift d := by rw [exit_snd]; ring
  have sh0 := shift_nonneg d
  have shH := shift_le_half d
  apply (mem_originBoxVertices m x).mpr
  change |(x.1 : ℝ) - (0 : ℤ)| ≤ (m : ℝ) ∧ |(x.2 : ℝ) - (0 : ℤ)| ≤ (m : ℝ)
  simp only [Int.cast_zero,sub_zero]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [(abs_le.mp dx).1,(abs_le.mp px).1]
  · linarith [(abs_le.mp dx).2,(abs_le.mp px).2]
  · linarith [(abs_le.mp dy).1,(abs_le.mp py).1]
  · linarith [(abs_le.mp dy).2,(abs_le.mp py).2]

/-- Genuine local finiteness: every full later edge segment, not just
each later vertex, avoids an arbitrarily large closed physical disk. -/
theorem ActualExitData.proper_of_injective_ray
    {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4} (w : ActualExitData n d ω s) :
    w.proper := by
  intro R hR
  obtain ⟨m,hm⟩ := exists_nat_gt (R+2)
  let P : Set ℕ := w.ray ⁻¹' (originBoxVertices m : Set Vertex)
  have finite : P.Finite := (Finset.finite_toSet _).preimage w.simple.injOn
  obtain ⟨N,hN⟩ := finite.bddAbove
  refine ⟨N+1,fun i hi p hp => ?_⟩
  change R^2 < p.1^2+p.2^2
  by_contra! h
  obtain ⟨hop,_⟩ := w.tail i
  have bad : i ∈ P :=
    endpoint_label_in_box_of_near_segment d R hR m hm hop.choose hp h
  exact (not_le_of_gt hi) (hN bad)

theorem actual_ray_properness : ActualRayProperness := by
  intro n ω w
  exact ⟨w.west.proper_of_injective_ray,w.north.proper_of_injective_ray,
    w.east.proper_of_injective_ray,w.south.proper_of_injective_ray⟩

/-- The chosen quarter-offset circles exhaust both physical versions
of every prescribed finite box. -/
theorem common_disc_cofinal : CommonDiscCofinal := by
  intro m
  let n := 2*m+1
  have hn : 0 < n := by dsimp [n]; omega
  refine ⟨n,hn,fun d v hv => ?_⟩
  obtain ⟨h1,h2⟩ := hv
  change |(v.1 : ℝ) - (0 : ℤ)| ≤ (m : ℝ) at h1
  change |(v.2 : ℝ) - (0 : ℤ)| ≤ (m : ℝ) at h2
  simp only [Int.cast_zero,sub_zero] at h1 h2
  have ha : |(exitPoint d v).1| ≤ (m : ℝ)+1/2 := by
    rw [exit_fst]
    exact (abs_add_le _ _).trans (add_le_add h1 (by rw [abs_of_nonneg (shift_nonneg d)]; exact shift_le_half d))
  have hb : |(exitPoint d v).2| ≤ (m : ℝ)+1/2 := by
    rw [exit_snd]
    exact (abs_add_le _ _).trans (add_le_add h2 (by rw [abs_of_nonneg (shift_nonneg d)]; exact shift_le_half d))
  have qb : |((m : ℝ)+1/2)| = (m : ℝ)+1/2 := abs_of_nonneg (by positivity)
  have hs1 : (exitPoint d v).1^2 ≤ ((m : ℝ)+1/2)^2 := sq_le_sq.mpr (qb.symm ▸ ha)
  have hs2 : (exitPoint d v).2^2 ≤ ((m : ℝ)+1/2)^2 := sq_le_sq.mpr (qb.symm ▸ hb)
  have strict : (exitPoint d v).1^2 + (exitPoint d v).2^2 < (exitRadius n)^2 := by
    simp [n,exitRadius,Nat.cast_add,Nat.cast_mul]
    nlinarith [sq_nonneg (m : ℝ)]
  exact ⟨strict.le,ne_of_lt strict⟩

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_ray_properness
#print axioms Q23.RepairPercolation.Harris.common_disc_cofinal
