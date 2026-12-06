import RepairAnnularWorkClocks

open Set
namespace Q23.Repair.AnnularSlit.PhysicalAnnulusFamily
noncomputable section
variable {G : FiniteMultigraph} {d : LocalDrawing G} {O I : JordanDisk} {ι : Type*}
variable (V : PhysicalAnnulusFamily d O I ι)

def sourceAngles (C : SignedAnnulusChart O I) : Set Circle :=
  range (fun i => (C.coord (d.vertexPoint (V.path i).start)).1)

def targetAngles (C : SignedAnnulusChart O I) : Set Circle :=
  range (fun i => (C.coord (d.vertexPoint (V.path i).finish)).1)

def sourcePenalty (C : SignedAnnulusChart O I) : C(Circle, ℝ) :=
  ⟨fun θ => Metric.infDist θ (V.sourceAngles C), Metric.continuous_infDist_pt _⟩

def targetPenalty (C : SignedAnnulusChart O I) : C(Circle, ℝ) :=
  ⟨fun θ => Metric.infDist θ (V.targetAngles C), Metric.continuous_infDist_pt _⟩

@[simp] theorem sourcePenalty_nonneg (C : SignedAnnulusChart O I) (θ : Circle) :
    0 ≤ V.sourcePenalty C θ := Metric.infDist_nonneg

@[simp] theorem targetPenalty_nonneg (C : SignedAnnulusChart O I) (θ : Circle) :
    0 ≤ V.targetPenalty C θ := Metric.infDist_nonneg

variable {V} (X : Clock V) (C : SignedAnnulusChart O I)

theorem clock_sourcePenalty_zero (i : ι) :
    V.sourcePenalty C ((X.cylinders C i).angle 0) = 0 := by
  apply Metric.infDist_zero_of_mem
  exact ⟨i,congrArg (fun p => (C.coord p).1) (X.F i).source.symm⟩

theorem clock_targetPenalty_zero (i : ι) :
    V.targetPenalty C ((X.cylinders C i).reverse.angle 0) = 0 := by
  apply Metric.infDist_zero_of_mem
  use i
  change (C.coord (d.vertexPoint (V.path i).finish)).1 =
    (C.coord (X.F i (reverseCylinderTime 0))).1
  rw [reverseCylinderTime_zero,(X.F i).target]

/-- A tail cannot hit the zero of its bottom penalty at height zero.
This uses actual original path interior disjointness, not strict geometric
height of every point of a Menger buffer. -/
theorem clock_bottom_positive [Finite ι] (i : ι) (t : UnitInterval) (ht : 0 < t) :
    0 < (X.cylinders C i).height t + V.sourcePenalty C ((X.cylinders C i).angle t) := by
  let P := X.cylinders C i
  have hf : (V.sourceAngles C).Finite := finite_range _
  have hne : (V.sourceAngles C).Nonempty := ⟨_,i,rfl⟩
  by_cases hp : 0 < P.height t
  · exact add_pos_of_pos_of_nonneg hp (V.sourcePenalty_nonneg _ _)
  have h0 : P.height t = 0 := le_antisymm (le_of_not_gt hp) (P.in_height t).1
  have ha : P.angle t ∉ V.sourceAngles C := by
    rintro ⟨j,hj⟩
    have ht' := (X.F j).source
    have hcoord : C.coord (X.F i t) = C.coord (X.F j 0) := Prod.ext
      (hj.symm.trans (congrArg (fun p => (C.coord p).1) ht'.symm))
      (h0.trans (C.outer_height _ (ht'.symm ▸ V.source_boundary j)).symm)
    have he := C.inj (X.point_inside i t) (X.point_inside j 0) hcoord
    by_cases hij : i = j
    · subst j
      exact (ne_of_gt ht) (X.start_only i t (he.trans (X.F i).source))
    · have hM : X.F i t ∈ d.pathImage (V.path i) ∩ d.pathImage (V.path j) := by
        rw [← X.range_eq i, ← X.range_eq j]
        exact ⟨mem_range_self _,⟨0,he.symm⟩⟩
      rcases V.path_image_inter_subset_ends i j hij hM with h | h
      · exact (ne_of_gt ht) (X.start_only i t h)
      · have h1 := X.finish_only i t h
        have hh := P.finish_height
        rw [h1] at h0
        linarith
  exact add_pos_of_nonneg_of_pos (P.in_height t).1 ((hf.isClosed.notMem_iff_infDist_pos hne).mp ha)

/-- The corresponding upper tail proof goes through the genuinely
reversed path without imposing a no-touch assumption on the original rim. -/
theorem clock_top_positive [Finite ι] (i : ι) (t : UnitInterval) (ht : 0 < t) :
    0 < (X.cylinders C i).reverse.height t + V.targetPenalty C ((X.cylinders C i).reverse.angle t) := by
  let P := X.cylinders C i
  let s := reverseCylinderTime t
  have hs : s < 1 := by
    simpa only [reverseCylinderTime_zero] using reverseCylinderTime_strictAnti ht
  have hf : (V.targetAngles C).Finite := finite_range _
  have hne : (V.targetAngles C).Nonempty := ⟨_,i,rfl⟩
  by_cases hp : 0 < 1-P.height s
  · exact add_pos_of_pos_of_nonneg hp (V.targetPenalty_nonneg _ _)
  have h1 : P.height s = 1 := le_antisymm (P.in_height s).2 (by linarith [le_of_not_gt hp])
  have ha : P.angle s ∉ V.targetAngles C := by
    rintro ⟨j,hj⟩
    have ht' := (X.F j).target
    have hcoord : C.coord (X.F i s) = C.coord (X.F j 1) := Prod.ext
      (hj.symm.trans (congrArg (fun p => (C.coord p).1) ht'.symm))
      (h1.trans (C.inner_height _ (ht'.symm ▸ V.target_boundary j)).symm)
    have he := C.inj (X.point_inside i s) (X.point_inside j 1) hcoord
    by_cases hij : i = j
    · subst j
      exact (ne_of_lt hs) (X.finish_only i s (he.trans (X.F i).target))
    · have hM : X.F i s ∈ d.pathImage (V.path i) ∩ d.pathImage (V.path j) := by
        rw [← X.range_eq i, ← X.range_eq j]
        exact ⟨mem_range_self _,⟨1,he.symm⟩⟩
      rcases V.path_image_inter_subset_ends i j hij hM with h | h
      · have h0 := X.start_only i s h
        have hh := P.start_height
        rw [h0] at h1
        linarith
      · exact (ne_of_lt hs) (X.finish_only i s h)
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (P.in_height s).2)
    ((hf.isClosed.notMem_iff_infDist_pos hne).mp ha)

end
end Q23.Repair.AnnularSlit.PhysicalAnnulusFamily
#print axioms Q23.Repair.AnnularSlit.PhysicalAnnulusFamily.clock_bottom_positive
#print axioms Q23.Repair.AnnularSlit.PhysicalAnnulusFamily.clock_top_positive
