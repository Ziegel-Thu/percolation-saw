import RepairAnnularRootPenalties

open Set
namespace Q23.Repair.AnnularSlit.PhysicalAnnulusFamily
noncomputable section
variable {G : FiniteMultigraph} {d : LocalDrawing G} {O I : JordanDisk} {ι : Type*}
variable (V W : PhysicalAnnulusFamily d O I ι)

def firstEdge (i : ι) : G.Edge :=
  (V.path i).edge ⟨0,by have := V.length_ge i; omega⟩

def lastEdge (i : ι) : G.Edge :=
  (V.path i).edge ⟨(V.path i).length-1,by have := V.length_ge i; omega⟩

/-- The same literal original end edges certify identical clocks. Two
different graph roots sharing a boundary vertex can therefore still be
resolved by their different original incoming incidences. -/
structure EndAlignment (π : ι ≃ ι) : Prop where
  source : ∀ i, (V.path i).start = (W.path i).start
  target : ∀ i, (V.path i).finish = (W.path (π i)).finish
  firstEdge_eq : ∀ i, V.firstEdge i = W.firstEdge i
  lastEdge_eq : ∀ i, V.lastEdge i = W.lastEdge (π i)

theorem EndAlignment.source_penalty_eq {V W : PhysicalAnnulusFamily d O I ι}
    {π : ι ≃ ι} (H : EndAlignment V W π) (C : SignedAnnulusChart O I) :
    V.sourcePenalty C = W.sourcePenalty C := by
  have hr : V.sourceAngles C = W.sourceAngles C := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i,congrArg (fun x => (C.coord (d.vertexPoint x)).1) (H.source i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨i,congrArg (fun x => (C.coord (d.vertexPoint x)).1) (H.source i)⟩
  ext x
  change Metric.infDist x (V.sourceAngles C) = Metric.infDist x (W.sourceAngles C)
  rw [hr]

theorem EndAlignment.target_penalty_eq {V W : PhysicalAnnulusFamily d O I ι}
    {π : ι ≃ ι} (H : EndAlignment V W π) (C : SignedAnnulusChart O I) :
    V.targetPenalty C = W.targetPenalty C := by
  have hr : V.targetAngles C = W.targetAngles C := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨π i,congrArg (fun x => (C.coord (d.vertexPoint x)).1) (H.target i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨π.symm i,congrArg (fun x => (C.coord (d.vertexPoint x)).1) (by rw [H.target,Equiv.apply_symm_apply] : (V.path (π.symm i)).finish = (W.path i).finish)⟩
  ext x
  change Metric.infDist x (V.targetAngles C) = Metric.infDist x (W.targetAngles C)
  rw [hr]

def bottomClockTime : UnitInterval := ⟨1/4,by constructor <;> norm_num⟩
def topClockTime : UnitInterval := ⟨1/8,by constructor <;> norm_num⟩

theorem EndAlignment.cylinder_clock_pair {V W : PhysicalAnnulusFamily d O I ι}
    [Finite ι] {π : ι ≃ ι} (H : EndAlignment V W π)
    (C : SignedAnnulusChart O I) (X : Clock V) (Y : Clock W) :
    CylinderClockPair (X.cylinders C) (Y.cylinders C) π
      (fun _ => bottomClockTime) (fun _ => topClockTime) (V.sourcePenalty C) (V.targetPenalty C) := by
  have botPos : (0 : UnitInterval) < bottomClockTime := by
    change (0 : ℝ) < 1/4; norm_num
  have topPos : (0 : UnitInterval) < topClockTime := by
    change (0 : ℝ) < 1/8; norm_num
  constructor
  · intro _
    change (1/4 : ℝ) ≤ 1-1/8
    norm_num
  · intro i t ht
    have ht' : t.val ≤ 1/2 := by
      have := (show t.val ≤ 1/4 from ht)
      linarith
    have hv := X.first i t ht'
    have hw := Y.first i t ht'
    have hX : d.orientedEdgeAt (V.firstEdge i) (V.edges_local i ⟨_,rfl⟩) (V.path i).start
        (drawnFirstClock t ht') =
      d.orientedEdgeAt (W.firstEdge i) (W.edges_local i ⟨_,rfl⟩) (W.path i).start
        (drawnFirstClock t ht') := by
      simp only [H.source i]
      congr 1
      exact H.firstEdge_eq i
    have h := hv.trans (hX.trans hw.symm)
    exact ⟨congrArg (fun p => (C.coord p).1) h,congrArg (fun p => (C.coord p).2) h⟩
  · intro i t ht
    let s := reverseCylinderTime t
    have ht' : 3/4 ≤ s.val := by
      have := (show t.val ≤ 1/8 from ht)
      change 3/4 ≤ 1-t.val
      linarith
    have hv := X.last i s ht'
    have hw := Y.last (π i) s ht'
    have hX : d.orientedEdgeAt (V.lastEdge i) (V.edges_local i ⟨_,rfl⟩) (V.path i).finish
        (drawnLastClock s ht') =
      d.orientedEdgeAt (W.lastEdge (π i)) (W.edges_local (π i) ⟨_,rfl⟩) (W.path (π i)).finish
        (drawnLastClock s ht') := by
      simp only [H.target i]
      congr 1
      exact H.lastEdge_eq i
    have h := hv.trans (hX.trans hw.symm)
    exact ⟨congrArg (fun p => (C.coord p).1) h,congrArg (fun p => 1-(C.coord p).2) h⟩
  · intro i t ht
    rw [H.source_penalty_eq C]
    exact clock_bottom_positive Y C i t (botPos.trans_le ht)
  · intro i t ht
    rw [H.target_penalty_eq C]
    exact clock_top_positive Y C (π i) t (topPos.trans_le ht)

end
end Q23.Repair.AnnularSlit.PhysicalAnnulusFamily
#print axioms Q23.Repair.AnnularSlit.PhysicalAnnulusFamily.EndAlignment.cylinder_clock_pair
