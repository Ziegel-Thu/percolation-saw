import RepairHarrisCommonExitInversion

open Set
namespace Q23.RepairPercolation.Harris
open Q23.Repair
noncomputable section

private theorem whole_path_inside_some_large_circle {a b : ExitPlane} (p : Path a b) (r : ℝ) :
    ∃ L > r, 0 < L ∧ ∀ t, clockEnergy (p t) < L^2 := by
  obtain ⟨B,hB⟩ := (isCompact_range (clockEnergy_continuous.comp p.continuous)).bddAbove
  let L := max r (max B 1)+1
  have h₁ : 1 < L := by dsimp [L]; linarith [le_max_right r (max B 1),le_max_right B (1:ℝ)]
  have h₂ : B < L := by dsimp [L]; linarith [le_max_right r (max B 1),le_max_left B (1:ℝ)]
  refine ⟨L,by dsimp [L]; linarith [le_max_left r (max B 1)],by linarith,fun t => ?_⟩
  exact (hB (mem_range_self t)).trans_lt (h₂.trans_le (by nlinarith))

private theorem exterior_boundary_fixed {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4}
    (a : ActualExitData n d ω s) (hr : 0 < exitRadius n) :
    radialInvert (exitRadius n) a.point = a.point :=
  radialInvert_fixed hr a.sector.1

private theorem far_along_actual_ray {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4}
    (a : ActualExitData n d ω s) (hp : a.proper) {L : ℝ} (hL : 0 < L) :
    ∃ x ∈ a.carrier, L^2 < clockEnergy x := by
  obtain ⟨k,hk⟩ := hp L hL
  exact ⟨exitPoint d (a.ray k),Or.inr (mem_iUnion.mpr ⟨k,left_mem_segment ℝ _ _⟩),
    hk k le_rfl (left_mem_segment ℝ _ _)⟩

/-- Inverted far ray prefixes can be joined within a tiny disk. A
hypothetical finite exterior meeting path stays outside that disk;
the other two portions stay disjoint by the actual cross-colour carrier separation. -/
private theorem no_same_meeting_of_opposite_crossing {n : ℕ} {d e : Bool}
    {ω η : Environment} {i j k l : Fin 4}
    (a : ActualExitData n d ω i) (b : ActualExitData n d ω j)
    (c : ActualExitData n e η k) (d' : ActualExitData n e η l)
    (pc : c.proper) (pd : d'.proper)
    (cross : Disjoint (a.carrier ∪ b.carrier) (c.carrier ∪ d'.carrier))
    (diskCross : ∀ (p : Path a.point b.point) (q : Path c.point d'.point),
      (∀ t, clockEnergy (p t) ≤ (exitRadius n)^2) →
      (∀ t, clockEnergy (q t) ≤ (exitRadius n)^2) →
      (range p ∩ range q).Nonempty) :
    Disjoint a.carrier b.carrier := by
  apply disjoint_left.mpr
  intro x ax bx
  let r := exitRadius n
  have hr : 0 < r := by unfold r exitRadius; positivity
  obtain ⟨aX,haX⟩ := a.path_to_carrier ax
  obtain ⟨bX,hbX⟩ := b.path_to_carrier bx
  let p := aX.trans bX.symm
  have hp : range p ⊆ a.carrier ∪ b.carrier := by
    change range (aX.trans bX.symm) ⊆ _
    rw [Path.trans_range,Path.symm_range]
    exact union_subset_union haX hbX
  have hpr (t) : r^2 ≤ clockEnergy (p t) := by
    obtain ht|ht := hp (mem_range_self t)
    · exact a.carrier_in_closed_exterior ht
    · exact b.carrier_in_closed_exterior ht
  obtain ⟨L,hLr,hL,hLp⟩ := whole_path_inside_some_large_circle p r
  let S := r^2/L
  have hSr : S < r := (div_lt_iff₀ hL).mpr (by nlinarith [mul_pos hr (sub_pos.mpr hLr)])
  have hS : 0 < S := div_pos (sq_pos_of_pos hr) hL
  let P : Path a.point b.point := (invertExteriorPath hr p hpr).cast
    (exterior_boundary_fixed a hr).symm (exterior_boundary_fixed b hr).symm
  have hP (t) : clockEnergy (P t) ≤ r^2 := radialInvert_energy_le_of_exterior hr (hpr t)
  have hPsmall (t) : S^2 < clockEnergy (P t) :=
    ((radialInvert_strict_inequality hr hL ((sq_pos_of_pos hr).trans_le (hpr t))).2).mpr (hLp t)
  obtain ⟨y,hcy,hyL⟩ := far_along_actual_ray c pc hL
  obtain ⟨z,hdz,hzL⟩ := far_along_actual_ray d' pd hL
  obtain ⟨f,hf⟩ := c.path_to_carrier hcy
  obtain ⟨g,hg⟩ := d'.path_to_carrier hdz
  have hfr (t) : r^2 ≤ clockEnergy (f t) := c.carrier_in_closed_exterior (hf (mem_range_self t))
  have hgr (t) : r^2 ≤ clockEnergy (g t) := d'.carrier_in_closed_exterior (hg (mem_range_self t))
  let F : Path c.point (radialInvert r y) := (invertExteriorPath hr f hfr).cast
    (exterior_boundary_fixed c hr).symm rfl
  let G : Path d'.point (radialInvert r z) := (invertExteriorPath hr g hgr).cast
    (exterior_boundary_fixed d' hr).symm rfl
  let H := Path.segment (radialInvert r y) (radialInvert r z)
  have small : range H ⊆ outerStrictDisc S := by
    rw [Path.range_segment]
    exact outer_segment_inside
      (((radialInvert_strict_inequality hr hL ((sq_pos_of_pos hL).trans hyL)).1).mpr hyL)
      (((radialInvert_strict_inequality hr hL ((sq_pos_of_pos hL).trans hzL)).1).mpr hzL)
  let Q := F.trans (H.trans G.symm)
  have Qrange : range Q = range F ∪ (range H ∪ range G) := by
    simp only [Q,Path.trans_range,Path.symm_range]
  have hQ (t) : clockEnergy (Q t) ≤ r^2 := by
    have e : Q t ∈ range Q := mem_range_self t
    rw [Qrange] at e
    rcases e with ⟨s,hs⟩|h|⟨s,hs⟩
    · exact hs ▸ radialInvert_energy_le_of_exterior hr (hfr s)
    · have hs : clockEnergy (Q t) < S^2 := small h
      nlinarith
    · exact hs ▸ radialInvert_energy_le_of_exterior hr (hgr s)
  obtain ⟨u,⟨t,ht⟩,hu⟩ := diskCross P Q hP hQ
  rw [Qrange] at hu
  have invert_eq {u v : ExitPlane} (hu : r^2 ≤ clockEnergy u) (hv : r^2 ≤ clockEnergy v)
      (e : radialInvert r u = radialInvert r v) : u = v := by
    have he := congrArg (radialInvert r) e
    rwa [radialInvert_involutive_on_positive hr ((sq_pos_of_pos hr).trans_le hu).ne',
      radialInvert_involutive_on_positive hr ((sq_pos_of_pos hr).trans_le hv).ne'] at he
  rcases hu with ⟨s,hs⟩ | hs | ⟨s,hs⟩
  · have eq := invert_eq (hpr t) (hfr s) (ht.trans hs.symm)
    exact disjoint_left.mp cross (hp (mem_range_self t)) (Or.inl (eq.symm ▸ hf (mem_range_self s)))
  · have hsS : clockEnergy u < S^2 := small hs
    exact (not_lt_of_ge hsS.le) (ht ▸ hPsmall t)
  · have eq := invert_eq (hpr t) (hgr s) (ht.trans hs.symm)
    exact disjoint_left.mp cross (hp (mem_range_self t)) (Or.inr (eq.symm ▸ hg (mem_range_self s)))

theorem actual_same_color_tail_separation : SameColorTailSeparation := by
  intro n ω w pr cross
  obtain ⟨wn,ws,en,es⟩ := cross
  let r := exitRadius n
  have hr : 0 < r := by unfold r exitRadius; positivity
  let θ (i : Fin 4) := physicalClockAngle (w.pointAt i)
  obtain ⟨ord,span⟩ := actual_exit_angles_strict n w.pointAt w.pointAt_mem
  have ends (i : Fin 4) : clockwisePoint r (θ i) = w.pointAt i :=
    physicalClockAngle_recovers hr (w.pointAt_mem i).1
  have cross' : Disjoint (w.west.carrier ∪ w.east.carrier) (w.north.carrier ∪ w.south.carrier) :=
    Disjoint.union_left (wn.union_right ws) (en.union_right es)
  have intersect (p : Path w.west.point w.east.point) (q : Path w.north.point w.south.point)
      (hp : ∀ t, clockEnergy (p t) ≤ r^2) (hq : ∀ t, clockEnergy (q t) ≤ r^2) :
      (range p ∩ range q).Nonempty := by
    let P := p.cast (ends 0) (ends 2)
    let Q := q.cast (ends 1) (ends 3)
    exact round_disk_paths_of_angular_order hr θ ord span P Q hp hq
  exact ⟨no_same_meeting_of_opposite_crossing w.west w.east w.north w.south pr.2.1
      pr.2.2.2 cross' intersect,
    no_same_meeting_of_opposite_crossing w.north w.south w.west w.east pr.1
      pr.2.2.1 cross'.symm (fun p q hp hq => inter_comm _ _ ▸ intersect q p hq hp)⟩

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_same_color_tail_separation
