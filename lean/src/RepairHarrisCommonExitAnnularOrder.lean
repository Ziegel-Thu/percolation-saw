import RepairHarrisCommonExitCylinder

open Set
namespace Q23.RepairPercolation.Harris
open Q23.Repair.AnnularSlit
noncomputable section

def FourActualExits.pointAt {n : ℕ} {ω : Environment} (w : FourActualExits n ω) :
    Fin 4 → ExitPlane := ![w.west.point,w.north.point,w.east.point,w.south.point]

def FourActualExits.carrierAt {n : ℕ} {ω : Environment} (w : FourActualExits n ω) :
    Fin 4 → Set ExitPlane := ![w.west.carrier,w.north.carrier,w.east.carrier,w.south.carrier]

theorem FourActualExits.pointAt_mem {n : ℕ} {ω : Environment} (w : FourActualExits n ω)
    (i : Fin 4) : w.pointAt i ∈ exitArc n i := by
  fin_cases i
  · exact w.west.sector
  · exact w.north.sector
  · exact w.east.sector
  · exact w.south.sector

theorem FourActualExits.carrierAt_disjoint {n : ℕ} {ω : Environment} {w : FourActualExits n ω}
    (h : w.crossDisjoint) (s : w.sameDisjoint) (i j : Fin 4) (hne : i ≠ j) :
    Disjoint (w.carrierAt i) (w.carrierAt j) := by
  obtain ⟨wn,ws,en,es⟩ := h
  obtain ⟨we,ns⟩ := s
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact wn | exact wn.symm | exact we | exact we.symm
          | exact ws | exact ws.symm | exact en | exact en.symm | exact ns | exact ns.symm
          | exact es | exact es.symm

theorem NamedOuterCuts.hitAt_energy {n : ℕ} {ω : Environment} {w : FourActualExits n ω}
    (cut : NamedOuterCuts w) (i : Fin 4) : clockEnergy (cut.hitAt i) = cut.radius^2 := by
  fin_cases i
  · exact cut.west.onCircle
  · exact cut.north.onCircle
  · exact cut.east.onCircle
  · exact cut.south.onCircle

theorem NamedOuterCuts.annulus_paths {n : ℕ} {ω : Environment} {w : FourActualExits n ω}
    (cuts : NamedOuterCuts w) (i : Fin 4) :
    ∃ p : Path (w.pointAt i) (cuts.hitAt i), range p ⊆ w.carrierAt i ∧
      ∀ t, (exitRadius n)^2 ≤ clockEnergy (p t) ∧ clockEnergy (p t) ≤ cuts.radius^2 := by
  fin_cases i
  · exact cuts.west.annulus_path cuts.genericRadius
  · exact cuts.north.annulus_path cuts.genericRadius
  · exact cuts.east.annulus_path cuts.genericRadius
  · exact cuts.south.annulus_path cuts.genericRadius

theorem clockEnergy_clockwisePoint (r a : ℝ) : clockEnergy (clockwisePoint r a) = r^2 := by
  unfold clockEnergy clockwisePoint
  change (r * Real.cos a)^2 + (-(r * Real.sin a))^2 = r^2
  nlinarith [congrArg (fun x : ℝ => r^2*x) (Real.cos_sq_add_sin_sq a)]

private theorem clockPolar_congr {x y : ExitPlane} (h : x = y)
    (hx : clockComplex x ≠ 0) (hy : clockComplex y ≠ 0) :
    clockPolar x hx = clockPolar y hy := by subst y; rfl

/-- Current geometric cutoff: the signed angular lift proves order
for the four physically named arms, without any monotonicity in radius. -/
theorem actual_outer_cuts_preserve_cyclic_order : OuterCutsPreserveCyclicOrder := by
  intro n ω w cross same cuts
  let r := exitRadius n
  let R := cuts.radius
  have hr : 0 < r := by dsimp [r,exitRadius]; positivity
  have hrR : r < R := cuts.larger
  have hR : 0 < R := hr.trans hrR
  have hi (i : Fin 4) : clockEnergy (w.pointAt i) = r^2 :=
    (w.pointAt_mem i).1
  have ho (i : Fin 4) : clockEnergy (cuts.hitAt i) = R^2 := cuts.hitAt_energy i
  choose p hp hbound using cuts.annulus_paths
  let A (i : Fin 4) := cylinderOfAnnularPath hr hrR (p i) (hi i) (ho i) (hbound i)
  have sep (i j : Fin 4) (hij : i ≠ j) : (A i).Separated (A j) :=
    cylinderOfAnnularPath_separated hr hrR (p i) (p j) (hi i) (ho i) (hi j) (ho j)
      (hbound i) (hbound j)
      ((w.carrierAt_disjoint cross same i j hij).mono (hp i) (hp j))
  let θ (i : Fin 4) := physicalClockAngle (w.pointAt i)
  obtain ⟨ord,span⟩ := actual_exit_angles_strict n w.pointAt w.pointAt_mem
  have a₀ (i : Fin 4) : Circle.exp (θ i) = (A i).angle 0 := by
    have hs : clockwisePoint r (θ i) = w.pointAt i := physicalClockAngle_recovers hr (hi i)
    have nonzero := clockComplex_ne_zero hr (hbound i 0).1
    change Circle.exp (θ i) = clockPolar (p i 0) nonzero
    have he : p i 0 = clockwisePoint r (θ i) := (p i).source.trans hs.symm
    let nx := clockComplex_ne_zero hr (clockEnergy_clockwisePoint r (θ i)).ge
    exact (clockPolar_boundary hr (θ i) nx).symm.trans (clockPolar_congr he.symm nx nonzero)
  let lift (i : Fin 4) := (A i).lift (θ i) (a₀ i) 1
  refine ⟨lift,CylinderPath.signed_family_order A θ a₀ sep ord,
    ((A 0).signed_lift_between (A 3) (sep 0 3 (by decide)) (θ 0) (θ 3)
      (a₀ 0) (a₀ 3) (ord (by decide)) span).2,?_⟩
  intro i
  have nonzero := clockComplex_ne_zero hr (hbound i 1).1
  have ha : Circle.exp (lift i) = clockPolar (p i 1) nonzero :=
    (A i).lift_angle (θ i) (a₀ i) 1
  have eb : clockEnergy (p i 1) = R^2 := (p i).target.symm ▸ ho i
  have ew := clockEnergy_clockwisePoint R (lift i)
  have nz := clockComplex_ne_zero hR ew.ge
  have eq := clockPolar_energy_injective (hp := nz) (hq := nonzero)
    ((clockPolar_boundary hR (lift i) nz).trans ha) (ew.trans eb.symm)
  exact eq.trans (p i).target

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_outer_cuts_preserve_cyclic_order
