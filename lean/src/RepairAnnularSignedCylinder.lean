import RepairPlanarInvarianceWork
import RepairAnnularSlitStripOrder

open Set
namespace Q23.Repair.AnnularSlit
noncomputable section

/-- A path in a genuine angular cylinder chart. Its two circular boundary
coordinates are fixed, not chosen independently up to reflection. -/
structure CylinderPath where
  angle : C(UnitInterval, Circle)
  height : C(UnitInterval, ℝ)
  start_height : height 0 = 0
  finish_height : height 1 = 1
  in_height : ∀ t, 0 ≤ height t ∧ height t ≤ 1

def CylinderPath.Separated (P Q : CylinderPath) : Prop :=
  ∀ t u, P.angle t = Q.angle u → P.height t ≠ Q.height u

def CylinderPath.lift (P : CylinderPath) (x : ℝ) (h : Circle.exp x = P.angle 0) :
    C(UnitInterval, ℝ) :=
  Circle.isCoveringMap_exp.liftPath P.angle x h.symm

theorem CylinderPath.lift_start (P : CylinderPath) (x : ℝ) (h : Circle.exp x = P.angle 0) :
    P.lift x h 0 = x :=
  Circle.isCoveringMap_exp.liftPath_zero P.angle x h.symm

theorem CylinderPath.lift_angle (P : CylinderPath) (x : ℝ) (h : Circle.exp x = P.angle 0)
    (t : UnitInterval) : Circle.exp (P.lift x h t) = P.angle t :=
  congr_fun (Circle.isCoveringMap_exp.liftPath_lifts P.angle x h.symm) t

/-- Lifted heights and angles give actual strip paths. Disjointness in
the projected cylinder precludes even intersections with translates. -/
private theorem strip_preserves (P Q : CylinderPath) (l r : C(UnitInterval, ℝ))
    (hl : ∀ t, Circle.exp (l t) = P.angle t)
    (hr : ∀ t, Circle.exp (r t) = Q.angle t)
    (hs : P.Separated Q) (h0 : l 0 < r 0) : l 1 < r 1 := by
  let z (x y : ℝ) : ℂ := ⟨x,y⟩
  let LF : Path (z (l 0) (P.height 0)) (z (l 1) (P.height 1)) :=
    ⟨⟨fun t => z (l t) (P.height t),
      (Complex.equivRealProdCLM.symm.continuous.comp (l.continuous.prodMk P.height.continuous))⟩,rfl,rfl⟩
  let RF : Path (z (r 0) (Q.height 0)) (z (r 1) (Q.height 1)) :=
    ⟨⟨fun t => z (r t) (Q.height t),
      (Complex.equivRealProdCLM.symm.continuous.comp (r.continuous.prodMk Q.height.continuous))⟩,rfl,rfl⟩
  have hne : l 1 ≠ r 1 := by
    intro h
    have hA : P.angle 1 = Q.angle 1 := (hl 1).symm.trans ((congrArg Circle.exp h).trans (hr 1))
    exact hs 1 1 hA (P.finish_height.trans Q.finish_height.symm)
  by_contra! h
  have h' : r 1 < l 1 := lt_of_le_of_ne h hne.symm
  obtain ⟨w,⟨t,ht⟩,⟨u,hu⟩⟩ := strip_paths_intersect_if_order_flips LF RF
    (show (0:ℝ) < 1 by norm_num) P.start_height P.finish_height Q.start_height Q.finish_height
    h0 h' P.in_height Q.in_height
  have he := ht.trans hu.symm
  have hA : P.angle t = Q.angle u := (hl t).symm.trans
    ((congrArg Circle.exp (congrArg Complex.re he)).trans (hr u))
  exact hs t u hA (congrArg Complex.im he)

/-- Two disjoint connectors preserve the *signed* cyclic direction in a
common angular chart: throughout one full turn about the first connector,
the lift of the second stays in the correct copy at the other boundary. -/
theorem CylinderPath.signed_lift_between (P Q : CylinderPath) (hs : P.Separated Q)
    (x y : ℝ) (hx : Circle.exp x = P.angle 0) (hy : Circle.exp y = Q.angle 0)
    (hxy : x < y) (hyx : y < x+2*Real.pi) :
    P.lift x hx 1 < Q.lift y hy 1 ∧ Q.lift y hy 1 < P.lift x hx 1+2*Real.pi := by
  constructor
  · exact strip_preserves P Q _ _ (P.lift_angle x hx) (Q.lift_angle y hy) hs
      (by rw [P.lift_start,Q.lift_start]; exact hxy)
  · let l : C(UnitInterval,ℝ) := ⟨fun t => P.lift x hx t + 2*Real.pi,
      (P.lift x hx).continuous.add continuous_const⟩
    have hl (t : UnitInterval) : Circle.exp (l t) = P.angle t := by
      change Circle.exp (P.lift x hx t + 2*Real.pi) = _
      rw [Circle.exp_add_two_pi,P.lift_angle]
    exact strip_preserves Q P _ l (Q.lift_angle y hy) hl
      (fun t u h h' => hs u t h.symm h'.symm)
      (by change Q.lift y hy 0 < P.lift x hx 0 + 2*Real.pi
          rw [Q.lift_start,P.lift_start]; exact hyx)

/-- For any finite family all chosen lifted endpoints follow the same
linear instruction order within the chosen full turn. -/
theorem CylinderPath.signed_family_order {ι : Type*} [LinearOrder ι]
    (P : ι → CylinderPath) (θ : ι → ℝ)
    (lifted : ∀ i, Circle.exp (θ i) = (P i).angle 0)
    (sep : ∀ i j, i ≠ j → (P i).Separated (P j))
    (ht : StrictMono θ) :
    StrictMono (fun i => (P i).lift (θ i) (lifted i) 1) :=
  fun i j hij => strip_preserves (P i) (P j) _ _
    ((P i).lift_angle _ _) ((P j).lift_angle _ _) (sep _ _ hij.ne)
    (by rw [CylinderPath.lift_start,CylinderPath.lift_start]; exact ht hij)

#print axioms CylinderPath.signed_lift_between
#print axioms CylinderPath.signed_family_order
end
end Q23.Repair.AnnularSlit
