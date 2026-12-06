import RepairCombingCutInnerInvertDrawing
import RepairPositiveRiverInnerRouting

open Set
namespace Q23.Repair
set_option maxHeartbeats 1000000

theorem CombingInvertedDisk.closedDisk_congr {c : Plane} {D B : JordanDisk}
    (X : CombingInvertedDisk c D) (Y : CombingInvertedDisk c B)
    (h : D.closedDisk = B.closedDisk) : X.disk.closedDisk = Y.disk.closedDisk := by
  have hO : D.openDisk = B.openDisk := by
    rw [← D.interior_closedDisk_eq_openDisk, ← B.interior_closedDisk_eq_openDisk,h]
  have h' : X.disk.openDisk = Y.disk.openDisk := by
    ext y
    by_cases hy : y = c
    · subst y
      exact iff_of_true X.center Y.center
    · have hn : combingInvert c y ≠ c := fun he => hy
        ((combingInvert_involutive c).injective (he.trans (combingInvert_center c).symm))
      have h₁ := X.open_swap (combingInvert c y) hn
      have h₂ := Y.open_swap (combingInvert c y) hn
      rw [combingInvert_involutive,h] at h₁
      rw [combingInvert_involutive] at h₂
      exact h₁.trans h₂.symm
  rw [← X.disk.closure_openDisk,← Y.disk.closure_openDisk,h']

noncomputable def RailedAnnulus.invertAt {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (c : Plane) (hc : c ∈ A.inner.openDisk)
    (U : CombingInvertedDisk c A.outer) (V : CombingInvertedDisk c A.inner)
    (K : ∀ i, CombingInvertedDisk c (R.circle i).disk) :
    RailedAnnulus (A.invertAt c hc U V) a s := by
  let d := A.drawing
  let hc' := A.arc_ne_inner_point hc
  have hRev (j : Fin s) :
      (d.invertAt c hc').pathImage (positiveRiver_reverse (R.rail j)) =
        combingInvert c '' d.pathImage (R.rail j) := by
    have H := positiveRiver_reverse_support (R.rail j)
    unfold LocalDrawing.pathImage
    rw [H.2.2.1,H.2.2.2,d.invertAt_graphImage]
  let J (i : Fin a) : EmbeddedJordanCycle (A.invertAt c hc U V).drawing :=
    ⟨(R.circle i.rev).cycle,(K i.rev).disk,(R.circle i.rev).edges_local,by
      change (d.invertAt c hc').graphImage _ _ = _
      rw [d.invertAt_graphImage,← LocalDrawing.cycleImage,(R.circle i.rev).image_eq_boundary,(K i.rev).boundary]⟩
  have hCir (i : Fin a) : (d.invertAt c hc').cycleImage (J i).cycle =
      combingInvert c '' d.cycleImage (R.circle i.rev).cycle :=
    d.invertAt_graphImage _ _ _ _
  have hB (X : JordanDisk) (hX : X = A.inner) : c ∈ X.openDisk := hX ▸ hc
  have hClo : closedAnnulus V.disk U.disk = combingInvert c '' A.closedRegion :=
    U.closedAnnulus_image V hc
  refine {
    circles_at_least_two := R.circles_at_least_two
    circle := J
    outer_boundary := ?_
    inner_boundary := ?_
    nested := ?_
    circle_vertices_disjoint := ?_
    circles_in_annulus := ?_
    rail := fun j => positiveRiver_reverse (R.rail j)
    rail_nontrivial := R.rail_nontrivial
    rail_edges_local := ?_
    rail_in_annulus := ?_
    rails_disjoint := ?_
    start_on_outer := ?_
    finish_on_inner := ?_
    circle_rail_connected := ?_
    circles_met_in_order := ?_
    outer_contact_endpoint := ?_
    inner_contact_endpoint := ?_
  }
  · intro i hi
    apply (K i.rev).closedDisk_congr V
    exact R.inner_boundary i.rev (by simp [Fin.val_rev]; have := i.isLt; omega)
  · intro i hi
    apply (K i.rev).closedDisk_congr U
    exact R.outer_boundary i.rev (by simp [Fin.val_rev]; have := i.isLt; omega)
  · intro i j hij
    exact (K j.rev).nested (K i.rev) (R.nested j.rev i.rev (by
      simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega))
  · intro i j hij
    exact R.circle_vertices_disjoint _ _ (Fin.rev_injective.ne hij)
  · intro i
    change (d.invertAt c hc').cycleImage (J i).cycle ⊆ closedAnnulus V.disk U.disk
    rw [hCir,hClo]
    exact image_mono (R.circles_in_annulus i.rev)
  · intro j
    rw [(positiveRiver_reverse_support (R.rail j)).2.2.2]
    exact R.rail_edges_local j
  · intro j
    change (d.invertAt c hc').pathImage (positiveRiver_reverse (R.rail j)) ⊆ closedAnnulus V.disk U.disk
    rw [hRev,hClo]
    exact image_mono (R.rail_in_annulus j)
  · intro i j hij
    rw [(positiveRiver_reverse_support (R.rail i)).2.2.1,(positiveRiver_reverse_support (R.rail j)).2.2.1]
    exact R.rails_disjoint i j hij
  · intro j
    change combingInvert c (d.vertexPoint (positiveRiver_reverse (R.rail j)).start) ∈ V.disk.boundary
    rw [(positiveRiver_reverse_support (R.rail j)).1,V.boundary]
    exact mem_image_of_mem _ (R.finish_on_inner j)
  · intro j
    change combingInvert c (d.vertexPoint (positiveRiver_reverse (R.rail j)).finish) ∈ U.disk.boundary
    rw [(positiveRiver_reverse_support (R.rail j)).2.1,U.boundary]
    exact mem_image_of_mem _ (R.start_on_outer j)
  · intro i j
    change IsConnected ((d.invertAt c hc').cycleImage (J i).cycle ∩
      (d.invertAt c hc').pathImage (positiveRiver_reverse (R.rail j)))
    rw [hCir,hRev,← image_inter (combingInvert_involutive c).injective]
    exact (R.circle_rail_connected i.rev j).image _ ((combingInvert_continuousOn c).mono
      (fun p hp hpc => (R.rail_in_annulus j hp.2).2 ((mem_singleton_iff.mp hpc).symm ▸ hc)))
  · intro j
    obtain ⟨f,hf,hm⟩ := R.circles_met_in_order j
    refine ⟨fun i => (f i.rev).rev,fun i => ?_,?_⟩
    · change (R.rail j).vertex ((f i.rev).rev.rev) ∈ (R.circle i.rev).cycle.vertexSet
      rw [Fin.rev_rev]
      exact hf _
    · intro i k hik
      change (f i.rev).rev.val < (f k.rev).rev.val
      have hh := hm k.rev i.rev (by
        simp only [Fin.val_rev]; have := i.isLt; have := k.isLt; omega)
      simp only [Fin.val_rev]
      have := (f i.rev).isLt
      have := (f k.rev).isLt
      omega
  · intro i j hi
    change ((d.invertAt c hc').cycleImage (J i).cycle ∩
      (d.invertAt c hc').pathImage (positiveRiver_reverse (R.rail j))) = _
    rw [hCir,hRev,← image_inter (combingInvert_involutive c).injective,
      R.inner_contact_endpoint i.rev j (by simp [Fin.val_rev]; have := i.isLt; omega),
      image_singleton]
    simp only [LocalAnnulusEmbedding.invertAt,LocalDrawing.invertAt,Function.comp_apply,
      (positiveRiver_reverse_support (R.rail j)).1]
  · intro i j hi
    change ((d.invertAt c hc').cycleImage (J i).cycle ∩
      (d.invertAt c hc').pathImage (positiveRiver_reverse (R.rail j))) = _
    rw [hCir,hRev,← image_inter (combingInvert_involutive c).injective,
      R.outer_contact_endpoint i.rev j (by simp [Fin.val_rev]; have := i.isLt; omega),
      image_singleton]
    simp only [LocalAnnulusEmbedding.invertAt,LocalDrawing.invertAt,Function.comp_apply,
      (positiveRiver_reverse_support (R.rail j)).2.1]

end Q23.Repair
#print axioms Q23.Repair.RailedAnnulus.invertAt
