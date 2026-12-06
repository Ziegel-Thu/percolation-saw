import RepairCombingCutDualAffineSweep

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

theorem hgt_self_zero (u : GeoPlane) : hgt u u = 0 := by
  simp only [hgt_eq]
  ring

theorem hgt_swap (u v : GeoPlane) : hgt u v = -hgt v u := by
  simp only [hgt_eq]
  ring

/-- Finite collections of forbidden affine lines do not cover the
plane. A common transverse ray reduces each line to at most one
forbidden real parameter. -/
theorem exists_away_from_finite_affine_lines (A : Set (GeoPlane × GeoPlane))
    (hA : A.Finite) (hn : ∀ v ∈ A, v.1 ≠ 0) :
    ∃ z : GeoPlane, ∀ v ∈ A, hgt v.1 (z-v.2) ≠ 0 := by
  classical
  obtain ⟨u,_,hu⟩ := Schoenflies.Plane.exists_isDirection_det_ne_zero (hA.image Prod.fst)
  have hdir (v : GeoPlane × GeoPlane) (hv : v ∈ A) : hgt v.1 u ≠ 0 := by
    rw [hgt_swap,neg_ne_zero]
    exact hu _ ⟨v,hv,rfl⟩ (hn _ hv)
  have hf (v : GeoPlane × GeoPlane) (hv : v ∈ A) :
      {t : ℝ | hgt v.1 (t • u-v.2) = 0}.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    have eq (t : ℝ) : hgt v.1 (t • u-v.2) = t*hgt v.1 u - hgt v.1 v.2 := by
      rw [hgt_sub]
      simp only [hgt_eq,Schoenflies.Plane.smul_apply]
      ring
    have hx' : hgt v.1 (x • u-v.2) = 0 := hx
    have hy' : hgt v.1 (y • u-v.2) = 0 := hy
    rw [eq] at hx' hy'
    apply mul_right_cancel₀ (hdir v hv)
    linarith
  let B := ⋃ v ∈ A, {t : ℝ | hgt v.1 (t • u-v.2) = 0}
  have hB : B.Finite := hA.biUnion hf
  have hB' : B ≠ univ := fun h => infinite_univ.not_finite (h ▸ hB)
  obtain ⟨t,ht⟩ := Set.nonempty_compl.2 hB'
  exact ⟨t • u,fun v hv he => ht (mem_iUnion₂.mpr ⟨v,hv,he⟩)⟩

private theorem cover_atoms {x : GeoPlane} {L : List Piece} :
    x ∈ cover L ↔ ∃ P ∈ L, x ∈ P.seg := by simp [cover,Set.mem_iUnion]

private theorem end_ne_of_away {full : List Piece} {x : GeoPlane}
    (hx : x ∉ cover full) {P : Piece} (hp : P ∈ full) :
    P.1 ≠ x ∧ P.2 ≠ x :=
  ⟨fun h => hx (mem_cover hp (h ▸ left_mem_segment ℝ P.1 P.2)),
   fun h => hx (mem_cover hp (h ▸ right_mem_segment ℝ P.1 P.2))⟩

private theorem affine_avoids_end {x m w : GeoPlane} (hx : w ≠ x)
    (h : hgt (w-x) (m-x) ≠ 0) (t : ℝ) : overlaySweep x m t ≠ w := by
  intro he
  have htest := congrArg (hgt (w-x)) he
  rw [overlaySweep,hgt_add_smul] at htest
  have hz : hgt (w-x) w = hgt (w-x) x := by
    have heq := hgt_sub (w-x) w x
    rw [hgt_self_zero] at heq
    linarith
  rw [hz] at htest
  have heq : t*hgt (w-x) (m-x) = 0 := by linarith
  rcases mul_eq_zero.mp heq with hzero|hn
  · rw [hzero,overlaySweep_zero] at he
    exact hx he.symm
  · exact h hn

/-- The true polygonal dual is connected: join any two complementary
points by two affine legs after choosing a bend off the finite family
of bad lines. This does not insert any unobserved combinatorial dual
edges. -/
theorem overlay_dual_connected
    (full : List Piece) (clean : CleanAtomicOverlay full)
    [Nonempty (OverlayFace full)] :
    (OverlayFace.dual full).Connected := by
  classical
  refine (SimpleGraph.connected_iff _).mpr ⟨?_,inferInstance⟩
  intro U V
  obtain ⟨x,hx,he₁⟩ := U.property
  obtain ⟨y,hy,he₂⟩ := V.property
  have hU : U = OverlayFace.atPoint x hx := Subtype.ext he₁
  have hV : V = OverlayFace.atPoint y hy := Subtype.ext he₂
  let P : Set Piece := {p | p ∈ full}
  let A := (fun p : Piece => (p.2-p.1,p.1)) '' P ∪
    (fun p : Piece => (p.2-p.1,x)) '' P ∪
    (fun p : Piece => (p.2-p.1,y)) '' P ∪
    (fun p : Piece => (p.1-x,x)) '' P ∪
    (fun p : Piece => (p.2-x,x)) '' P ∪
    (fun p : Piece => (p.1-y,y)) '' P ∪
    (fun p : Piece => (p.2-y,y)) '' P
  have hP : P.Finite := full.finite_toSet
  have hA : A.Finite :=
    ((((((hP.image _).union (hP.image _)).union (hP.image _)).union
      (hP.image _)).union (hP.image _)).union (hP.image _)).union (hP.image _)
  have hnd (p : Piece) (h : p ∈ P) : p.2-p.1 ≠ 0 :=
    sub_ne_zero.2 (clean.nondeg p h).symm
  have hn : ∀ v ∈ A, v.1 ≠ 0 := by
    intro v hv
    rcases hv with (((((h|h)|h)|h)|h)|h)|h
    all_goals obtain ⟨p,hp,rfl⟩ := h
    · exact hnd p hp
    · exact hnd p hp
    · exact hnd p hp
    · exact sub_ne_zero.2 (end_ne_of_away hx hp).1
    · exact sub_ne_zero.2 (end_ne_of_away hx hp).2
    · exact sub_ne_zero.2 (end_ne_of_away hy hp).1
    · exact sub_ne_zero.2 (end_ne_of_away hy hp).2
  obtain ⟨m,hm⟩ := exists_away_from_finite_affine_lines A hA hn
  have hm₁ : m ∉ cover full := by
    intro h
    obtain ⟨p,hp,hmp⟩ := cover_atoms.mp h
    have hside := atomicSide_eq_of_mem _ _ _ hmp
    have neq := hm (p.2-p.1,p.1) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p,hp,rfl⟩))))))
    apply neq
    change hgt (p.2-p.1) (m-p.1) = 0
    rw [hgt_sub]
    exact sub_eq_zero.mpr hside
  have hx₁ := overlay_dual_reachable_of_clean_affine full clean hx hm₁
    (fun p hp => hm (p.2-p.1,x) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p,hp,rfl⟩)))))))
    (fun p hp t _ => ⟨affine_avoids_end (end_ne_of_away hx hp).1
      (hm (p.1-x,x) (Or.inl (Or.inl (Or.inl (Or.inr ⟨p,hp,rfl⟩))))) t,
      affine_avoids_end (end_ne_of_away hx hp).2
      (hm (p.2-x,x) (Or.inl (Or.inl (Or.inr ⟨p,hp,rfl⟩)))) t⟩)
  have hy₁ := overlay_dual_reachable_of_clean_affine full clean hy hm₁
    (fun p hp => hm (p.2-p.1,y) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p,hp,rfl⟩))))))
    (fun p hp t _ => ⟨affine_avoids_end (end_ne_of_away hy hp).1
      (hm (p.1-y,y) (Or.inl (Or.inr ⟨p,hp,rfl⟩))) t,
      affine_avoids_end (end_ne_of_away hy hp).2
      (hm (p.2-y,y) (Or.inr ⟨p,hp,rfl⟩)) t⟩)
  rw [hU,hV]
  exact hx₁.trans hy₁.symm

end Q23.Repair
#print axioms Q23.Repair.overlay_dual_connected
