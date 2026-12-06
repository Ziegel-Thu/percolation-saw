import RepairCombingCutDualFinite
import Mathlib.Data.Fintype.EquivFin

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

private theorem atomic_cover_mem {full : List Piece} {x : GeoPlane} :
    x ∈ cover full ↔ ∃ P ∈ full, x ∈ P.seg := by simp [cover,Set.mem_iUnion]

theorem cover_subset_of_piece_subset {A B : List Piece} (h : A ⊆ B) :
    cover A ⊆ cover B := by
  intro x hx
  obtain ⟨P,hP,hm⟩ := atomic_cover_mem.mp hx
  exact mem_cover (h hP) hm

/-- Complements of finite nondegenerate atomic drawings are dense; the
small point can be chosen without changing any face assignment. -/
theorem exists_complement_in_ball (full : List Piece) (hn : ∀ P ∈ full, P.Nondeg)
    (q : GeoPlane) (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ ball q ε, z ∉ cover full := by
  classical
  obtain ⟨u,hu,hlev⟩ := exists_direction_hgt_ne full hn
  have per (P : Piece) (hP : P ∈ full) :
      {t : ℝ | q+t • u ∈ P.seg}.Finite := by
    have hSide : atomicSide P.1 P.2 u ≠ 0 := by
      rw [atomicSide_ray_relation,sub_ne_zero]
      exact hlev P hP
    refine Set.Subsingleton.finite ?_
    intro j hj k hk
    have hj' := atomicSide_eq_of_mem P.1 P.2 (q+j • u) hj
    have hk' := atomicSide_eq_of_mem P.1 P.2 (q+k • u) hk
    simp only [map_add,map_smul,smul_eq_mul] at hj' hk'
    exact mul_right_cancel₀ hSide (by linarith)
  have hBad : {t : ℝ | q+t • u ∈ cover full}.Finite :=
    (full.finite_toSet.biUnion per).subset (by
      intro t ht
      obtain ⟨P,hP,hm⟩ := atomic_cover_mem.mp ht
      exact mem_iUnion₂.mpr ⟨P,hP,hm⟩)
  have hGood : ∃ t ∈ Ioo (0:ℝ) ε, q+t • u ∉ cover full := by
    by_contra! h
    exact (Ioo_infinite hε).not_finite (hBad.subset h)
  obtain ⟨t,ht,ht'⟩ := hGood
  refine ⟨q+t • u,Metric.mem_ball.mpr ?_,ht'⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hu,mul_one,abs_of_pos ht.1]
  exact ht.2

namespace OverlayFace

variable {old new : List Piece}

theorem subset_clear (F : OverlayFace new) : F.val ⊆ (cover new)ᶜ := by
  obtain ⟨x,hx,he⟩ := F.property
  rw [he]
  exact connectedComponentIn_subset _ _

theorem isPreconnected_face (F : OverlayFace new) : IsPreconnected F.val := by
  obtain ⟨x,hx,he⟩ := F.property
  rw [he]
  exact isPreconnected_connectedComponentIn

theorem isOpen_face (F : OverlayFace new) : IsOpen F.val := by
  obtain ⟨x,hx,he⟩ := F.property
  rw [he]
  exact Schoenflies.Plane.isOpen_connectedComponentIn (isClosed_cover _).isOpen_compl

/-- Forget new pieces to project any genuine refined face to its old
component. This map is independent of the choice of face sample. -/
noncomputable def forget (sub : old ⊆ new) (F : OverlayFace new) : OverlayFace old :=
  let x := F.property.choose
  atPoint x (fun hx => F.property.choose_spec.1 (cover_subset_of_piece_subset sub hx))

theorem forget_atPoint (sub : old ⊆ new) {x : GeoPlane} (hx : x ∉ cover new) :
    forget sub (atPoint x hx) = atPoint x (fun hx' => hx (cover_subset_of_piece_subset sub hx')) := by
  let F := atPoint x hx
  let z := F.property.choose
  have hz : z ∉ cover new := F.property.choose_spec.1
  have hzs : z ∈ F.val := by
    rw [F.property.choose_spec.2]
    exact mem_connectedComponentIn hz
  have hxF : x ∈ F.val := mem_connectedComponentIn hx
  have hsub : F.val ⊆ (cover old)ᶜ :=
    F.subset_clear.trans (compl_subset_compl.mpr (cover_subset_of_piece_subset sub))
  exact at_eq_of_mem (hsub hzs) (hsub hxF) (F.isPreconnected_face.subset_connectedComponentIn hzs hsub hxF)

theorem forget_surjective (sub : old ⊆ new) (hn : ∀ P ∈ new, P.Nondeg) :
    Function.Surjective (forget sub) := by
  intro F
  obtain ⟨x,hx,he⟩ := F.property
  have hxF : x ∈ F.val := he.symm ▸ mem_connectedComponentIn hx
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp F.isOpen_face x hxF
  obtain ⟨z,hz,hzout⟩ := exists_complement_in_ball new hn x ε hε
  use atPoint z hzout
  rw [forget_atPoint]
  have hnz : z ∈ connectedComponentIn (cover old)ᶜ x := he ▸ hB hz
  have hSame := at_eq_of_mem hx (fun h => hzout (cover_subset_of_piece_subset sub h)) hnz
  exact hSame.symm.trans (Subtype.ext he.symm)

/-- Removing an atomic piece brings its two actual adjacent faces
together. This statement concerns original face components, not mere
adjacency in a graph assigned by hand. -/
theorem forget_merges_window (sub : old ⊆ new) (hN : old.Nodup)
    {d : GeoPlane} (W : EdgeSideWindow new d) (hp : (W.a,W.b) ∉ old) :
    forget sub (minus W) = forget sub (plus W) := by
  classical
  have hM := W.nearby_minus W.tpos le_rfl
  have hP := W.nearby_plus W.tpos le_rfl
  have hMout : W.p-W.t₀ • d ∉ cover new := connectedComponentIn_subset _ _ hM
  have hPout : W.p+W.t₀ • d ∉ cover new := connectedComponentIn_subset _ _ hP
  have hh := W.frontier_step sub hN hM hP
  rw [decide_eq_false hp] at hh
  cases hh with
  | same S hS hsub hx hy =>
    change forget sub (atPoint (W.p-W.t₀ • d) hMout) =
      forget sub (atPoint (W.p+W.t₀ • d) hPout)
    rw [forget_atPoint,forget_atPoint]
    exact at_eq_of_mem _ _ (hS.subset_connectedComponentIn hx hsub hy)

theorem face_count_strict_of_removed_two_sided_piece
    (sub : old ⊆ new) (hn : ∀ P ∈ new, P.Nondeg)
    (cleanOld : CleanAtomicOverlay old) (cleanNew : CleanAtomicOverlay new)
    {d : GeoPlane} (W : EdgeSideWindow new d)
    (hp : (W.a,W.b) ∉ old) (htwo : minus W ≠ plus W) :
    Nat.card (OverlayFace old) < Nat.card (OverlayFace new) := by
  classical
  letI : Finite (OverlayFace old) := overlayFace_finite old cleanOld
  letI : Finite (OverlayFace new) := overlayFace_finite new cleanNew
  letI : Fintype (OverlayFace old) := Fintype.ofFinite _
  letI : Fintype (OverlayFace new) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective (forget sub) (forget_surjective sub hn)
    (fun h => htwo (h (forget_merges_window sub cleanOld.nodup W hp)))

end OverlayFace
end Q23.Repair
#print axioms Q23.Repair.OverlayFace.face_count_strict_of_removed_two_sided_piece
