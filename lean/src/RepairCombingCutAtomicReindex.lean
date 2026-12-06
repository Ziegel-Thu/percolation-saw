import RepairCombingCutAtomicRotationComplete
import RepairCombingCutDualAtomicIndex
import RepairCombingCutBendFaces
import RepairCombingCutAtomicFaceClosure

open Set Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

/-- The geometric atoms and all their endpoints can be indexed as the
finite multigraph used by Q23's actual rotation lemmas. -/
theorem exists_labelledAtomicDrawing (full : List Piece) :
    ∃ G : FiniteMultigraph, ∃ A : LabelledAtomicDrawing G full,
      Set.range A.point = {x | ∃ P ∈ full, x = P.1 ∨ x = P.2} := by
  classical
  let P := {p : Piece // p ∈ full}
  let X := {x : E // ∃ p ∈ full, x = p.1 ∨ x = p.2}
  letI : Finite P := full.finite_toSet
  have hx : {x : E | ∃ p ∈ full, x = p.1 ∨ x = p.2}.Finite := by
    have h := (full.finite_toSet.image Prod.fst).union (full.finite_toSet.image Prod.snd)
    apply h.subset
    rintro x ⟨p,hp,h|h⟩
    · exact Or.inl ⟨p,hp,h.symm⟩
    · exact Or.inr ⟨p,hp,h.symm⟩
  letI : Finite X := hx
  letI : Fintype P := Fintype.ofFinite P
  letI : Fintype X := Fintype.ofFinite X
  let p : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let x : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let G : FiniteMultigraph :=
    ⟨Fintype.card X,Fintype.card P,
      fun e => x.symm ⟨(p e).val.1,(p e).val,(p e).property,Or.inl rfl⟩,
      fun e => x.symm ⟨(p e).val.2,(p e).val,(p e).property,Or.inr rfl⟩⟩
  refine ⟨G,⟨fun v => (x v).val,Subtype.val_injective.comp x.injective,p,?_⟩,?_⟩
  · intro e
    change (p e).val =
      ((x (x.symm ⟨(p e).val.1,(p e).val,(p e).property,Or.inl rfl⟩)).val,
       (x (x.symm ⟨(p e).val.2,(p e).val,(p e).property,Or.inr rfl⟩)).val)
    simp
  · ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact (x v).property
    · intro hz
      let v : X := ⟨z,hz⟩
      exact ⟨x.symm v,congrArg Subtype.val (x.apply_symm_apply v)⟩

/-- A physical face rotation at a point, indexed directly by the
geometric atoms rather than by an arbitrary Fin-labelled subdivision. -/
structure AtomicFaceCorners {full : List Piece}
    (L R : {P : Piece // P ∈ full} → OverlayFace full) (x : E) where
  n : ℕ
  dart : Fin (n+1) ≃ AtomicIncident full x
  corner : Fin (n+1) → OverlayFace full
  adjacent : ∀ i, let a := dart i
    s(L ⟨a.val,a.property.1⟩,R ⟨a.val,a.property.1⟩) = s(corner i,corner (i+1))

/-- Actual face indices have equal unordered pairs at any true
two-atom bend. The original geometric points do not need a supplied
rotation system or a pre-existing Fin-indexing of the atoms. -/
theorem overlay_dual_indices_constant_at_bends (full : List Piece) (clean : CleanAtomicOverlay full) :
    ∃ L R : {P : Piece // P ∈ full} → OverlayFace full,
      (∀ U V : OverlayFace full, (OverlayFace.dual full).Adj U V ↔
        U ≠ V ∧ ∃ P : {P : Piece // P ∈ full},
          (U = L P ∧ V = R P) ∨ (U = R P ∧ V = L P)) ∧
      (∀ P : {P : Piece // P ∈ full}, P.val.seg ⊆ closure (L P).val ∩ closure (R P).val) ∧
      (∀ (P : {P : Piece // P ∈ full}) (d : E) (W : EdgeSideWindow full d),
        W.a = P.val.1 → W.b = P.val.2 →
          (OverlayFace.minus W = L P ∧ OverlayFace.plus W = R P) ∨
          (OverlayFace.minus W = R P ∧ OverlayFace.plus W = L P)) ∧
      (∀ x : E, IsEmpty (AtomicIncident full x) ∨ Nonempty (AtomicFaceCorners L R x)) ∧
      ∀ (x : E) (deg : Nat.card (AtomicIncident full x) = 2) (p q : AtomicIncident full x),
        s(L ⟨p.val,p.property.1⟩,R ⟨p.val,p.property.1⟩) =
        s(L ⟨q.val,q.property.1⟩,R ⟨q.val,q.property.1⟩) := by
  obtain ⟨L,R,corr,dual⟩ := overlay_dual_indices_and_windows full clean
  obtain ⟨G,A,ran⟩ := exists_labelledAtomicDrawing full
  let left := L ∘ A.labels
  let right := R ∘ A.labels
  have rot := A.atomic_rotation clean left right (fun e u K ha hb => corr (A.labels e) u K ha hb)
  have corners (x : E) : IsEmpty (AtomicIncident full x) ∨ Nonempty (AtomicFaceCorners L R x) := by
    rcases isEmpty_or_nonempty (AtomicIncident full x) with empty|nonempty
    · exact Or.inl empty
    obtain ⟨p⟩ := nonempty
    have hx : x ∈ Set.range A.point := by
      rw [ran]
      exact ⟨p.val,p.property.1,p.property.2.imp Eq.symm Eq.symm⟩
    obtain ⟨v,rfl⟩ := hx
    let equiv := A.dartEquiv clean v
    rcases rot v with empty|nonempty
    · exact (empty.false (equiv.symm p)).elim
    obtain ⟨r⟩ := nonempty
    refine Or.inr ⟨⟨r.n,r.dart.trans equiv,r.corner,?_⟩⟩
    intro i
    have h := r.adjacent i
    have key : A.labels (r.dart i).val.1 =
        ⟨(equiv (r.dart i)).val,(equiv (r.dart i)).property.1⟩ := by
      apply Subtype.ext
      rfl
    change (L (A.labels (r.dart i).val.1) = r.corner i ∧
      R (A.labels (r.dart i).val.1) = r.corner (i+1)) ∨
      (R (A.labels (r.dart i).val.1) = r.corner i ∧
      L (A.labels (r.dart i).val.1) = r.corner (i+1)) at h
    rw [key] at h
    exact Sym2.eq_iff.mpr (h.imp id (fun g => ⟨g.2,g.1⟩))
  refine ⟨L,R,dual,(fun P => labelled_atom_in_closures clean P.val P.property (L P) (R P) (corr P)),corr,corners,?_⟩
  intro x deg p q
  have hx : x ∈ Set.range A.point := by
    rw [ran]
    exact ⟨p.val,p.property.1,p.property.2.imp Eq.symm Eq.symm⟩
  obtain ⟨v,rfl⟩ := hx
  let equiv := A.dartEquiv clean v
  let i := equiv.symm p
  let j := equiv.symm q
  have cd : Nat.card (PrimalIncidentDart G v) = 2 := (Nat.card_congr equiv).trans deg
  rcases rot v with empty|rr
  · exact (empty.false i).elim
  obtain ⟨r⟩ := rr
  have hp : A.labels i.val.1 = ⟨p.val,p.property.1⟩ := by
    apply Subtype.ext
    change (equiv i).val = p.val
    exact congrArg (fun q : AtomicIncident full (A.point v) => q.val) (equiv.apply_symm_apply p)
  have hq : A.labels j.val.1 = ⟨q.val,q.property.1⟩ := by
    apply Subtype.ext
    change (equiv j).val = q.val
    exact congrArg (fun p : AtomicIncident full (A.point v) => p.val) (equiv.apply_symm_apply q)
  have hh := r.same_face_pair_at_bend cd i j
  change s(L (A.labels i.val.1),R (A.labels i.val.1)) =
    s(L (A.labels j.val.1),R (A.labels j.val.1)) at hh
  simpa only [hp,hq] using hh

end Q23.Repair
#print axioms Q23.Repair.exists_labelledAtomicDrawing
#print axioms Q23.Repair.overlay_dual_indices_constant_at_bends
