import RepairCombedProtectedGraphSpec

open Set
namespace Q23.Repair
noncomputable section
namespace ProtectedBuild

variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}

def phys (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) : Set Vertex :=
  protectedBox A n e ∪ range P.2.vertices

def ordinary (ω : Environment) (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) : Set Edge :=
  {f | f ∈ innerEdges (protectedBox A n e) ∧ (f ∈ walkEdges P.2 ∨ ω f = true)}

private theorem box_eq_prod (x : Vertex) (r : ℕ) : box x (r : ℝ) =
    (Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ))).prod (Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ))) := by
  ext y
  change (|(y.1 : ℝ)-(x.1 : ℝ)| ≤ (r:ℝ) ∧ |(y.2 : ℝ)-(x.2 : ℝ)| ≤ (r:ℝ)) ↔ _
  have h (a b : ℤ) : |(a : ℝ) - (b : ℝ)| ≤ (r : ℝ) ↔ b-(r:ℤ) ≤ a ∧ a ≤ b+(r:ℤ) := by
    rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_le]
    constructor
    · intro h; omega
    · intro h; omega
  rw [h,h]
  rfl

private def boxFS (x : Vertex) (r : ℕ) : Finset Vertex :=
  (Finset.Icc (x.1-(r:ℤ)) (x.1+(r:ℤ))) ×ˢ (Finset.Icc (x.2-(r:ℤ)) (x.2+(r:ℤ)))

private theorem coe_boxFS (x : Vertex) (r : ℕ) :
    (boxFS x r : Set Vertex) = box x (r:ℝ) := by
  rw [box_eq_prod]
  ext y
  change y ∈ (boxFS x r : Finset Vertex) ↔ _
  simp only [boxFS,Finset.mem_product,Finset.mem_Icc]
  rfl

private theorem card_boxFS (x : Vertex) (r : ℕ) :
    (boxFS x r).card ≤ 8*(r+1)^2 := by
  unfold boxFS
  rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
  have aux (a : ℤ) : (a+(r:ℤ)+1-(a-(r:ℤ))).toNat = 2*r+1 := by omega
  rw [aux,aux]
  nlinarith [sq_nonneg (r:ℤ)]

private def physFS (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) : Finset Vertex :=
  boxFS (edgeAnchor e) (repairRadius A n) ∪ Finset.univ.image P.2.vertices

private theorem coe_physFS (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) :
    (physFS A n P e : Set Vertex) = phys A n P e := by
  simp [physFS, phys, coe_boxFS, Finset.coe_image]

private instance : Fintype (phys A n P e) :=
  (coe_physFS A n P e ▸ (physFS A n P e).finite_toSet).fintype

private instance : Fintype (ordinary ω A n P e) :=
  ((innerEdges_box_finite (edgeAnchor e) (repairRadius A n : ℝ)).subset
    (show ordinary ω A n P e ⊆ innerEdges (protectedBox A n e) from fun _ h => h.1)).fintype

private instance : Fintype (ExteriorWalkStep A n P e) := by
  classical
  exact Fintype.ofFinite _

abbrev VL (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) :=
  phys A n P e ⊕ (ExteriorWalkStep A n P e ⊕ Unit)

abbrev EL (ω : Environment) (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) :=
  ordinary ω A n P e ⊕ ((ExteriorWalkStep A n P e × Bool) ⊕ Bool)

def pV (k : Fin (P.1+1)) : VL A n P e :=
  .inl ⟨P.2.vertices k,Or.inr ⟨k,rfl⟩⟩

def mV (k : ExteriorWalkStep A n P e) : VL A n P e := .inr (.inl k)
def zV : VL A n P e := .inr (.inr ())

def pE (f : ordinary ω A n P e) : EL ω A n P e := .inl f
def mE (k : ExteriorWalkStep A n P e) (side : Bool) : EL ω A n P e := .inr (.inl (k,side))
def zE (side : Bool) : EL ω A n P e := .inr (.inr side)

def ghostIndex (P : RepairWalk v) (side : Bool) : Fin (P.1+1) :=
  if side then 0 else Fin.last P.1

private def ends (f : Edge) :
    {p : Vertex × Vertex // ∃ h : latticeAdj p.1 p.2, edgeOfAdjacent p.1 p.2 h = f} :=
  Classical.choice (by
    obtain ⟨x,y,h,h'⟩ := f.property
    exact ⟨⟨(x,y),h,Subtype.ext h'.symm⟩⟩)

theorem ends_eq (f : Edge) : f.val = s((ends f).val.1,(ends f).val.2) := by
  obtain ⟨h,E⟩ := (ends f).property
  exact (congrArg Subtype.val E).symm

private def plainEnd (f : ordinary ω A n P e) (side : Bool) : VL A n P e :=
  .inl ⟨if side then (ends f.val).val.2 else (ends f.val).val.1, Or.inl (f.property.1 _ (by
    rw [ends_eq]
    cases side <;> simp) )⟩

def sL : EL ω A n P e → VL A n P e
  | .inl f => plainEnd f false
  | .inr (.inl (k,false)) => pV k.val.castSucc
  | .inr (.inl (k,true)) => mV k
  | .inr (.inr false) => pV (Fin.last P.1)
  | .inr (.inr true) => zV

def dL : EL ω A n P e → VL A n P e
  | .inl f => plainEnd f true
  | .inr (.inl (k,false)) => mV k
  | .inr (.inl (k,true)) => pV k.val.succ
  | .inr (.inr false) => zV
  | .inr (.inr true) => pV 0

def vFin : VL A n P e ≃ Fin (Fintype.card (VL A n P e)) := Fintype.equivFin _
def eFin : EL ω A n P e ≃ Fin (Fintype.card (EL ω A n P e)) := Fintype.equivFin _

def G (ω : Environment) (A : ℝ) (n : ℕ) (P : RepairWalk v) (e : Edge) : FiniteMultigraph where
  vertexCount := Fintype.card (VL A n P e)
  edgeCount := Fintype.card (EL ω A n P e)
  src f := vFin (sL (eFin.symm f))
  dst f := vFin (dL (eFin.symm f))

abbrev gV (x : VL A n P e) : (G ω A n P e).Vertex := vFin x
abbrev gE (f : EL ω A n P e) : (G ω A n P e).Edge := eFin f

@[simp] theorem src_gE (f : EL ω A n P e) :
    (G ω A n P e).src (gE f) = gV (sL f) := by simp [G]
@[simp] theorem dst_gE (f : EL ω A n P e) :
    (G ω A n P e).dst (gE f) = gV (dL f) := by simp [G]

def pointL : VL A n P e → Vertex
  | .inl x => x.val
  | .inr (.inl k) => P.2.vertices k.val.castSucc
  | .inr (.inr _) => P.2.vertices (Fin.last P.1)

def labelL : EL ω A n P e → Option Edge
  | .inl f => some f.val
  | .inr (.inl (k,true)) => some (protectedWalkBond P k.val)
  | _ => none

theorem labelL_endpoint {f : EL ω A n P e} {g : Edge} (hf : labelL f = some g) :
    g.val = s(pointL (sL f),pointL (dL f)) := by
  rcases f with f|⟨⟨k,b⟩|b⟩
  · have he : f.val = g := Option.some.inj hf
    subst g
    exact ends_eq f.val
  · cases b
    · simp [labelL] at hf
    · have h := Option.some.inj hf
      subst g
      rfl
  · cases b <;> simp [labelL] at hf

theorem graph_budget : (G ω A n P e).vertexCount ≤ 2 * P.1 + boxBudgetSize A n + 2 := by
  classical
  have h1 : Fintype.card (phys A n P e) ≤ boxBudgetSize A n + (P.1+1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have eq : (phys A n P e).ncard = (physFS A n P e).card := by rw [← coe_physFS,Set.ncard_coe_finset]
    rw [eq]
    exact (Finset.card_union_le _ _).trans (add_le_add (card_boxFS _ _) (Finset.card_image_le.trans_eq (by simp)))
  have h2 : Fintype.card (ExteriorWalkStep A n P e) ≤ P.1 :=
    (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun k : Fin P.1 =>
      protectedWalkBond P k ∉ innerEdges (protectedBox A n e)))).trans_eq (Fintype.card_fin _)
  change Fintype.card (VL A n P e) ≤ _
  simp only [VL,Fintype.card_sum,Fintype.card_unit]
  omega

end ProtectedBuild
end
end Q23.Repair
