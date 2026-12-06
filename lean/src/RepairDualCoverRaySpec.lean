import RepairDualityCore

open Set
namespace Q23.RepairPercolation

/-- false encodes a horizontal dual edge, true a vertical dual edge,
with its left or lower dual vertex in integer plaquette labels. -/
abbrev CoverDualBond := Bool × Vertex

def coverDualSrc (e : CoverDualBond) : Vertex := e.2

def coverDualDst (e : CoverDualBond) : Vertex :=
  if e.1 then (e.2.1,e.2.2+1) else (e.2.1+1,e.2.2)

def coverPrimalSrc (e : CoverDualBond) : Vertex :=
  if e.1 then (e.2.1,e.2.2+1) else (e.2.1+1,e.2.2)

def coverPrimalDst (e : CoverDualBond) : Vertex := (e.2.1+1,e.2.2+1)

def coverFrontier (S : Finset Vertex) (e : CoverDualBond) : Prop :=
  ¬ (coverPrimalSrc e ∈ S ↔ coverPrimalDst e ∈ S)

def coverBondAdj (E : Finset CoverDualBond) (x y : Vertex) : Prop :=
  ∃ e ∈ E, (coverDualSrc e = x ∧ coverDualDst e = y) ∨
    (coverDualSrc e = y ∧ coverDualDst e = x)

def CoverContainsBox (S : Finset Vertex) (L : ℕ) : Prop :=
  ∀ v : Vertex, v ∈ box (0,0) (L : ℝ) → v ∈ S

def CoverBoundaryInventory : Prop :=
  ∀ (S : Finset Vertex) (L : ℕ), CoverContainsBox S L →
    ∃ E : Finset CoverDualBond,
      (∀ e, e ∈ E ↔ coverFrontier S e) ∧
      (∀ (side : Vertex → Bool),
        Even ((E.filter fun e => side (coverDualSrc e) ≠ side (coverDualDst e)).card)) ∧
      (Odd ((E.filter fun e => e.1 = true ∧ e.2.2 = -1 ∧ 0 ≤ e.2.1).card)) ∧
      (∀ k : ℤ, (true,(k,-1)) ∈ E →
        (L : ℤ) ≤ k ∨ k < -(L : ℤ))

def CoverBoundaryBothRays : Prop :=
  ∀ (E : Finset CoverDualBond),
    (∀ (side : Vertex → Bool),
      Even ((E.filter fun e => side (coverDualSrc e) ≠ side (coverDualDst e)).card)) →
    (Odd ((E.filter fun e => e.1 = true ∧ e.2.2 = -1 ∧ 0 ≤ e.2.1).card)) →
    ∃ k l : ℤ, 0 ≤ k ∧ l < 0 ∧ (true,(k,-1)) ∈ E ∧ (true,(l,-1)) ∈ E ∧
      Relation.ReflTransGen (coverBondAdj E) (k,0) (l,0)

def CoverBoundaryWalkAdapter : Prop :=
  ∀ (S : Finset Vertex) (E : Finset CoverDualBond) (ω : Environment) (L : ℕ),
    (∀ x ∈ S, ∀ y, openAdj ω x y → y ∈ S) →
    (∀ e ∈ E, coverFrontier S e) →
    ∀ k l : ℤ, (L : ℤ) ≤ k → l < -(L : ℤ) →
      Relation.ReflTransGen (coverBondAdj E) (k,0) (l,0) → ω ∈ DualObstruction L

/-- Compose the three contour leaves to the exact original statement. -/
theorem dual_obstruction_of_finite_cover_from_ray_parity
    (inventory : CoverBoundaryInventory) (both : CoverBoundaryBothRays)
    (walk : CoverBoundaryWalkAdapter) (ω : Environment) (L : ℕ) (_hL : 1 ≤ L)
    (hcover : FiniteOpenCover ω L) : ω ∈ DualObstruction L := by
  obtain ⟨S,hs,hclosed⟩ := hcover
  obtain ⟨E,hE,heven,hodd,hwidth⟩ := inventory S L hs
  obtain ⟨k,l,hk,hl,hek,hel,hlink⟩ := both E heven hodd
  have hk' : (L : ℤ) ≤ k := (hwidth k hek).resolve_right (by omega)
  have hl' : l < -(L : ℤ) := (hwidth l hel).resolve_left (by omega)
  exact walk S E ω L hclosed (fun e he => (hE e).mp he) k l hk' hl' hlink

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.dual_obstruction_of_finite_cover_from_ray_parity
