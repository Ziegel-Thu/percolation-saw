import RepairCombingCutFrontierParity

open Set
namespace Q23.Repair

local instance (G : FiniteMultigraph) : DecidableEq G.Vertex := inferInstanceAs (DecidableEq (Fin G.vertexCount))

noncomputable def frontierDegreeParity {G : FiniteMultigraph} (E : Finset G.Edge)
    (v : G.Vertex) : ZMod 2 := by
  exact ∑ e ∈ E, ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0))

/-- Parity form of the handshaking argument for an arbitrary actual edge
frontier. If each incidence degree is even, every vertex cut is crossed
by an even number of the original frontier edges. Loops count twice. -/
theorem evenFrontier_crossing_parity_of_incidence {V E : Type*}
    [Fintype V] [DecidableEq V] (edge : Finset E) (src dst : E → V)
    (side : V → Bool)
    (hE : ∀ v, (∑ e ∈ edge, ((if src e = v then (1 : ZMod 2) else 0) +
      (if dst e = v then 1 else 0))) = 0) :
    Even ((edge.filter (fun e => side (src e) ≠ side (dst e))).card) := by
  let b (v : V) : ZMod 2 := if side v then 1 else 0
  let inc (v : V) (e : E) : ZMod 2 :=
    (if src e = v then 1 else 0) + (if dst e = v then 1 else 0)
  have hv (v : V) : (∑ e ∈ edge, inc v e) = 0 := hE v
  have htotal : (∑ v : V, ∑ e ∈ edge, b v * inc v e) = 0 := by
    simp only [← Finset.mul_sum,hv,mul_zero,Finset.sum_const_zero]
  have hs (e : E) : (∑ v : V, b v * inc v e) = b (src e)+b (dst e) := by
    simp only [inc,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq,Finset.sum_ite_eq]
    simp only [Finset.mem_univ,if_true]
  rw [Finset.sum_comm] at htotal
  simp only [hs] at htotal
  have hterm (e : E) : (if side (src e) ≠ side (dst e) then (1 : ZMod 2) else 0) =
      b (src e)+b (dst e) := by
    cases h₁ : side (src e) <;> cases h₂ : side (dst e) <;> simp [b,h₁,h₂] <;> decide
  have htotal' : (∑ e ∈ edge, if side (src e) ≠ side (dst e) then (1 : ZMod 2) else 0) = 0 := by
    simp only [hterm]
    exact htotal
  have hcast : (((edge.filter (fun e => side (src e) ≠ side (dst e))).card : ℕ) : ZMod 2) = 0 := by
    simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_one,mul_one] using htotal'
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hcast)

theorem evenFrontier_crossing_parity {G : FiniteMultigraph} (E : Finset G.Edge)
    (side : G.Vertex → Bool) (hE : ∀ v, frontierDegreeParity E v = 0) :
    Even ((E.filter (fun e => side (G.src e) ≠ side (G.dst e))).card) := by
  letI : Fintype G.Vertex := inferInstanceAs (Fintype (Fin G.vertexCount))
  exact evenFrontier_crossing_parity_of_incidence E G.src G.dst side hE

end Q23.Repair
#print axioms Q23.Repair.evenFrontier_crossing_parity
