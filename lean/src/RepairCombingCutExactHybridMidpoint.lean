import RepairCombingCutHybridOddCycle

open Set Schoenflies
namespace Q23.Repair

/-- Choosing a midpoint in the first genuine segment of an original
polyline produces two registered half-edge polylines for the hybrid
graph. They cover exactly the same curve and preserve every ray tag,
including when the height of the mark equals the midpoint's height. -/
theorem split_old_polyline_for_hybrid {p q z c : Schoenflies.Plane} {L : List Piece}
    (hc : c ∈ openSegment ℝ p q) (hChain : IsChainFrom ((p,q)::L) p z) :
    IsChainFrom [(p,c)] p c ∧ IsChainFrom ((c,q)::L) c z ∧
      cover ([(p,c)] ++ (c,q)::L) = cover ((p,q)::L) ∧
      ∀ dir m o : Schoenflies.Plane, hgt dir p ≠ hgt dir q →
        (parity dir [(p,c)] m + parity dir [(p,c)] o) +
          (parity dir ((c,q)::L) m + parity dir ((c,q)::L) o) =
          parity dir ((p,q)::L) m + parity dir ((p,q)::L) o := by
  classical
  have hcut : splitAt c (p,q) = [(p,c),(c,q)] := by
    unfold splitAt
    exact dif_pos hc
  have eq : [(p,c)] ++ (c,q)::L = splitAt c (p,q) ++ L := by rw [hcut]; rfl
  have hcov := splitAt_cover c (p,q)
  have hParity (dir w : Schoenflies.Plane) (h : hgt dir p ≠ hgt dir q) :
      parity dir (splitAt c (p,q)) w = parity dir [(p,q)] w := by
    rw [parity_eq_crossings,parity_eq_crossings]
    exact congrArg (fun n : ℕ => (n:ZMod 2)) (crossings_splitAt h c w)
  refine ⟨by intro f; simp,?_,?_,?_⟩
  · intro f
    have a := hChain f
    simp only [List.map_cons,List.sum_cons] at a ⊢
    linear_combination a
  · rw [eq,cover_append,hcov,cover_cons]
  · intro dir m o h
    have hM := hParity dir m h
    have hO := hParity dir o h
    rw [hcut,show [(p,c),(c,q)] = [(p,c)] ++ [(c,q)] from rfl,parity_append] at hM hO
    simp only [parity_append,show (c,q)::L = [(c,q)] ++ L from rfl,
      show (p,q)::L = [(p,q)] ++ L from rfl]
    linear_combination hM + hO

end Q23.Repair
#print axioms Q23.Repair.split_old_polyline_for_hybrid
