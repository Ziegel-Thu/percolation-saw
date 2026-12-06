import RepairUniformSupplySignedCrossings

open Set
open scoped BigOperators
namespace Q23.Repair

private theorem rail_levelCrossing_at_most_one {s : Vertex} {n : ℕ} (P : SAW s n)
    (j : ℤ) {u v : Fin n}
    (hu : uniformSupply_levelCrossing j (P.vertices u.castSucc) (P.vertices u.succ) ≠ 0)
    (hv : uniformSupply_levelCrossing j (P.vertices v.castSucc) (P.vertices v.succ) ≠ 0)
    (he : (P.vertices u.castSucc).1 = (P.vertices v.castSucc).1) : u = v := by
  obtain ⟨x,hx⟩ := (uniformSupply_levelCrossing_xy (P.adjacent u) j).mp hu
  obtain ⟨y,hy⟩ := (uniformSupply_levelCrossing_xy (P.adjacent v) j).mp hv
  rcases hx with ⟨hua,hub⟩|⟨hua,hub⟩ <;> rcases hy with ⟨hva,hvb⟩|⟨hva,hvb⟩
  all_goals
    have hxy : x = y := by simpa only [hua,hva,Prod.fst] using he
    subst y
  · exact Fin.castSucc_injective _ (P.injective (hua.trans hva.symm))
  · have ha := congrArg Fin.val (P.injective (hua.trans hvb.symm))
    have hb := congrArg Fin.val (P.injective (hub.trans hva.symm))
    simp only [Fin.val_castSucc,Fin.val_succ] at ha hb
    omega
  · have ha := congrArg Fin.val (P.injective (hua.trans hvb.symm))
    have hb := congrArg Fin.val (P.injective (hub.trans hva.symm))
    simp only [Fin.val_castSucc,Fin.val_succ] at ha hb
    omega
  · exact Fin.castSucc_injective _ (P.injective (hua.trans hva.symm))

/-- Signed crossings along a real side path give precisely the ray weight
count on the enclosed lower/upper half-level cut. The ray match and finite
window are the remaining concrete geometric obligations for a lifted square. -/
theorem uniformSupply_faceCenter_inside_from_side_path
    (C : EndpointLatticeCircle) (i j : ℤ) (N : ℕ)
    {s : Vertex} {n : ℕ} (P : SAW s n) (hs : s.2 ≤ j)
    (hf : j < (P.vertices (Fin.last n)).2)
    (hEnd : latticeFaceCenter (i+(N:ℤ)) j ∉ C.disk.openDisk)
    (hWindow : ∀ e : Fin n,
      uniformSupply_levelCrossing j (P.vertices e.castSucc) (P.vertices e.succ) ≠ 0 →
      i < (P.vertices e.castSucc).1 ∧ (P.vertices e.castSucc).1 ≤ i+(N:ℤ))
    (hRay : ∀ k < N, C.crossesCellSide (i+(k:ℤ)+1) j ↔ ∃ e : Fin n,
      (P.vertices e.castSucc).1 = i+(k:ℤ)+1 ∧
      uniformSupply_levelCrossing j (P.vertices e.castSucc) (P.vertices e.succ) ≠ 0) :
    latticeFaceCenter i j ∈ C.disk.openDisk := by
  classical
  let val (e : Fin n) := uniformSupply_levelCrossing j (P.vertices e.castSucc) (P.vertices e.succ)
  let col (e : Fin n) := (P.vertices e.castSucc).1
  let weight (k : ℕ) : ℤ := ∑ e : Fin n, if col e = i+(k:ℤ)+1 then val e else 0
  have hwit (k : ℕ) (e : Fin n) (hc : col e = i+(k:ℤ)+1) (hv : val e ≠ 0) :
      weight k = val e := by
    unfold weight
    rw [Finset.sum_eq_single e]
    · simp [hc]
    · intro f _ hf
      by_cases hh : col f = i+(k:ℤ)+1
      · rw [if_pos hh]
        by_contra hn
        exact hf (rail_levelCrossing_at_most_one P j hn hv (hh.trans hc.symm))
      · simp [hh]
    · simp
  have hzero (k : ℕ) (hk : ¬ ∃ e : Fin n, col e = i+(k:ℤ)+1 ∧ val e ≠ 0) :
      weight k = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : col e = i+(k:ℤ)+1
    · rw [if_pos he]
      by_contra hn
      exact hk ⟨e,he,hn⟩
    · simp [he]
  have hw (k : ℕ) (hk : k < N) :
      weight k = -1 ∨ weight k = 0 ∨ weight k = 1 := by
    by_cases h : ∃ e : Fin n, col e = i+(k:ℤ)+1 ∧ val e ≠ 0
    · obtain ⟨e,he,hn⟩ := h
      rw [hwit k e he hn]
      exact uniformSupply_levelCrossing_values j (P.vertices e.castSucc) (P.vertices e.succ)
    · exact Or.inr (Or.inl (hzero k h))
  have hc (k : ℕ) (hk : k < N) : weight k ≠ 0 ↔ C.crossesCellSide (i+(k:ℤ)+1) j := by
    rw [hRay k hk]
    constructor
    · intro h
      by_contra hn
      exact h (hzero k hn)
    · rintro ⟨e,he,hn⟩
      rwa [hwit k e he hn]
  have hsume (e : Fin n) :
      ∑ k ∈ Finset.range N, (if col e = i+(k:ℤ)+1 then val e else 0) = val e := by
    by_cases hv : val e = 0
    · simp [hv]
    · obtain ⟨hlo,hhi⟩ := hWindow e hv
      change i < col e at hlo
      change col e ≤ i+(N:ℤ) at hhi
      let k := (col e-i-1).toNat
      have he : (k:ℤ) = col e-i-1 := Int.toNat_of_nonneg (by omega)
      have hk : k < N := by omega
      have hm : k ∈ Finset.range N := Finset.mem_range.mpr hk
      rw [Finset.sum_eq_single k]
      · have hx : col e = i+(k:ℤ)+1 := by omega
        simp [hx]
      · intro l _ hl
        have hx : col e ≠ i+(l:ℤ)+1 := by
          intro hh
          exact hl (by omega)
        simp [hx]
      · exact fun hn => (hn hm).elim
  have hsum : ∑ k ∈ Finset.range N, weight k = 1 := by
    change ∑ k ∈ Finset.range N, (∑ e : Fin n,
      if col e = i+(k:ℤ)+1 then val e else 0) = 1
    rw [Finset.sum_comm]
    simp_rw [hsume]
    exact uniformSupply_sum_levelCrossing_eq_one j P hs hf
  exact C.faceCenter_mem_of_odd_ray i j N weight hw hc hEnd (by rw [hsum]; exact ⟨0,by norm_num⟩)

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_faceCenter_inside_from_side_path
