import RepairAnnularRotationCentralizer
import RepairAnnularSignedFiniteOrder

namespace Q23.Repair.AnnularSlit

private theorem dist_piece' {s : ℕ} (a b : Fin s) :
    cycleForwardDistance s a b = if a.val ≤ b.val then b.val-a.val else b.val+s-a.val := by
  unfold cycleForwardDistance
  have ha := a.isLt
  have hb := b.isLt
  split
  · rename_i h
    rw [show b.val+s-a.val = b.val-a.val+s by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

theorem fin_sort_embedding {r w : ℕ} (x : Fin r ↪ Fin w) :
    ∃ k : Fin r ≃ Fin r, StrictMono (fun i => x (k i)) := by
  let k := Tuple.sort (fun i => x i)
  have hm := Tuple.monotone_sort (fun i => x i)
  refine ⟨k,fun i j hij => lt_of_le_of_ne (hm hij.le) ?_⟩
  exact fun h => hij.ne (k.injective (x.injective h))

/-- Rotating the domain of a truly increasing list keeps it strictly
cyclically sorted, including the wrap through zero. -/
theorem fin_rotation_cyclic_sorted {m w : ℕ} (x : Fin (m+1) → Fin w)
    (hx : StrictMono x) (δ : Fin (m+1)) :
    StrictMono (fun i : Fin m =>
      cycleForwardDistance w (x δ) (x (i.succ + δ))) := by
  intro i j hij
  have hd := δ.isLt
  have hI := i.isLt
  have hJ := j.isLt
  have hij' : i.val < j.val := hij
  let u := i.succ + δ
  let v := j.succ + δ
  have hU : u.val = (i.val+1+δ.val) % (m+1) := Fin.val_add ..
  have hV : v.val = (j.val+1+δ.val) % (m+1) := Fin.val_add ..
  change cycleForwardDistance w (x δ) (x u) < cycleForwardDistance w (x δ) (x v)
  rw [dist_piece',dist_piece']
  by_cases hu : i.val+1+δ.val < m+1
  · rw [Nat.mod_eq_of_lt hu] at hU
    have hδu : δ < u := by change δ.val < u.val; omega
    have xδu := hx hδu
    rw [if_pos (show (x δ).val ≤ (x u).val from xδu.le)]
    by_cases hv : j.val+1+δ.val < m+1
    · rw [Nat.mod_eq_of_lt hv] at hV
      have hδv : δ < v := by change δ.val < v.val; omega
      have huv : u < v := by change u.val < v.val; omega
      have xuv := hx huv
      rw [if_pos (show (x δ).val ≤ (x v).val from (hx hδv).le)]
      change (x u).val < (x v).val at xuv
      have hδu' : (x δ).val ≤ (x u).val := xδu.le
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ j.val+1+δ.val),Nat.mod_eq_of_lt (by omega)] at hV
      have hvδ : v < δ := by change v.val < δ.val; omega
      rw [if_neg (show ¬ (x δ).val ≤ (x v).val from not_le_of_gt (show (x v).val < (x δ).val from hx hvδ))]
      have hh := (x u).isLt
      have hh' : (x δ).val ≤ (x u).val := xδu.le
      omega
  · rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ i.val+1+δ.val),Nat.mod_eq_of_lt (by omega)] at hU
    rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ j.val+1+δ.val),Nat.mod_eq_of_lt (by omega)] at hV
    have huδ : u < δ := by change u.val < δ.val; omega
    have hvδ : v < δ := by change v.val < δ.val; omega
    have huv : u < v := by change u.val < v.val; omega
    have xuv : (x u).val < (x v).val := hx huv
    have hδ := (x δ).isLt
    rw [if_neg (show ¬ (x δ).val ≤ (x u).val from not_le_of_gt (show (x u).val < (x δ).val from hx huδ)),
      if_neg (show ¬ (x δ).val ≤ (x v).val from not_le_of_gt (show (x v).val < (x δ).val from hx hvδ))]
    omega

end Q23.Repair.AnnularSlit
#print axioms Q23.Repair.AnnularSlit.fin_rotation_cyclic_sorted
