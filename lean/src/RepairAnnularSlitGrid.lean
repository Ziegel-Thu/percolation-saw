import RepairCycleCutIndex
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace Q23.Repair.AnnularSlit

/-- Rows run from outside to inside. After normalizing the first root to
column zero and choosing the forward middle arc, these are exactly the
surviving vertices after removing the actual three-piece pin. -/
def survives {m s : ℕ} (h k : ℕ) (v : Fin m × Fin s) : Prop :=
  if v.1.val < h then 0 < v.2.val
  else if v.1.val = h then k < v.2.val
  else v.2.val ≠ k

/-- The genuine slit unfolding on a vertex of the original cylinder. -/
def unfoldPoint {m s : ℕ} (h k : ℕ) (v : Fin m × Fin s) : ℕ × ℕ :=
  (v.1.val, if h < v.1.val ∧ v.2.val ≤ k then v.2.val+s else v.2.val)

/-- The canonical cylinder has only unit vertical edges and cyclic nearest
neighbours in each row (there are no arbitrary ambient chords). -/
def cylinderAdjacent {m s : ℕ} (u v : Fin m × Fin s) : Prop :=
  (u.1 = v.1 ∧
    (v.2.val = (u.2.val+1)%s ∨ u.2.val = (v.2.val+1)%s)) ∨
  (u.2 = v.2 ∧ (v.1.val = u.1.val+1 ∨ u.1.val = v.1.val+1))

/-- Axis-aligned unit edges in the ordinary plane lattice. -/
def planeAdjacent (u v : ℕ × ℕ) : Prop :=
  (u.1 = v.1 ∧ (v.2 = u.2+1 ∨ u.2 = v.2+1)) ∨
  (u.2 = v.2 ∧ (v.1 = u.1+1 ∨ u.1 = v.1+1))

theorem unfoldPoint_mod {m s : ℕ} (h k : ℕ) (v : Fin m × Fin s) :
    (unfoldPoint h k v).2 % s = v.2.val := by
  unfold unfoldPoint
  split
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt v.2.isLt]
  · exact Nat.mod_eq_of_lt v.2.isLt

theorem unfoldPoint_injective {m s : ℕ} (h k : ℕ) :
    Function.Injective (unfoldPoint (m := m) (s := s) h k) := by
  intro u v e
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst e)
  · apply Fin.ext
    simpa only [unfoldPoint_mod] using congrArg (fun p : ℕ × ℕ => p.2 % s) e

private theorem survives_before {m s : ℕ} {h k : ℕ} {v : Fin m × Fin s}
    (hs : survives h k v) (hr : v.1.val < h) : 0 < v.2.val := by
  simpa [survives,hr] using hs

private theorem survives_middle {m s : ℕ} {h k : ℕ} {v : Fin m × Fin s}
    (hs : survives h k v) (hr : v.1.val = h) : k < v.2.val := by
  simpa [survives,hr] using hs

private theorem survives_after {m s : ℕ} {h k : ℕ} {v : Fin m × Fin s}
    (hs : survives h k v) (hr : h < v.1.val) : v.2.val ≠ k := by
  simpa [survives,show ¬ v.1.val < h by omega,show v.1.val ≠ h by omega] using hs

private theorem unfold_horizontal {m s : ℕ} {h k : ℕ} {u v : Fin m × Fin s}
    (hk : k < s) (hu : survives h k u) (hv : survives h k v)
    (hr : u.1 = v.1) (hc : v.2.val = (u.2.val+1)%s) :
    (unfoldPoint h k v).2 = (unfoldPoint h k u).2 + 1 := by
  have hre := congrArg Fin.val hr
  have huL := u.2.isLt
  have hvL := v.2.isLt
  by_cases he : u.2.val+1 < s
  · have hc' : v.2.val = u.2.val+1 := hc.trans (Nat.mod_eq_of_lt he)
    by_cases hb : h < u.1.val
    · have hb' : h < v.1.val := by omega
      have hu' := survives_after hu hb
      have hv' := survives_after hv hb'
      by_cases ht : u.2.val ≤ k
      · have ht' : v.2.val ≤ k := by omega
        change (if h < v.1.val ∧ v.2.val ≤ k then v.2.val+s else v.2.val) =
          (if h < u.1.val ∧ u.2.val ≤ k then u.2.val+s else u.2.val)+1
        rw [if_pos ⟨hb',ht'⟩,if_pos ⟨hb,ht⟩]
        omega
      · have ht' : ¬ v.2.val ≤ k := by omega
        change (if h < v.1.val ∧ v.2.val ≤ k then v.2.val+s else v.2.val) =
          (if h < u.1.val ∧ u.2.val ≤ k then u.2.val+s else u.2.val)+1
        rw [if_neg (fun h => ht' h.2),if_neg (fun h => ht h.2)]
        exact hc'
    · have hb' : ¬ h < v.1.val := by omega
      simp [unfoldPoint,hb,hb',hc']
  · have huLast : u.2.val+1 = s := by omega
    have hvZero : v.2.val = 0 := by rw [hc,huLast,Nat.mod_self]
    have hh : h < v.1.val := by
      by_contra! hno
      rcases lt_or_eq_of_le hno with ht | ht
      · have hnonzero := survives_before hv ht
        omega
      · have hnonzero := survives_middle hv ht
        omega
    have hu' : h < u.1.val := by omega
    have hne := survives_after hu hu'
    have hneq : ¬ u.2.val ≤ k := by omega
    simp [unfoldPoint,hh,hu',hvZero,hneq,huLast]

private theorem unfold_vertical {m s : ℕ} {h k : ℕ} {u v : Fin m × Fin s}
    (hu : survives h k u) (_hv : survives h k v)
    (hc : u.2 = v.2) (hr : v.1.val = u.1.val+1) :
    (unfoldPoint h k u).2 = (unfoldPoint h k v).2 := by
  have hce := congrArg Fin.val hc
  by_cases hb : h < u.1.val
  · have hb' : h < v.1.val := by omega
    simp [unfoldPoint,hb,hb',hce]
  · by_cases hb' : h < v.1.val
    · have hEq : u.1.val = h := by omega
      have hh := survives_middle hu hEq
      have hn : ¬ v.2.val ≤ k := by omega
      simp [unfoldPoint,hb,hb',hn,hce]
    · simp [unfoldPoint,hb,hb',hce]

/-- Exact induced graph after slitting: original surviving edges correspond
bijectively to unit axis-aligned grid edges between the unfolded vertices.
In particular the slit cannot create a fake adjacency across its cut. -/
theorem unfold_adj_iff {m s : ℕ} {h k : ℕ} (hk : k < s) {u v : Fin m × Fin s}
    (hu : survives h k u) (hv : survives h k v) :
    cylinderAdjacent u v ↔ planeAdjacent (unfoldPoint h k u) (unfoldPoint h k v) := by
  constructor
  · rintro (⟨hr,hc | hc⟩ | ⟨hc,hr | hr⟩)
    · exact Or.inl ⟨congrArg Fin.val hr,Or.inl (unfold_horizontal hk hu hv hr hc)⟩
    · exact Or.inl ⟨congrArg Fin.val hr,Or.inr (unfold_horizontal hk hv hu hr.symm hc)⟩
    · exact Or.inr ⟨unfold_vertical hu hv hc hr,Or.inl hr⟩
    · exact Or.inr ⟨(unfold_vertical hv hu hc.symm hr).symm,Or.inr hr⟩
  · rintro (⟨hr,hc | hc⟩ | ⟨hc,hr⟩)
    · have he := congrArg (· % s) hc
      rw [unfoldPoint_mod,← Nat.mod_add_mod,unfoldPoint_mod] at he
      exact Or.inl ⟨Fin.ext hr,Or.inl he⟩
    · have he := congrArg (· % s) hc
      rw [unfoldPoint_mod,← Nat.mod_add_mod,unfoldPoint_mod] at he
      exact Or.inl ⟨Fin.ext hr,Or.inr he⟩
    · have he := congrArg (· % s) hc
      rw [unfoldPoint_mod,unfoldPoint_mod] at he
      exact Or.inr ⟨Fin.ext he,hr⟩

/-- Above the horizontal slit, the ordinary linear order is the original
cyclic rank read after the first pinned track. -/
theorem unfold_outer_rank {m s : ℕ} {h k : ℕ} (u : Fin m × Fin s)
    (hu : u.1.val < h) :
    (unfoldPoint h k u).2 = u.2.val := by
  simp [unfoldPoint,show ¬ h < u.1.val by omega]

/-- Below the horizontal slit, the same linear coordinate is its literal
cyclic distance past the second pinned track, plus the slit offset. -/
theorem unfold_inner_rank {m s : ℕ} {h : ℕ} (k : Fin s) (u : Fin m × Fin s)
    (hu : h < u.1.val) (hcut : u.2 ≠ k) :
    (unfoldPoint h k.val u).2 = k.val + cycleForwardDistance s k u.2 := by
  have hk := k.isLt
  have hx := u.2.isLt
  have hneq : u.2.val ≠ k.val := fun h => hcut (Fin.ext h)
  by_cases h : u.2.val ≤ k.val
  · have ht : u.2.val+s-k.val < s := by omega
    simp only [unfoldPoint,hu,h,and_self,if_true,cycleForwardDistance,Nat.mod_eq_of_lt ht]
    omega
  · have ht : u.2.val-k.val < s := by omega
    have he : u.2.val+s-k.val = (u.2.val-k.val)+s := by omega
    simp only [unfoldPoint,hu,h,and_false,if_false,cycleForwardDistance,he,Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
    omega

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.unfoldPoint_injective
#print axioms Q23.Repair.AnnularSlit.unfold_adj_iff
#print axioms Q23.Repair.AnnularSlit.unfold_outer_rank
#print axioms Q23.Repair.AnnularSlit.unfold_inner_rank
