import RepairUniformSupplyRailGluing
import RepairCircleRayParity

open Set
open scoped BigOperators
namespace Q23.Repair

/-- A path step contributes its signed change of side across the horizontal
line at half-integer height. -/
def uniformSupply_heightIndicator (j : ℤ) (u : Vertex) : ℤ :=
  if j < u.2 then 1 else 0

def uniformSupply_levelCrossing (j : ℤ) (u v : Vertex) : ℤ :=
  uniformSupply_heightIndicator j v - uniformSupply_heightIndicator j u

theorem uniformSupply_levelCrossing_values (j : ℤ) (u v : Vertex) :
    uniformSupply_levelCrossing j u v = -1 ∨
    uniformSupply_levelCrossing j u v = 0 ∨
    uniformSupply_levelCrossing j u v = 1 := by
  unfold uniformSupply_levelCrossing uniformSupply_heightIndicator
  split_ifs <;> decide

/-- For unit bonds, the sign is nonzero precisely at a genuine vertical
crossing of the point-face ray. -/
theorem uniformSupply_levelCrossing_xy {u v : Vertex} (h : latticeAdj u v) (j : ℤ) :
    uniformSupply_levelCrossing j u v ≠ 0 ↔
      ∃ x : ℤ, (u = (x,j) ∧ v = (x,j+1)) ∨ (u = (x,j+1) ∧ v = (x,j)) := by
  constructor
  · intro hn
    have h' := h
    unfold latticeAdj at h'
    have h₁ : Int.natAbs (u.1-v.1) ≤ 1 := by omega
    have h₂ : Int.natAbs (u.2-v.2) ≤ 1 := by omega
    have hz₁ : |u.1-v.1| ≤ 1 := by
      have hq : (Int.natAbs (u.1-v.1) : ℤ) ≤ 1 := by exact_mod_cast h₁
      simpa only [Int.natCast_natAbs] using hq
    have hz₂ : |u.2-v.2| ≤ 1 := by
      have hq : (Int.natAbs (u.2-v.2) : ℤ) ≤ 1 := by exact_mod_cast h₂
      simpa only [Int.natCast_natAbs] using hq
    have hv := abs_le.mp hz₂
    have hne : u.2 ≠ v.2 := by
      intro he
      simp [uniformSupply_levelCrossing,uniformSupply_heightIndicator,he] at hn
    have hxy : u.1 = v.1 := by
      have hs : Int.natAbs (u.1-v.1) = 0 ∨ Int.natAbs (u.2-v.2) = 0 := by omega
      simpa only [Int.natAbs_eq_zero,sub_eq_zero, hne, or_false] using hs
    unfold uniformSupply_levelCrossing uniformSupply_heightIndicator at hn
    split_ifs at hn with ha hb
    all_goals try contradiction
    · exact ⟨u.1,Or.inl ⟨Prod.ext rfl (by omega),Prod.ext hxy.symm (by omega)⟩⟩
    · exact ⟨u.1,Or.inr ⟨Prod.ext rfl (by omega),Prod.ext hxy.symm (by omega)⟩⟩
  · rintro ⟨x,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;>
      have hj : j < j+1 := by omega
    all_goals simp [uniformSupply_levelCrossing,uniformSupply_heightIndicator,hj]

/-- Vertical rise of one real east-side segment counts signed half-level
crossings by telescoping, without monotonicity of the lifted path. -/
theorem uniformSupply_sum_levelCrossing (j : ℤ) {n : ℕ} (v : Fin (n+1) → Vertex) :
    ∑ i : Fin n, uniformSupply_levelCrossing j (v i.castSucc) (v i.succ) =
      uniformSupply_heightIndicator j (v (Fin.last n)) -
        uniformSupply_heightIndicator j (v 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    let v' (i : Fin (n+1)) : Vertex := v i.castSucc
    have hh := ih v'
    have he : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
    have h₁ (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    have h₂ : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
    simp only [v', ← h₁, Fin.castSucc_zero] at hh
    rw [hh]
    simp only [uniformSupply_levelCrossing, h₂]
    abel

theorem uniformSupply_sum_levelCrossing_eq_one (j : ℤ) {s : Vertex} {n : ℕ} (P : SAW s n)
    (hs : s.2 ≤ j) (hf : j < (P.vertices (Fin.last n)).2) :
    ∑ i : Fin n, uniformSupply_levelCrossing j (P.vertices i.castSucc) (P.vertices i.succ) = 1 := by
  rw [uniformSupply_sum_levelCrossing, P.start]
  simp [uniformSupply_heightIndicator,hf,not_lt_of_ge hs]

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_levelCrossing_xy
#print axioms Q23.Repair.uniformSupply_sum_levelCrossing_eq_one
