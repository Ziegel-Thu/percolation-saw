import RepairCombedDiskIndexRun

open Set
namespace Q23.Repair

/-- The middle of a finite ordered run, with the first and last vertices
stripped. The two removed vertices record the sides of the contact. -/
def combedIndexContactTrace {m : ℕ} (W : Fin (m+1) → Vertex) : Set Plane :=
  {p | (∃ k : Fin (m+1), 0 < k.val ∧ k.val < m ∧
      p = endpointVertexPoint (W k)) ∨
    (∃ k : Fin m, 0 < k.val ∧ k.val+1 < m ∧
      p ∈ segment ℝ (endpointVertexPoint (W k.castSucc))
        (endpointVertexPoint (W k.succ)))}

theorem combed_walk_indexed_interval {v : Vertex} {n m : ℕ}
    (Q : SAW v n) (D : JordanDisk) (W : Fin (m+1) → Vertex)
    (hm : 2 ≤ m) (f : Fin (m+1) → Fin (n+1)) (hF : Function.Injective f)
    (hf : ∀ k, Q.vertices (f k) = W k)
    (hstep : ∀ k : Fin m, (f k.succ).val = (f k.castSucc).val + 1 ∨
      (f k.succ).val + 1 = (f k.castSucc).val)
    (hside : endpointOppositeSides D (endpointVertexPoint (W 0))
      (endpointVertexPoint (W (Fin.last m))))
    (hsec : combedIndexContactTrace W ⊆ D.boundary) :
    ∃ u w, endpointTrueCrossing D Q u w ∧
      endpointWalkSection Q u w = combedIndexContactTrace W := by
  let g := fun k => ((f k).val : ℤ)
  have hg : Function.Injective g := by
    intro i j h
    apply hF
    apply Fin.ext
    change ((f i).val : ℤ) = ((f j).val : ℤ) at h
    exact_mod_cast h
  have hs (k : Fin m) : g k.succ = g k.castSucc + 1 ∨
      g k.succ = g k.castSucc - 1 := by
    change ((f k.succ).val : ℤ) = ((f k.castSucc).val : ℤ)+1 ∨
      ((f k.succ).val : ℤ) = ((f k.castSucc).val : ℤ)-1
    rcases hstep k with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases combed_exact_index_run g hg hs with hplus | hminus
  · let a := (f 0).val
    have H (k : Fin (m+1)) : (f k).val = a+k.val := by
      have h := hplus k
      change ((f k).val : ℤ) = (a : ℤ) + (k.val : ℤ) at h
      exact_mod_cast h
    have Hlast := H (Fin.last m)
    have hb := (f (Fin.last m)).isLt
    have hp : a+m ≤ n := by simp only [Fin.val_last] at Hlast; omega
    have htrace : endpointWalkSection Q (a+1) (a+m-1) = combedIndexContactTrace W := by
      ext p
      constructor
      · rintro (⟨j,hj₁,hj₂,hp⟩|⟨j,hj₁,hj₂,hp⟩)
        · let k : Fin (m+1) := ⟨j.val-a,by omega⟩
          have he : f k = j := Fin.ext (by rw [H]; dsimp [k]; omega)
          exact Or.inl ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,(hf k ▸ (he.symm ▸ hp))⟩
        · let k : Fin m := ⟨j.val-a,by omega⟩
          have he₁ : f k.castSucc = j.castSucc := Fin.ext (by rw [H]; dsimp [k]; omega)
          have he₂ : f k.succ = j.succ := Fin.ext (by rw [H]; dsimp [k]; omega)
          refine Or.inr ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,?_⟩
          rwa [← hf,← hf,he₁,he₂]
      · rintro (⟨k,hk₁,hk₂,hp⟩|⟨k,hk₁,hk₂,hp⟩)
        · exact Or.inl ⟨f k,by rw [H]; omega,by rw [H]; omega,by rwa [hf]⟩
        · let j : Fin n := ⟨a+k.val,by omega⟩
          have he₁ : f k.castSucc = j.castSucc := Fin.ext (H k.castSucc)
          have he₂ : f k.succ = j.succ := Fin.ext (by rw [H]; dsimp [j]; omega)
          refine Or.inr ⟨j,by dsimp [j]; omega,by dsimp [j]; omega,?_⟩
          rwa [← he₁,← he₂,hf,hf]
    refine ⟨a+1,a+m-1,⟨by omega,by omega,by omega,by rwa [htrace],
      ⟨f 0,f (Fin.last m),rfl,by simp only [Fin.val_last] at Hlast; omega,?_⟩⟩,htrace⟩
    rwa [hf,hf]
  · let a := (f (Fin.last m)).val
    let z := (f 0).val
    have H (k : Fin (m+1)) : (f k).val + k.val = z := by
      have h := hminus k
      change ((f k).val : ℤ) = (z : ℤ) - (k.val : ℤ) at h
      omega
    have Hz : a+m = z := H (Fin.last m)
    have hp : a+m ≤ n := by have := (f 0).isLt; omega
    have htrace : endpointWalkSection Q (a+1) (a+m-1) = combedIndexContactTrace W := by
      ext p
      constructor
      · rintro (⟨j,hj₁,hj₂,hp⟩|⟨j,hj₁,hj₂,hp⟩)
        · let k : Fin (m+1) := ⟨z-j.val,by omega⟩
          have he : f k = j := Fin.ext (by have hh := H k; change (f k).val + (z-j.val) = z at hh; omega)
          exact Or.inl ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,(hf k ▸ (he.symm ▸ hp))⟩
        · let k : Fin m := ⟨z-(j.val+1),by omega⟩
          have he₁ : f k.castSucc = j.succ := Fin.ext (by
            have hh := H k.castSucc; simp [k] at hh ⊢; omega)
          have he₂ : f k.succ = j.castSucc := Fin.ext (by
            have hh := H k.succ; simp [k] at hh ⊢; omega)
          refine Or.inr ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,?_⟩
          rwa [← hf,← hf,he₁,he₂,segment_symm]
      · rintro (⟨k,hk₁,hk₂,hp⟩|⟨k,hk₁,hk₂,hp⟩)
        · exact Or.inl ⟨f k,by have := H k; omega,by have := H k; omega,by rwa [hf]⟩
        · let j : Fin n := ⟨z-(k.val+1),by omega⟩
          have he₁ : f k.castSucc = j.succ := Fin.ext (by
            have hh := H k.castSucc; simp [j] at hh ⊢; omega)
          have he₂ : f k.succ = j.castSucc := Fin.ext (by
            have hh := H k.succ; simp [j] at hh ⊢; omega)
          refine Or.inr ⟨j,by dsimp [j]; omega,by dsimp [j]; omega,?_⟩
          rwa [← he₂,← he₁,hf,hf,segment_symm]
    refine ⟨a+1,a+m-1,⟨by omega,by omega,by omega,by rwa [htrace],
      ⟨f (Fin.last m),f 0,rfl,by omega,?_⟩⟩,htrace⟩
    rw [hf,hf]
    exact hside.elim Or.inr Or.inl

end Q23.Repair
#print axioms Q23.Repair.combed_walk_indexed_interval
