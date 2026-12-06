import RepairFirstHit
import HardInfinite
import RepairDiskCompact

namespace Q23.Repair

/-- The non-planar finite/compact part: an infinite open cluster cannot be
contained in the finite lattice vertices of a compact physical disk. Extract an
actual open finite SAW ending outside, using only the frozen HardInfinite base. -/
theorem exists_open_saw_exits_circle (ω : Environment) (s : Vertex)
    (C : EndpointLatticeCircle) (hInf : inInfiniteCluster ω s) :
    ∃ m : ℕ, ∃ ρ : SAW s m, isOpenWalk ω ρ ∧
      endpointVertexPoint (ρ.vertices (Fin.last m)) ∉ C.disk.closedDisk := by
  classical
  obtain ⟨R, _hR, hbound⟩ := C.disk.closedDisk_isCompact.isBounded.exists_pos_norm_le
  let N : ℕ := ⌈R⌉₊
  let B : Finset Vertex :=
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).product (Finset.Icc (-(N : ℤ)) (N : ℤ))
  have hmem (v : Vertex) (hv : endpointVertexPoint v ∈ C.disk.closedDisk) : v ∈ B := by
    have hn : max |(v.1 : ℝ)| |(v.2 : ℝ)| ≤ R := by
      simpa only [endpointVertexPoint, Prod.norm_def, Real.norm_eq_abs] using hbound _ hv
    have hx : |(v.1 : ℝ)| ≤ (N : ℝ) := (le_max_left _ _).trans (hn.trans (Nat.le_ceil R))
    have hy : |(v.2 : ℝ)| ≤ (N : ℝ) := (le_max_right _ _).trans (hn.trans (Nat.le_ceil R))
    have hx₁ : -(N : ℤ) ≤ v.1 := by exact_mod_cast (abs_le.mp hx).1
    have hx₂ : v.1 ≤ (N : ℤ) := by exact_mod_cast (abs_le.mp hx).2
    have hy₁ : -(N : ℤ) ≤ v.2 := by exact_mod_cast (abs_le.mp hy).1
    have hy₂ : v.2 ≤ (N : ℤ) := by exact_mod_cast (abs_le.mp hy).2
    simp only [B, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  obtain ⟨γ, hopen⟩ := Q23.exists_open_saw_of_infinite ω s B.card hInf
  have hex : ∃ i : Fin (B.card + 1), γ.vertices i ∉ B := by
    by_contra hnot
    push Not at hnot
    let f : Fin (B.card + 1) → B := fun i => ⟨γ.vertices i, hnot i⟩
    have hf : Function.Injective f := by
      intro i j hij
      exact γ.injective (congrArg Subtype.val hij)
    have hh := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin, Fintype.card_coe] at hh
    omega
  obtain ⟨i, hi⟩ := hex
  have hle : i.val ≤ B.card := Nat.le_of_lt_succ i.isLt
  have hend : (sawPrefix γ hle).vertices (Fin.last i.val) = γ.vertices i := by
    apply congrArg γ.vertices
    apply Fin.ext
    rfl
  refine ⟨i.val, sawPrefix γ hle, sawPrefix_open ω γ hle hopen, ?_⟩
  intro hin
  rw [hend] at hin
  exact hi (hmem _ hin)

/-- §4.2: an infinite root strictly inside a finite physical circle has an
actual open first-hit connection. HardInfinite supplies long open SAWs only;
planar first-hit and lattice-circle incidence are still proved here. -/
theorem root_connection_from_infinite (ω : Environment) (s : Vertex)
    (C : EndpointLatticeCircle) (hInf : inInfiniteCluster ω s)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk) : endpointOpenRootConnection ω s C.disk := by
  obtain ⟨m, ρ, hopen, hout⟩ := exists_open_saw_exits_circle ω s C hInf
  exact open_path_first_hit_circle ω s m ρ C hopen hs hout

end Q23.Repair

#print axioms Q23.Repair.exists_open_saw_exits_circle
#print axioms Q23.Repair.root_connection_from_infinite
