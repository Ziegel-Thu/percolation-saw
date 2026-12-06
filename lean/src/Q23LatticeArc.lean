import Q23SchoenfliesDisk
import Schoenflies.Concatenate
import Schoenflies.Polygonal
import RepairLatticeSegments

open Set
namespace Q23.External

open Q23.Repair

local notation "E" => Schoenflies.Plane
private noncomputable abbrev pt (v : Vertex) : E :=
  planeHomeomorph.symm (endpointVertexPoint v)

private theorem pt_coords (v : Vertex) :
    pt v 0 = (v.1:ℝ) ∧ pt v 1 = (v.2:ℝ) := by
  constructor
  · change (planeHomeomorph (pt v)).1 = (v.1:ℝ)
    rw [Homeomorph.apply_symm_apply]
    rfl
  · change (planeHomeomorph (pt v)).2 = (v.2:ℝ)
    rw [Homeomorph.apply_symm_apply]
    rfl

private theorem pt_injective : Function.Injective pt := by
  intro a b h
  have h' := planeHomeomorph.symm.injective h
  have h₀ : (a.1:ℝ) = (b.1:ℝ) := congrArg Prod.fst h'
  have h₁ : (a.2:ℝ) = (b.2:ℝ) := congrArg Prod.snd h'
  exact Prod.ext (by exact_mod_cast h₀) (by exact_mod_cast h₁)

private theorem segment_coord (a b : Vertex) (z : E) :
    z ∈ segment ℝ (pt a) (pt b) ↔
      planeHomeomorph z ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b) := by
  constructor
  · intro h
    obtain ⟨s,t,hs,ht,hst,h⟩ := h
    refine ⟨s,t,hs,ht,hst,Prod.ext ?_ ?_⟩
    · change s*(a.1:ℝ)+t*(b.1:ℝ) = z 0
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,(pt_coords a).1,(pt_coords b).1]
        using congrArg (fun x : E => x 0) h
    · change s*(a.2:ℝ)+t*(b.2:ℝ) = z 1
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,(pt_coords a).2,(pt_coords b).2]
        using congrArg (fun x : E => x 1) h
  · intro h
    obtain ⟨s,t,hs,ht,hst,h⟩ := h
    refine ⟨s,t,hs,ht,hst,?_⟩
    ext i
    fin_cases i
    · have he := congrArg Prod.fst h
      change s*(a.1:ℝ)+t*(b.1:ℝ) = z 0 at he
      change (s • pt a + t • pt b) 0 = z 0
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,(pt_coords a).1,(pt_coords b).1]
        using he
    · have he := congrArg Prod.snd h
      change s*(a.2:ℝ)+t*(b.2:ℝ) = z 1 at he
      change (s • pt a + t • pt b) 1 = z 1
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,(pt_coords a).2,(pt_coords b).2]
        using he

private theorem adj_symm' {a b : Vertex} (h : latticeAdj a b) : latticeAdj b a := by
  simpa only [latticeAdj, ← neg_sub a.1 b.1, ← neg_sub a.2 b.2, Int.natAbs_neg] using h

private theorem adj_neq {a b : Vertex} (h : latticeAdj a b) : a ≠ b := by
  rintro rfl
  simp [latticeAdj] at h

private theorem adj_four_aux (x y : Vertex) (h : latticeAdj x y) :
    y = (x.1 + 1, x.2) ∨ y = (x.1 - 1, x.2) ∨
    y = (x.1, x.2 + 1) ∨ y = (x.1, x.2 - 1) := by
  have h₁n : Int.natAbs (x.1 - y.1) ≤ 1 := by unfold latticeAdj at h; omega
  have h₂n : Int.natAbs (x.2 - y.2) ≤ 1 := by unfold latticeAdj at h; omega
  have h₁ : |x.1 - y.1| ≤ (1 : ℤ) := by
    have hc : (Int.natAbs (x.1 - y.1) : ℤ) ≤ 1 := by exact_mod_cast h₁n
    simpa only [Int.natCast_natAbs] using hc
  have h₂ : |x.2 - y.2| ≤ (1 : ℤ) := by
    have hc : (Int.natAbs (x.2 - y.2) : ℤ) ≤ 1 := by exact_mod_cast h₂n
    simpa only [Int.natCast_natAbs] using hc
  have h₁b := abs_le.mp h₁
  have h₂b := abs_le.mp h₂
  have hz : x.1 = y.1 ∨ x.2 = y.2 := by
    have hz' : Int.natAbs (x.1 - y.1) = 0 ∨ Int.natAbs (x.2 - y.2) = 0 := by
      unfold latticeAdj at h
      omega
    simpa only [Int.natAbs_eq_zero, sub_eq_zero] using hz'
  have hne : x ≠ y := by
    intro he
    subst y
    norm_num [latticeAdj] at h
  have hne' : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra hc
    push_neg at hc
    exact hne (Prod.ext hc.1 hc.2)
  rcases hz with hx | hy
  · by_cases hp : x.2 < y.2
    · right; right; left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
    · right; right; right; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
  · by_cases hp : x.1 < y.1
    · left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
    · right; left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega


private theorem common_start_only (a b c : Vertex) (z : E)
    (hab : latticeAdj a b) (hac : latticeAdj a c) (hbc : b ≠ c)
    (hb : z ∈ segment ℝ (pt a) (pt b)) (hc : z ∈ segment ℝ (pt a) (pt c)) :
    z = pt a := by
  obtain ⟨s,t,hs,ht,hst,hb⟩ := hb
  obtain ⟨u,v,hu,hv,huv,hc⟩ := hc
  have h₀ {p q : Vertex} {s t : ℝ} (he : s • pt p + t • pt q = z) (hs : s+t=1) :
      z 0 - (p.1:ℝ) = t*((q.1:ℝ)-(p.1:ℝ)) := by
    have hh := congrArg (fun x : E => x 0) he
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,(pt_coords p).1,(pt_coords q).1] at hh
    rw [show s = 1-t by linarith] at hh
    linarith only [hh]
  have h₁ {p q : Vertex} {s t : ℝ} (he : s • pt p + t • pt q = z) (hs : s+t=1) :
      z 1 - (p.2:ℝ) = t*((q.2:ℝ)-(p.2:ℝ)) := by
    have hh := congrArg (fun x : E => x 1) he
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,(pt_coords p).2,(pt_coords q).2] at hh
    rw [show s = 1-t by linarith] at hh
    linarith only [hh]
  have hb₀ := h₀ hb hst
  have hc₀ := h₀ hc huv
  have hb₁ := h₁ hb hst
  have hc₁ := h₁ hc huv
  rcases adj_four_aux a b hab with h | h | h | h <;>
    rcases adj_four_aux a c hac with k | k | k | k <;> subst b <;> subst c
  all_goals try contradiction
  all_goals simp only [Prod.fst,Prod.snd,Int.cast_add,Int.cast_sub,Int.cast_one] at hb₀ hb₁ hc₀ hc₁
  all_goals
    ext i
    fin_cases i
    · change z 0 = pt a 0
      rw [(pt_coords a).1]
      nlinarith only [hb₀,hb₁,hc₀,hc₁,ht,hv]
    · change z 1 = pt a 1
      rw [(pt_coords a).2]
      nlinarith only [hb₀,hb₁,hc₀,hc₁,ht,hv]

private theorem lattice_segments_meet_only_at_ends (a b c d : Vertex) (z : E)
    (hab : latticeAdj a b) (hcd : latticeAdj c d)
    (hnot : ¬(a=c ∧ b=d) ∧ ¬(a=d ∧ b=c))
    (hz₁ : z ∈ segment ℝ (pt a) (pt b)) (hz₂ : z ∈ segment ℝ (pt c) (pt d)) :
    (z = pt a ∨ z = pt b) ∧ (z = pt c ∨ z = pt d) := by
  have h := lattice_segments_inter_common_endpoint a b c d (planeHomeomorph z) hab hcd
    ((segment_coord a b z).mp hz₁) ((segment_coord c d z).mp hz₂)
  rcases h with (rfl | rfl) | (rfl | rfl)
  · have he := common_start_only a b d z hab hcd (fun h => hnot.1 ⟨rfl,h⟩) hz₁ hz₂
    exact ⟨Or.inl he,Or.inl he⟩
  · have he := common_start_only a b c z hab (adj_symm' hcd) (fun h => hnot.2 ⟨rfl,h⟩)
      hz₁ (by rwa [segment_symm])
    exact ⟨Or.inl he,Or.inr he⟩
  · have he := common_start_only b a d z (adj_symm' hab) hcd (fun h => hnot.2 ⟨h,rfl⟩)
      (by rwa [segment_symm]) hz₂
    exact ⟨Or.inr he,Or.inl he⟩
  · have he := common_start_only b a c z (adj_symm' hab) (adj_symm' hcd)
      (fun h => hnot.1 ⟨h,rfl⟩) (by rwa [segment_symm]) (by rwa [segment_symm])
    exact ⟨Or.inr he,Or.inr he⟩

private def latticeTrace (v : ℕ → Vertex) (n : ℕ) : Set E :=
  {z | ∃ i < n, z ∈ segment ℝ (pt (v i)) (pt (v (i+1)))}

private theorem latticeTrace_succ (v : ℕ → Vertex) (n : ℕ) :
    latticeTrace v (n+1) = latticeTrace v n ∪ segment ℝ (pt (v n)) (pt (v (n+1))) := by
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    by_cases ht : i < n
    · exact Or.inl ⟨i,ht,hz⟩
    · have he : i = n := by omega
      exact Or.inr (he ▸ hz)
  · rintro (⟨i,hi,hz⟩ | hz)
    · exact ⟨i,by omega,hz⟩
    · exact ⟨n,by omega,hz⟩

private theorem latticeTrace_arc (v : ℕ → Vertex) (n : ℕ) (hn : 0 < n)
    (adj : ∀ k < n, latticeAdj (v k) (v (k+1)))
    (inj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) :
    Schoenflies.IsArcBetween (latticeTrace v n) (pt (v 0)) (pt (v n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hnew := adj n (by omega)
    have hnewArc := Schoenflies.isArcBetween_segment (fun h => adj_neq hnew (pt_injective h))
    by_cases hz : n = 0
    · subst n
      have he : latticeTrace v 0 = ∅ := by ext x; simp [latticeTrace]
      rw [latticeTrace_succ,he,empty_union]
      exact hnewArc
    · have hold := ih (by omega) (fun k hk => adj k (by omega))
        (fun i hi j hj h => inj i (by omega) j (by omega) h)
      rw [latticeTrace_succ]
      apply hold.concatenate hnewArc
      rintro z ⟨i,hi,hp⟩ hq
      have hnot : ¬(v i=v n ∧ v (i+1)=v (n+1)) ∧ ¬(v i=v (n+1) ∧ v (i+1)=v n) := by
        constructor <;> intro h
        · have he := inj i (by omega) n (by omega) h.1
          omega
        · have he := inj i (by omega) (n+1) (by omega) h.1
          omega
      obtain ⟨ha,hb⟩ := lattice_segments_meet_only_at_ends _ _ _ _ z (adj i (by omega)) hnew hnot hp hq
      rcases hb with h | h
      · exact h
      · exfalso
        rcases ha with ha | ha
        · have he := inj i (by omega) (n+1) (by omega) (pt_injective (ha.symm.trans h))
          omega
        · have he := inj (i+1) (by omega) (n+1) (by omega) (pt_injective (ha.symm.trans h))
          omega

private theorem latticeTrace_jordan (v : ℕ → Vertex) (n : ℕ) (hn : 2 ≤ n)
    (adj : ∀ k < n+1, latticeAdj (v k) (v (k+1)))
    (inj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j)
    (closed : v (n+1) = v 0) :
    Schoenflies.IsJordanCurve (latticeTrace v (n+1)) := by
  have hlast := adj n (by omega)
  rw [closed] at hlast
  have hArc₁ := latticeTrace_arc v n (by omega) (fun k hk => adj k (by omega)) inj
  have hArc₂ := Schoenflies.isArcBetween_segment (fun h => adj_neq hlast (pt_injective h))
  rw [latticeTrace_succ,closed]
  apply Schoenflies.IsJordanCurve.of_two_arcs hArc₁ hArc₂
  rintro z ⟨i,hi,hp⟩ hq
  have hnot : ¬(v i=v n ∧ v (i+1)=v 0) ∧ ¬(v i=v 0 ∧ v (i+1)=v n) := by
    constructor <;> intro h
    · have he := inj i (by omega) n (by omega) h.1
      omega
    · have he := inj i (by omega) 0 zero_le h.1
      have he' := inj (i+1) (by omega) n (by omega) h.2
      omega
  exact (lattice_segments_meet_only_at_ends _ _ _ _ z (adj i (by omega)) hlast hnot hp hq).2.elim Or.inr Or.inl

/-- An actual consecutive injective lattice polygon has an actual Q23
parametrized Jordan disk with boundary its entire physical segment union. -/
theorem latticeCycle_jordanDisk {n : ℕ} (hn : 3 ≤ n) (v : Fin n → Vertex)
    (hinj : Function.Injective v)
    (hadj : ∀ i : Fin n, latticeAdj (v i) (v (cycleNext n (by omega) i))) :
    ∃ D : JordanDisk, D.boundary =
      {z | ∃ i : Fin n, z ∈ segment ℝ (endpointVertexPoint (v i))
        (endpointVertexPoint (v (cycleNext n (by omega) i)))} := by
  let t (k : ℕ) := v ⟨k%n,Nat.mod_lt _ (by omega)⟩
  have ht (i : Fin n) : t i.val = v i := by
    unfold t
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hnext (i : Fin n) : t (i.val+1) = v (cycleNext n (by omega) i) := rfl
  let C : Set Plane := {z | ∃ i : Fin n, z ∈ segment ℝ (endpointVertexPoint (v i))
        (endpointVertexPoint (v (cycleNext n (by omega) i)))}
  have hC : planeHomeomorph ⁻¹' C = latticeTrace t ((n-1)+1) := by
    ext z
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨i.val, by have := i.isLt; omega,?_⟩
      rw [ht i,hnext i]
      exact (segment_coord _ _ _).mpr hi
    · rintro ⟨i,hi,hz⟩
      let j : Fin n := ⟨i,by omega⟩
      refine ⟨j,(segment_coord _ _ _).mp ?_⟩
      rwa [← ht j,← hnext j]
  apply exists_repairJordanDisk
  rw [hC]
  apply latticeTrace_jordan t (n-1) (by omega)
  · intro i hi
    let j : Fin n := ⟨i,by omega⟩
    change latticeAdj (t j.val) (t (j.val+1))
    rw [ht,hnext]
    exact hadj j
  · intro i hi j hj hij
    exact congrArg Fin.val (hinj ((ht (⟨i,by omega⟩ : Fin n)).symm.trans
      (hij.trans (ht (⟨j,by omega⟩ : Fin n)))))
  · have he : (n-1)+1 = n := by omega
    unfold t
    apply congrArg v
    apply Fin.ext
    change ((n-1)+1) % n = 0 % n
    rw [he,Nat.mod_self,Nat.zero_mod]

#print axioms latticeCycle_jordanDisk
end Q23.External
