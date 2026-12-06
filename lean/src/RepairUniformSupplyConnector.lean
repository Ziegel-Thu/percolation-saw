import RepairLocalSupplyEvents
import RepairFirstHit

open Set

namespace Q23.Repair

/-- Any affine coordinate upper bound on the boundary also bounds the filled
Jordan disk. This will turn the supplied boundary boxes into closed-disk boxes. -/
theorem uniformSupply_disk_linear_le (D : JordanDisk) (f : Plane →L[ℝ] ℝ)
    (w : Plane) (hw : f w = 1) (a : ℝ) (ha : ∀ z ∈ D.boundary, f z ≤ a) :
    ∀ z ∈ D.closedDisk, f z ≤ a := by
  intro z hz
  obtain ⟨p,hp,hmax⟩ := D.closedDisk_isCompact.exists_isMaxOn ⟨z,hz⟩ f.continuous.continuousOn
  have hb : p ∈ D.boundary := by
    rw [D.boundary_eq_closed_sdiff_open]
    refine ⟨hp, ?_⟩
    intro hpo
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp D.openDisk_isOpen p hpo
    let t : ℝ := ε / (2 * (‖w‖ + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have hsmall : t * ‖w‖ < ε := by
      have hden : 0 < 2 * (‖w‖ + 1) := by positivity
      dsimp [t]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hden).mpr (by nlinarith only [hε, norm_nonneg w, mul_nonneg hε.le (norm_nonneg w)])
    let q := p + t • w
    have hq : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖p + t • w - p‖ < ε
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact hsmall
    have hqc : q ∈ D.closedDisk := by
      rw [← D.closure_openDisk]
      exact subset_closure (hball hq)
    have hf : f q ≤ f p := hmax hqc
    change f (p + t • w) ≤ f p at hf
    rw [map_add, map_smul, hw, smul_eq_mul, mul_one] at hf
    linarith
  exact (hmax hz).trans (ha p hb)

/-- A local circle's boundary radius also bounds its whole closed interior. -/
theorem uniformSupply_disk_subset_box (D : JordanDisk) (x : Plane) (R : ℝ)
    (hb : D.boundary ⊆ geometricBox x R) :
    D.closedDisk ⊆ geometricBox x R := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx (y : Plane) (hy : y ∈ D.boundary) : |y.1 - x.1| ≤ R := (hb hy).1
  have hy (y : Plane) (hy : y ∈ D.boundary) : |y.2 - x.2| ≤ R := (hb hy).2
  have a := uniformSupply_disk_linear_le D f (1,0) (by rfl) (x.1 + R)
    (fun y hy => by change y.1 ≤ _; have h := (abs_le.mp (hx y hy)).2; linarith)
  have b := uniformSupply_disk_linear_le D (-f) (-1,0) (by norm_num [f]) (R - x.1)
    (fun y hy => by change -y.1 ≤ _; have h := (abs_le.mp (hx y hy)).1; linarith)
  have c := uniformSupply_disk_linear_le D g (0,1) (by rfl) (x.2 + R)
    (fun y hz => by change y.2 ≤ _; have h := (abs_le.mp (hy y hz)).2; linarith)
  have d := uniformSupply_disk_linear_le D (-g) (0,-1) (by norm_num [g]) (R - x.2)
    (fun y hz => by change -y.2 ≤ _; have h := (abs_le.mp (hy y hz)).1; linarith)
  intro y hy
  specialize a y hy
  specialize b y hy
  specialize c y hy
  specialize d y hy
  change y.1 ≤ _ at a
  change -y.1 ≤ _ at b
  change y.2 ≤ _ at c
  change -y.2 ≤ _ at d
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The far endpoint's coarse center, for the two positively oriented corridors. -/
def uniformSupplyCorridorEnd (x : Vertex) (L : ℕ) (dir : Fin 2) : Vertex :=
  if dir.val = 0 then (x.1 + 20 * (L : ℤ),x.2)
  else (x.1,x.2 + 20 * (L : ℤ))

/-- The two crossing endpoints land strictly in the intended local disks,
and strictly outside the opposite closed local disks. This uses the *whole*
real rectangle and the disk containment, not a discrete adjacency shortcut. -/
theorem uniformSupply_corridor_endpoints (x : Vertex) (L : ℕ) (hL : 1 ≤ L) (dir : Fin 2)
    {v : Vertex} {m : ℕ} (γ : SAW v m)
    (ha : longCoordinate dir (endpointVertexPoint (γ.vertices 0)) =
      longCoordinate dir (endpointVertexPoint x))
    (hb : longCoordinate dir (endpointVertexPoint (γ.vertices (Fin.last m))) =
      longCoordinate dir (endpointVertexPoint x) + 20 * (L : ℝ))
    (htrace : endpointWalkTrace γ ⊆ localLongRectangle x L dir)
    (A B : EndpointLatticeCircle)
    (hAi : geometricBox (endpointVertexPoint x) (L : ℝ) ⊆ A.disk.openDisk)
    (hAb : A.disk.boundary ⊆ geometricBox (endpointVertexPoint x) (2 * (L : ℝ)))
    (hBi : geometricBox (endpointVertexPoint (uniformSupplyCorridorEnd x L dir)) (L : ℝ) ⊆ B.disk.openDisk)
    (hBb : B.disk.boundary ⊆ geometricBox
      (endpointVertexPoint (uniformSupplyCorridorEnd x L dir)) (2 * (L : ℝ))) :
    endpointVertexPoint (γ.vertices 0) ∈ A.disk.openDisk ∧
    endpointVertexPoint (γ.vertices 0) ∉ B.disk.closedDisk ∧
    endpointVertexPoint (γ.vertices (Fin.last m)) ∈ B.disk.openDisk ∧
    endpointVertexPoint (γ.vertices (Fin.last m)) ∉ A.disk.closedDisk ∧
    Disjoint A.disk.closedDisk B.disk.closedDisk := by
  let p := endpointVertexPoint (γ.vertices 0)
  let q := endpointVertexPoint (γ.vertices (Fin.last m))
  have hpr := htrace (show p ∈ endpointWalkTrace γ from Or.inl ⟨0,by simp,by simp,rfl⟩)
  have hqr := htrace (show q ∈ endpointWalkTrace γ from Or.inl ⟨Fin.last m,by simp,by simp,rfl⟩)
  change _ ∧ _ ∧ |transverseCoordinate dir p -
    transverseCoordinate dir (endpointVertexPoint x)| ≤ (L : ℝ)/4 at hpr
  change _ ∧ _ ∧ |transverseCoordinate dir q -
    transverseCoordinate dir (endpointVertexPoint x)| ≤ (L : ℝ)/4 at hqr
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hBi' := uniformSupply_disk_subset_box B.disk _ _ hBb
  have hAi' := uniformSupply_disk_subset_box A.disk _ _ hAb
  change longCoordinate dir p = _ at ha
  change longCoordinate dir q = _ at hb
  change p ∈ A.disk.openDisk ∧ p ∉ B.disk.closedDisk ∧ q ∈ B.disk.openDisk ∧
    q ∉ A.disk.closedDisk ∧ _
  have hs (y : Vertex) : endpointVertexPoint y = ((y.1 : ℝ),(y.2 : ℝ)) := rfl
  by_cases hdir : dir.val = 0
  all_goals
    simp only [longCoordinate, transverseCoordinate, uniformSupplyCorridorEnd, hdir,
      if_true, if_false, hs, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at *
    refine ⟨hAi ?_, fun hp => ?_, hBi ?_, fun hq => ?_, Set.disjoint_left.mpr ?_⟩
  · change |p.1 - (x.1 : ℝ)| ≤ (L : ℝ) ∧ |p.2 - (x.2 : ℝ)| ≤ (L : ℝ)
    rw [ha, sub_self, abs_zero]
    exact ⟨by linarith,hpr.2.2.trans (by linarith)⟩
  · have h := (hBi' hp).1
    change |p.1 - ((x.1 : ℝ) + 20 * (L : ℝ))| ≤ 2 * (L : ℝ) at h
    have hh := (abs_le.mp h).1
    linarith
  · change |q.1 - ((x.1 : ℝ) + 20 * (L : ℝ))| ≤ (L : ℝ) ∧ |q.2 - (x.2 : ℝ)| ≤ (L : ℝ)
    rw [hb, sub_self, abs_zero]
    exact ⟨by linarith,hqr.2.2.trans (by linarith)⟩
  · have h := (hAi' hq).1
    change |q.1 - (x.1 : ℝ)| ≤ 2 * (L : ℝ) at h
    have hh := (abs_le.mp h).2
    linarith
  · intro y hy hz
    have h := (hAi' hy).1
    have hk := (hBi' hz).1
    change |y.1 - (x.1 : ℝ)| ≤ 2 * (L : ℝ) at h
    change |y.1 - ((x.1 : ℝ) + 20 * (L : ℝ))| ≤ 2 * (L : ℝ) at hk
    linarith [(abs_le.mp h).2,(abs_le.mp hk).1]
  · change |p.1 - (x.1 : ℝ)| ≤ (L : ℝ) ∧ |p.2 - (x.2 : ℝ)| ≤ (L : ℝ)
    rw [ha, sub_self, abs_zero]
    exact ⟨hpr.2.2.trans (by linarith),by linarith⟩
  · have h := (hBi' hp).2
    change |p.2 - ((x.2 : ℝ) + 20 * (L : ℝ))| ≤ 2 * (L : ℝ) at h
    have hh := (abs_le.mp h).1
    linarith
  · change |q.1 - (x.1 : ℝ)| ≤ (L : ℝ) ∧ |q.2 - ((x.2 : ℝ) + 20 * (L : ℝ))| ≤ (L : ℝ)
    rw [hb, sub_self, abs_zero]
    exact ⟨hqr.2.2.trans (by linarith),by linarith⟩
  · have h := (hAi' hq).2
    change |q.2 - (x.2 : ℝ)| ≤ 2 * (L : ℝ) at h
    have hh := (abs_le.mp h).2
    linarith
  · intro y hy hz
    have h := (hAi' hy).2
    have hk := (hBi' hz).2
    change |y.2 - (x.2 : ℝ)| ≤ 2 * (L : ℝ) at h
    change |y.2 - ((x.2 : ℝ) + 20 * (L : ℝ))| ≤ 2 * (L : ℝ) at hk
    linarith [(abs_le.mp h).2,(abs_le.mp hk).1]

private theorem uniformSupply_lattice_step_same_side {v : Vertex} {m : ℕ}
    (γ : SAW v m) (J : EndpointLatticeCircle) (k : Fin m)
    (h₀ : endpointVertexPoint (γ.vertices k.castSucc) ∉ J.disk.boundary)
    (h₁ : endpointVertexPoint (γ.vertices k.succ) ∉ J.disk.boundary) :
    endpointVertexPoint (γ.vertices k.castSucc) ∉ J.disk.closedDisk ↔
      endpointVertexPoint (γ.vertices k.succ) ∉ J.disk.closedDisk := by
  let p := endpointVertexPoint (γ.vertices k.castSucc)
  let q := endpointVertexPoint (γ.vertices k.succ)
  let S := segment ℝ p q
  have hav : Disjoint S J.disk.boundary := by
    apply Set.disjoint_left.mpr
    intro y hy hJ
    exact (segment_circle_hit_endpoint J _ _ (γ.adjacent k) y hy hJ).elim h₀ h₁
  have hc := (convex_segment p q).isPreconnected
  have hp : p ∈ S := left_mem_segment ℝ _ _
  have hq : q ∈ S := right_mem_segment ℝ _ _
  exact ⟨fun h => J.disk.connected_avoids_boundary_outside S hc hav ⟨p,hp,h⟩ hq,
    fun h => J.disk.connected_avoids_boundary_outside S hc hav ⟨q,hq,h⟩ hp⟩

/-- A boundary-free lattice walk index interval cannot change exterior status. -/
theorem uniformSupply_lattice_interval_same_side {v : Vertex} {m : ℕ}
    (γ : SAW v m) (J : EndpointLatticeCircle) (a b : Fin (m + 1))
    (hab : a.val ≤ b.val)
    (hav : ∀ i : Fin (m + 1), a.val ≤ i.val → i.val ≤ b.val →
      endpointVertexPoint (γ.vertices i) ∉ J.disk.boundary) :
    endpointVertexPoint (γ.vertices a) ∉ J.disk.closedDisk ↔
      endpointVertexPoint (γ.vertices b) ∉ J.disk.closedDisk := by
  have H (n : ℕ) (hn₁ : a.val ≤ n) (hn₂ : n ≤ b.val) :
      endpointVertexPoint (γ.vertices a) ∉ J.disk.closedDisk ↔
        endpointVertexPoint (γ.vertices ⟨n,by omega⟩) ∉ J.disk.closedDisk := by
    induction n with
    | zero =>
      have h : a = ⟨0,by omega⟩ := Fin.ext (by change a.val = 0; omega)
      conv_lhs => rw [h]
    | succ n ih =>
      by_cases hn : a.val ≤ n
      · let k : Fin m := ⟨n,by omega⟩
        have hk₁ : k.castSucc.val ≤ b.val := by change n ≤ b.val; omega
        have hk₂ : a.val ≤ k.succ.val := by change a.val ≤ n + 1; omega
        exact (ih hn (by omega)).trans (uniformSupply_lattice_step_same_side γ J
          k (hav _ hn hk₁) (hav _ hk₂ hn₂))
      · have h : a = ⟨n+1,by omega⟩ := Fin.ext (by change a.val = n+1; omega)
        conv_lhs => rw [h]
  exact H b.val hab le_rfl

/-- On the literal corridor walk, locate the last exit from the source disk
before the first entry at the destination disk. Every retained internal
vertex avoids both closed disks. -/
theorem uniformSupply_trim_connector {v : Vertex} {m : ℕ}
    (γ : SAW v m) (A B : EndpointLatticeCircle)
    (hA : endpointVertexPoint (γ.vertices 0) ∈ A.disk.openDisk)
    (hB : endpointVertexPoint (γ.vertices (Fin.last m)) ∈ B.disk.openDisk)
    (hAB : Disjoint A.disk.closedDisk B.disk.closedDisk) :
    ∃ s t : Fin (m + 1), s.val < t.val ∧
      endpointVertexPoint (γ.vertices s) ∈ A.disk.boundary ∧
      endpointVertexPoint (γ.vertices t) ∈ B.disk.boundary ∧
      (∀ k : Fin (m+1), k.val < t.val →
        endpointVertexPoint (γ.vertices k) ∉ B.disk.closedDisk) ∧
      (∀ k : Fin (m+1), s.val < k.val → k.val ≤ t.val →
        endpointVertexPoint (γ.vertices k) ∉ A.disk.closedDisk) := by
  classical
  let p := fun k : Fin (m+1) => endpointVertexPoint (γ.vertices k)
  have hsub (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have hbound (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open]
    exact Set.sdiff_subset
  have hB0 : p 0 ∉ B.disk.closedDisk := fun h => Set.disjoint_left.mp hAB (hsub _ hA) h
  let V := Finset.univ.filter (fun i : Fin (m+1) => p i ∈ B.disk.boundary)
  have hV : V.Nonempty := by
    by_contra h
    have hb (i : Fin (m+1)) : p i ∉ B.disk.boundary := fun hi =>
      h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hn := uniformSupply_lattice_interval_same_side γ B 0 (Fin.last m)
      (Nat.zero_le _) (fun i _ _ => hb i)
    exact hn.mp hB0 (hsub _ hB)
  let t := V.min' hV
  have ht := (Finset.mem_filter.mp (V.min'_mem hV)).2
  have htA : p t ∉ A.disk.closedDisk := fun h => Set.disjoint_left.mp hAB h (hbound _ ht)
  have htmin (i : Fin (m+1)) (hi : i.val < t.val) : p i ∉ B.disk.boundary := by
    intro hb
    exact Nat.not_le_of_lt hi (V.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
  let U := Finset.univ.filter (fun i : Fin (m+1) => i.val < t.val ∧ p i ∈ A.disk.boundary)
  have hU : U.Nonempty := by
    by_contra h
    have ha (i : Fin (m+1)) (hi : i.val ≤ t.val) : p i ∉ A.disk.boundary := by
      intro hp
      by_cases hh : i.val < t.val
      · exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh,hp⟩⟩
      · have he : i = t := Fin.ext (by omega)
        subst i
        exact htA (hbound _ hp)
    have hn := uniformSupply_lattice_interval_same_side γ A 0 t
      (Nat.zero_le _) (fun i _ hi => ha i hi)
    exact hn.mpr htA (hsub _ hA)
  let s := U.max' hU
  obtain ⟨hst, hs⟩ := (Finset.mem_filter.mp (U.max'_mem hU)).2
  refine ⟨s, t, hst, hs, ht, ?_, ?_⟩
  · intro i hi
    exact (uniformSupply_lattice_interval_same_side γ B 0 i (Nat.zero_le _)
      (fun k _ hk => htmin k (lt_of_le_of_lt hk hi))).mp hB0
  · intro i his hit
    apply (uniformSupply_lattice_interval_same_side γ A i t hit ?_).mpr htA
    intro k hik hkt hb
    by_cases hlt : k.val < t.val
    · have hk := U.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,hb⟩)
      change k.val ≤ s.val at hk
      omega
    · have he : k = t := Fin.ext (by omega)
      subst k
      exact htA (hbound _ hb)

private theorem uniformSupply_adj_symm {a b : Vertex} (h : latticeAdj a b) : latticeAdj b a := by
  simpa only [latticeAdj, ← neg_sub a.1 b.1, ← neg_sub a.2 b.2, Int.natAbs_neg] using h

private theorem adj_neq {a b : Vertex} (h : latticeAdj a b) : a ≠ b := by
  rintro rfl
  simp [latticeAdj] at h

private theorem uniformSupply_adj_four (x y : Vertex) (h : latticeAdj x y) :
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
    push Not at hc
    exact hne (Prod.ext hc.1 hc.2)
  rcases hz with hx | hy
  · by_cases hp : x.2 < y.2
    · right; right; left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
    · right; right; right; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
  · by_cases hp : x.1 < y.1
    · left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega
    · right; left; apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> omega


private theorem uniformSupply_common_start_only (a b c : Vertex) (z : Plane)
    (hab : latticeAdj a b) (hac : latticeAdj a c) (hbc : b ≠ c)
    (hb : z ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b)) (hc : z ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint c)) :
    z = endpointVertexPoint a := by
  obtain ⟨s,t,hs,ht,hst,hb⟩ := hb
  obtain ⟨u,v,hu,hv,huv,hc⟩ := hc
  have h₀ {p q : Vertex} {s t : ℝ} (he : s • endpointVertexPoint p + t • endpointVertexPoint q = z) (hs : s+t=1) :
      z.1 - (p.1:ℝ) = t*((q.1:ℝ)-(p.1:ℝ)) := by
    have hh := congrArg (Prod.fst) he
    change s*(p.1:ℝ)+t*(q.1:ℝ) = z.1 at hh
    rw [show s = 1-t by linarith] at hh
    linarith only [hh]
  have h₁ {p q : Vertex} {s t : ℝ} (he : s • endpointVertexPoint p + t • endpointVertexPoint q = z) (hs : s+t=1) :
      z.2 - (p.2:ℝ) = t*((q.2:ℝ)-(p.2:ℝ)) := by
    have hh := congrArg (Prod.snd) he
    change s*(p.2:ℝ)+t*(q.2:ℝ) = z.2 at hh
    rw [show s = 1-t by linarith] at hh
    linarith only [hh]
  have hb₀ := h₀ hb hst
  have hc₀ := h₀ hc huv
  have hb₁ := h₁ hb hst
  have hc₁ := h₁ hc huv
  rcases uniformSupply_adj_four a b hab with h | h | h | h <;>
    rcases uniformSupply_adj_four a c hac with k | k | k | k <;> subst b <;> subst c
  all_goals try contradiction
  all_goals simp only [Int.cast_add,Int.cast_sub,Int.cast_one] at hb₀ hb₁ hc₀ hc₁
  all_goals
    apply Prod.ext
    · change z.1 = (a.1:ℝ)
      nlinarith only [hb₀,hb₁,hc₀,hc₁,ht,hv]
    · change z.2 = (a.2:ℝ)
      nlinarith only [hb₀,hb₁,hc₀,hc₁,ht,hv]

private theorem uniformSupply_segments_meet_only_at_ends (a b c d : Vertex) (z : Plane)
    (hab : latticeAdj a b) (hcd : latticeAdj c d)
    (hnot : ¬(a=c ∧ b=d) ∧ ¬(a=d ∧ b=c))
    (hz₁ : z ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b)) (hz₂ : z ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d)) :
    (z = endpointVertexPoint a ∨ z = endpointVertexPoint b) ∧ (z = endpointVertexPoint c ∨ z = endpointVertexPoint d) := by
  have h := lattice_segments_inter_common_endpoint a b c d z hab hcd hz₁ hz₂
  rcases h with (rfl | rfl) | (rfl | rfl)
  · have he := uniformSupply_common_start_only a b d z hab hcd (fun h => hnot.1 ⟨rfl,h⟩) hz₁ hz₂
    exact ⟨Or.inl he,Or.inl he⟩
  · have he := uniformSupply_common_start_only a b c z hab (uniformSupply_adj_symm hcd) (fun h => hnot.2 ⟨rfl,h⟩)
      hz₁ (by rwa [segment_symm])
    exact ⟨Or.inl he,Or.inr he⟩
  · have he := uniformSupply_common_start_only b a d z (uniformSupply_adj_symm hab) hcd (fun h => hnot.2 ⟨h,rfl⟩)
      (by rwa [segment_symm]) hz₂
    exact ⟨Or.inr he,Or.inl he⟩
  · have he := uniformSupply_common_start_only b a c z (uniformSupply_adj_symm hab) (uniformSupply_adj_symm hcd)
      (fun h => hnot.1 ⟨h,rfl⟩) (by rwa [segment_symm]) (by rwa [segment_symm])
    exact ⟨Or.inr he,Or.inr he⟩


/-- When one endpoint is outside and the other is not strictly inside, a
lattice edge has no point in the disk interior. The proof retains possible
boundary contact at the final endpoint instead of dropping the edge. -/
theorem uniformSupply_lattice_segment_avoids_open (x y : Vertex) (e : latticeAdj x y)
    (J : EndpointLatticeCircle) (hx : endpointVertexPoint x ∉ J.disk.closedDisk)
    (hy : endpointVertexPoint y ∉ J.disk.openDisk) :
    Disjoint (segment ℝ (endpointVertexPoint x) (endpointVertexPoint y)) J.disk.openDisk := by
  let p := endpointVertexPoint x
  let q := endpointVertexPoint y
  have hsub (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have hbound (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open]
    exact Set.sdiff_subset
  by_cases he : p = q
  · rw [show endpointVertexPoint y = endpointVertexPoint x from he.symm, segment_same]
    exact Set.disjoint_left.mpr (by rintro z rfl hz; exact hx (hsub _ hz))
  let f : ℝ → Plane := AffineMap.lineMap p q
  have hcont : Continuous f := by
    unfold f
    rw [show (AffineMap.lineMap p q : ℝ → Plane) = fun t => t • (q - p) + p by
      funext t; exact AffineMap.lineMap_apply_module' p q t]
    fun_prop
  let S := f '' Set.Ico 0 1
  have hSf : IsPreconnected S := isPreconnected_Ico.image _ hcont.continuousOn
  have hSn : Disjoint S J.disk.boundary := by
    apply Set.disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ hJ
    have hz : f t ∈ segment ℝ p q := lineMap_mem_segment ℝ _ _ ⟨ht.1,ht.2.le⟩
    rw [← J.trace_eq_boundary] at hJ
    obtain ⟨i,hi⟩ := hJ
    let j := cycleNext J.length (by have := J.length_ge_four; omega) i
    have hn₁ : ¬ (x = J.vertex i ∧ y = J.vertex j) := by
      rintro ⟨h,_⟩
      apply hx
      apply hbound J.disk
      rw [← J.trace_eq_boundary, h]
      exact ⟨i,left_mem_segment ℝ _ _⟩
    have hn₂ : ¬ (x = J.vertex j ∧ y = J.vertex i) := by
      rintro ⟨h,_⟩
      apply hx
      apply hbound J.disk
      rw [← J.trace_eq_boundary, h]
      exact ⟨i,right_mem_segment ℝ _ _⟩
    have heq := (uniformSupply_segments_meet_only_at_ends x y (J.vertex i) (J.vertex j) (f t)
      e (J.adjacent i) ⟨hn₁,hn₂⟩ hz hi).1
    rcases heq with h | h
    · apply hx
      apply hbound J.disk
      rw [← h, ← J.trace_eq_boundary]
      exact ⟨i,hi⟩
    · have heq : t = 1 := AffineMap.lineMap_injective ℝ he (by
        change f t = f 1
        exact h.trans (AffineMap.lineMap_apply_one _ _).symm)
      exact (lt_irrefl (1 : ℝ)) (heq ▸ ht.2)
  have hp : p ∈ S := ⟨0,⟨le_rfl,zero_lt_one⟩,AffineMap.lineMap_apply_zero _ _⟩
  have hout := J.disk.connected_avoids_boundary_outside S hSf hSn ⟨p,hp,hx⟩
  apply Set.disjoint_left.mpr
  intro z hz hz'
  change z ∈ segment ℝ p q at hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  by_cases ht' : t = 1
  · subst t
    rw [AffineMap.lineMap_apply_one] at hz'
    exact hy hz'
  · exact hout ⟨t,⟨ht.1,lt_of_le_of_ne ht.2 ht'⟩,rfl⟩ (hsub _ hz')

private theorem uniformSupply_lattice_segment_boundary_at_right
    (x y : Vertex) (e : latticeAdj x y)
    (J : EndpointLatticeCircle) (hx : endpointVertexPoint x ∉ J.disk.closedDisk)
    (z : Plane) (hz : z ∈ segment ℝ (endpointVertexPoint x) (endpointVertexPoint y))
    (hJ : z ∈ J.disk.boundary) : z = endpointVertexPoint y := by
  have hbound : J.disk.boundary ⊆ J.disk.closedDisk := by
    rw [J.disk.boundary_eq_closed_sdiff_open]
    exact Set.sdiff_subset
  have hxb : endpointVertexPoint x ∉ J.disk.boundary := fun h => hx (hbound h)
  have htrace := hJ
  rw [← J.trace_eq_boundary] at htrace
  obtain ⟨i,hi⟩ := htrace
  let j := cycleNext J.length (by have := J.length_ge_four; omega) i
  have hn₁ : ¬ (x = J.vertex i ∧ y = J.vertex j) := by
    rintro ⟨h,_⟩
    apply hxb
    rw [← J.trace_eq_boundary, h]
    exact ⟨i,left_mem_segment ℝ _ _⟩
  have hn₂ : ¬ (x = J.vertex j ∧ y = J.vertex i) := by
    rintro ⟨h,_⟩
    apply hxb
    rw [← J.trace_eq_boundary, h]
    exact ⟨i,right_mem_segment ℝ _ _⟩
  rcases (uniformSupply_segments_meet_only_at_ends x y (J.vertex i) (J.vertex j) z
      e (J.adjacent i) ⟨hn₁,hn₂⟩ hz hi).1 with h | h
  · exact (hxb (h ▸ hJ)).elim
  · exact h

/-- The trimmed connector's WHOLE drawn trace is exterior to the two open
local disks, and its entire contact with the two closed disks consists of
its respective endpoint. -/
theorem uniformSupply_connector_trace {v : Vertex} {m : ℕ}
    (γ : SAW v m) (A B : EndpointLatticeCircle)
    (hA : endpointVertexPoint (γ.vertices 0) ∈ A.disk.openDisk)
    (hB : endpointVertexPoint (γ.vertices (Fin.last m)) ∈ B.disk.openDisk)
    (hAB : Disjoint A.disk.closedDisk B.disk.closedDisk) :
    ∃ s t : Fin (m + 1), s.val < t.val ∧
      endpointWalkSection γ s.val t.val ∩ A.disk.closedDisk =
        {endpointVertexPoint (γ.vertices s)} ∧
      endpointWalkSection γ s.val t.val ∩ B.disk.closedDisk =
        {endpointVertexPoint (γ.vertices t)} := by
  obtain ⟨s,t,hst,hs,ht,hBbefore,hAafter⟩ := uniformSupply_trim_connector γ A B hA hB hAB
  let p := fun j : Fin (m+1) => endpointVertexPoint (γ.vertices j)
  have hbound (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
    rw [D.boundary_eq_closed_sdiff_open]
    exact Set.sdiff_subset
  have hx (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have hclosed (D : JordanDisk) (z : Plane) (hz : z ∈ D.closedDisk) (hv : z ∉ D.openDisk) :
      z ∈ D.boundary := by
    rw [D.boundary_eq_closed_sdiff_open]
    exact ⟨hz,hv⟩
  have hne (D : JordanDisk) (z : Plane) (hz : z ∈ D.boundary) : z ∉ D.openDisk := by
    rw [D.boundary_eq_closed_sdiff_open] at hz
    exact hz.2
  refine ⟨s,t,hst,?_,?_⟩
  · ext z
    change (_ ∧ _) ↔ z = p s
    constructor
    · rintro ⟨hz,hzc⟩
      rcases hz with ⟨i,hi₁,hi₂,rfl⟩ | ⟨i,hi₁,hi₂,hz⟩
      · have he : i = s := Fin.ext (by
          by_contra! h
          exact hAafter i (by omega) hi₂ hzc)
        rw [he]
      · have hright : p i.succ ∉ A.disk.closedDisk :=
          hAafter i.succ (by change s.val < i.val + 1; omega)
            (by change i.val + 1 ≤ t.val; omega)
        have hleft : p i.castSucc ∉ A.disk.openDisk := by
          by_cases h : s.val < i.val
          · exact fun hz => hAafter i.castSucc h (le_of_lt hi₂) (hx _ hz)
          · have he : i.castSucc = s := Fin.ext (by change i.val = s.val; omega)
            rw [he]
            exact hne _ _ hs
        rw [segment_symm] at hz
        have ha := uniformSupply_adj_symm (γ.adjacent i)
        have hb := hclosed _ z hzc (Set.disjoint_left.mp
          (uniformSupply_lattice_segment_avoids_open _ _ ha A hright hleft) hz)
        have he := uniformSupply_lattice_segment_boundary_at_right _ _ ha A hright z hz hb
        have hi : i.castSucc = s := Fin.ext (by
          change i.val = s.val
          by_contra! h
          exact hAafter i.castSucc (by change s.val < i.val; omega) (le_of_lt hi₂) (he ▸ hzc))
        exact he.trans (congrArg p hi)
    · rintro rfl
      exact ⟨Or.inl ⟨s,le_rfl,hst.le,rfl⟩,hbound _ hs⟩
  · ext z
    change (_ ∧ _) ↔ z = p t
    constructor
    · rintro ⟨hz,hzc⟩
      rcases hz with ⟨i,hi₁,hi₂,rfl⟩ | ⟨i,hi₁,hi₂,hz⟩
      · have he : i = t := Fin.ext (by
          by_contra! h
          exact hBbefore i (by omega) hzc)
        rw [he]
      · have hleft : p i.castSucc ∉ B.disk.closedDisk := hBbefore i.castSucc hi₂
        have hright : p i.succ ∉ B.disk.openDisk := by
          by_cases h : i.val + 1 < t.val
          · exact fun hz => hBbefore i.succ h (hx _ hz)
          · have he : i.succ = t := Fin.ext (by change i.val+1 = t.val; omega)
            rw [he]
            exact hne _ _ ht
        have ha := γ.adjacent i
        have hb := hclosed _ z hzc (Set.disjoint_left.mp
          (uniformSupply_lattice_segment_avoids_open _ _ ha B hleft hright) hz)
        have he := uniformSupply_lattice_segment_boundary_at_right _ _ ha B hleft z hz hb
        have hi : i.succ = t := Fin.ext (by
          change i.val + 1 = t.val
          by_contra! h
          exact hBbefore i.succ (by change i.val + 1 < t.val; omega) (he ▸ hzc))
        exact he.trans (congrArg p hi)
    · rintro rfl
      exact ⟨Or.inl ⟨t,hst.le,le_rfl,rfl⟩,hbound _ ht⟩

/-- Concrete local connector supplied by three actual local events, using
the witness crossing's literal subpath. The original open walk witnesses
openness of every edge of the section. Its whole trace lies in the prescribed
rectangle and meets the two local closed disks only at its ports. -/
theorem uniformSupply_open_connector_of_local (ω : Environment) (x : Vertex)
    (L : ℕ) (hL : 1 ≤ L) (dir : Fin 2)
    (hA : ω ∈ LocalOpenCircle x L)
    (hB : ω ∈ LocalOpenCircle (uniformSupplyCorridorEnd x L dir) L)
    (hW : ω ∈ LocalLongCrossing x L dir) :
    ∃ A B : EndpointLatticeCircle, A.isOpen ω ∧ B.isOpen ω ∧
      geometricBox (endpointVertexPoint x) (L : ℝ) ⊆ A.disk.openDisk ∧
      geometricBox (endpointVertexPoint (uniformSupplyCorridorEnd x L dir)) (L : ℝ) ⊆ B.disk.openDisk ∧
      Disjoint A.disk.closedDisk B.disk.closedDisk ∧
      ∃ v : Vertex, ∃ m : ℕ, ∃ γ : SAW v m, isOpenWalk ω γ ∧
        ∃ s t : Fin (m+1), s.val < t.val ∧
          endpointWalkSection γ s.val t.val ⊆ localLongRectangle x L dir ∧
          endpointWalkSection γ s.val t.val ∩ A.disk.closedDisk =
            {endpointVertexPoint (γ.vertices s)} ∧
          endpointWalkSection γ s.val t.val ∩ B.disk.closedDisk =
            {endpointVertexPoint (γ.vertices t)} := by
  obtain ⟨A,ha,hai,hab⟩ := hA
  obtain ⟨B,hb,hbi,hbb⟩ := hB
  obtain ⟨v,m,γ,ho,hfirst,hlast,htrace⟩ := hW
  obtain ⟨hAi,_,hBi,_,hdis⟩ :=
    uniformSupply_corridor_endpoints x L hL dir γ hfirst hlast htrace A B hai hab hbi hbb
  obtain ⟨s,t,hst,hAs,hBt⟩ := uniformSupply_connector_trace γ A B hAi hBi hdis
  refine ⟨A,B,ha,hb,hai,hbi,hdis,v,m,γ,ho,s,t,hst,?_,hAs,hBt⟩
  intro z hz
  apply htrace
  rcases hz with ⟨i,_,_,hi⟩ | ⟨i,_,hit,hi⟩
  · exact Or.inl ⟨i,Nat.zero_le _,by have := i.isLt; omega,hi⟩
  · exact Or.inr ⟨i,Nat.zero_le _,by have := i.isLt; omega,hi⟩

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_disk_subset_box
#print axioms Q23.Repair.uniformSupply_corridor_endpoints
#print axioms Q23.Repair.uniformSupply_lattice_interval_same_side
#print axioms Q23.Repair.uniformSupply_trim_connector
#print axioms Q23.Repair.uniformSupply_lattice_segment_avoids_open
#print axioms Q23.Repair.uniformSupply_connector_trace
#print axioms Q23.Repair.uniformSupply_open_connector_of_local
