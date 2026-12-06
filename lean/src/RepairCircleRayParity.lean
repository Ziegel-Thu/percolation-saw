import RepairDiskTopology
import RepairEndpointData

open Set
namespace Q23.Repair

private theorem unitCircle_not_interior_closed {p : Plane} (hp : p ∈ unitCircle) :
    p ∉ interior unitClosedDisk := by
  intro h
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp isOpen_interior p h
  change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
  have h1 : |p.1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 1), sq_nonneg (p.1 + 1)]
  have h2 : |p.2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1), sq_nonneg (p.2 + 1)]
  let q : Plane := ((1 + ε/2) * p.1, (1 + ε/2) * p.2)
  have hq : q ∈ Metric.ball p ε := by
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    have ha (t : ℝ) (ht : |t| ≤ 1) : |(1 + ε/2)*t-t| < ε := by
      rw [show (1 + ε/2)*t-t = (ε/2)*t by ring, abs_mul, abs_of_pos (by positivity)]
      calc
        ε / 2 * |t| ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
        _ < ε := by linarith
    exact ⟨ha _ h1, ha _ h2⟩
  have hc := interior_subset (hB hq)
  change q.1 ^ 2 + q.2 ^ 2 ≤ 1 at hc
  have hh : q.1 ^ 2 + q.2 ^ 2 = (1 + ε/2)^2 := by
    dsimp [q]
    rw [mul_pow, mul_pow, ← mul_add, hp, mul_one]
  rw [hh] at hc
  nlinarith [sq_nonneg (ε/2)]

/-- No boundary point of a parametrized Jordan disk can be interior to its closed
image: an open patch there would have open image under the inverse embedding. -/
theorem JordanDisk.boundary_subset_closure_exterior (D : JordanDisk) :
    D.boundary ⊆ closure D.closedDiskᶜ := by
  rw [closure_compl]
  rintro p ⟨u, hu, rfl⟩ h
  letI : CompactSpace unitClosedDisk := isCompact_iff_compactSpace.mp unitClosedDisk_isCompact
  let H : unitClosedDisk ≃ₜ D.closedDisk :=
    (D.continuous.isClosedEmbedding D.injective).isEmbedding.toHomeomorph
  let inc : (↥(interior D.closedDisk)) → D.closedDisk :=
    fun z => ⟨z.val, interior_subset z.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  let f : (↥(interior D.closedDisk)) → Plane := fun z => (H.symm (inc z)).val
  have hf : Continuous f := continuous_subtype_val.comp (H.symm.continuous.comp hinc)
  have hfi : Function.Injective f :=
    Subtype.val_injective.comp (H.symm.injective.comp (fun _ _ h => Subtype.ext (congrArg (fun z : D.closedDisk => (z : Plane)) h)))
  have ho := (planar_invariance_of_domain _ isOpen_interior f hf hfi).isOpen_range
  have hs : range f ⊆ unitClosedDisk := fun _ ⟨z, hz⟩ => hz ▸ (H.symm (inc z)).property
  apply unitCircle_not_interior_closed hu
  apply interior_mono hs
  rw [ho.interior_eq]
  refine ⟨⟨D.map u,h⟩, ?_⟩
  change (H.symm ⟨D.map u, _⟩).val = u.val
  congr 1
  apply H.injective
  rw [H.apply_symm_apply]
  rfl

#print axioms JordanDisk.boundary_subset_closure_exterior

private theorem JordanDisk.inside_iff_on_connected_avoiding (D : JordanDisk)
    {S : Set Plane} (hc : IsPreconnected S) (ha : Disjoint S D.boundary)
    {a b : Plane} (haS : a ∈ S) (hbS : b ∈ S) :
    a ∈ D.openDisk ↔ b ∈ D.openDisk := by
  have hsub : D.openDisk ⊆ D.closedDisk := by
    rw [← D.closure_openDisk]
    exact subset_closure
  have hout {p : Plane} (hp : p ∈ S) (hn : p ∉ D.openDisk) :
      p ∉ D.closedDisk := by
    intro hd
    exact Set.disjoint_left.mp ha hp (by
      rw [D.boundary_eq_closed_sdiff_open]
      exact ⟨hd, hn⟩)
  constructor
  · intro hi
    by_contra hn
    exact D.connected_avoids_boundary_outside S hc ha ⟨b,hbS,hout hbS hn⟩ haS (hsub hi)
  · intro hi
    by_contra hn
    exact D.connected_avoids_boundary_outside S hc ha ⟨a,haS,hout haS hn⟩ hbS (hsub hi)

/-- A straight piece of boundary in a rectangle flips the side: its two
open half rectangles lie on opposite sides of the disk. -/
theorem JordanDisk.vertical_local_crossing (D : JordanDisk)
    {l t r b y u : ℝ} (hlt : l < t) (htr : t < r) (hby : b < y) (hyu : y < u)
    (hline : ∀ p ∈ (Ioo l r).prod (Ioo b u), p ∈ D.boundary ↔ p.1 = t)
    {a z : Plane} (ha : a ∈ (Ioo l t).prod (Ioo b u))
    (hz : z ∈ (Ioo t r).prod (Ioo b u)) :
    a ∈ D.openDisk ↔ z ∉ D.openDisk := by
  let L := (Ioo l t).prod (Ioo b u)
  let R := (Ioo t r).prod (Ioo b u)
  let B := (Ioo l r).prod (Ioo b u)
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have htB : (t,y) ∈ B := ⟨⟨hlt,htr⟩,hby,hyu⟩
  have htb := (hline (t,y) htB).mpr rfl
  have split {p : Plane} (hp : p ∈ B) (hn : p ∉ D.boundary) : p ∈ L ∨ p ∈ R := by
    rcases lt_trichotomy p.1 t with h | h | h
    · exact Or.inl ⟨⟨hp.1.1,h⟩, hp.2⟩
    · exact (hn ((hline p hp).mpr h)).elim
    · exact Or.inr ⟨⟨h,hp.1.2⟩, hp.2⟩
  have hdisL : Disjoint L D.boundary := by
    refine Set.disjoint_left.mpr fun p hp hb => hp.1.2.ne ?_
    exact (hline p ⟨⟨hp.1.1, hp.1.2.trans htr⟩, hp.2⟩).mp hb
  have hdisR : Disjoint R D.boundary := by
    refine Set.disjoint_left.mpr fun p hp hb => hp.1.1.ne ?_
    exact ((hline p ⟨⟨hlt.trans hp.1.1, hp.1.2⟩, hp.2⟩).mp hb).symm
  have hconnL : IsPreconnected L := ((convex_Ioo l t).prod (convex_Ioo b u)).isPreconnected
  have hconnR : IsPreconnected R := ((convex_Ioo t r).prod (convex_Ioo b u)).isPreconnected
  have hL {p : Plane} (hp : p ∈ L) : p ∈ D.openDisk ↔ a ∈ D.openDisk :=
    D.inside_iff_on_connected_avoiding hconnL hdisL hp ha
  have hR {p : Plane} (hp : p ∈ R) : p ∈ D.openDisk ↔ z ∈ D.openDisk :=
    D.inside_iff_on_connected_avoiding hconnR hdisR hp hz
  have hin : (t,y) ∈ closure D.openDisk := by
    rw [D.closure_openDisk]
    rw [D.boundary_eq_closed_sdiff_open] at htb
    exact htb.1
  have hout := D.boundary_subset_closure_exterior htb
  rw [mem_closure_iff] at hin hout
  obtain ⟨p,hpB,hp⟩ := hin B hB htB
  obtain ⟨q,hqB,hq⟩ := hout B hB htB
  have hpn : p ∉ D.boundary := by
    rw [D.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 hp
  have hqn : q ∉ D.boundary := by
    rw [D.boundary_eq_closed_sdiff_open]
    exact fun h => hq h.1
  have hqo : q ∉ D.openDisk := by
    intro h
    apply hq
    rw [← D.closure_openDisk]
    exact subset_closure h
  rcases split hpB hpn with hpL | hpR <;> rcases split hqB hqn with hqL | hqR
  · exact (hqo ((hL hqL).mpr ((hL hpL).mp hp))).elim
  · have hA := (hL hpL).mp hp
    have hZ := fun h => hqo ((hR hqR).mpr h)
    exact ⟨fun _ => hZ, fun _ => hA⟩
  · have hZ := (hR hpR).mp hp
    have hA := fun h => hqo ((hL hqL).mpr h)
    exact ⟨fun h => (hA h).elim, fun h => (h hZ).elim⟩
  · exact (hqo ((hR hqR).mpr ((hR hpR).mp hp))).elim

#print axioms JordanDisk.vertical_local_crossing
private theorem adj_four (x y : Vertex) (h : latticeAdj x y) :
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

private theorem horizontal (a b : ℝ) (p : Plane) :
    p ∈ segment ℝ (a,b) (a+1,b) ↔ a ≤ p.1 ∧ p.1 ≤ a+1 ∧ p.2 = b := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change u*a + v*(a+1) = p.1 at h1
    change u*b + v*b = p.2 at h2
    have heq : u = 1-v := by linarith
    rw [heq] at h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hl, hr, hp⟩
    refine ⟨1 - (p.1-a), p.1-a, by linarith, by linarith, by ring, ?_⟩
    apply Prod.ext
    · change (1 - (p.1-a))*a + (p.1-a)*(a+1) = p.1
      nlinarith
    · change (1 - (p.1-a))*b + (p.1-a)*b = p.2
      nlinarith

private theorem vertical (a b : ℝ) (p : Plane) :
    p ∈ segment ℝ (a,b) (a,b+1) ↔ b ≤ p.2 ∧ p.2 ≤ b+1 ∧ p.1 = a := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change u*a + v*a = p.1 at h1
    change u*b + v*(b+1) = p.2 at h2
    have heq : u = 1-v := by linarith
    rw [heq] at h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hl, hr, hp⟩
    refine ⟨1 - (p.2-b), p.2-b, by linarith, by linarith, by ring, ?_⟩
    apply Prod.ext
    · change (1 - (p.2-b))*a + (p.2-b)*a = p.1
      nlinarith
    · change (1 - (p.2-b))*b + (p.2-b)*(b+1) = p.2
      nlinarith


/-- A boundary edge crosses the open horizontal strip of the indicated lattice
row at this lattice column. Orientations of the same edge are identified. -/
def EndpointLatticeCircle.crossesCellSide (C : EndpointLatticeCircle) (i j : ℤ) : Prop :=
  ∃ k : Fin C.length,
    (C.vertex k = (i,j) ∧ C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k) = (i,j+1)) ∨
    (C.vertex k = (i,j+1) ∧ C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k) = (i,j))

private theorem int_of_strict_unit_window {m n : ℤ}
    (hl : (m:ℝ)-1 < (n:ℝ)) (hr : (n:ℝ) < (m:ℝ)+1) : n = m := by
  have hl' : m-1 < n := by exact_mod_cast hl
  have hr' : n < m+1 := by exact_mod_cast hr
  omega

private theorem no_int_in_unit_window {m n : ℤ}
    (hl : (m:ℝ) < (n:ℝ)) (hr : (n:ℝ) < (m:ℝ)+1) : False := by
  have hl' : m < n := by exact_mod_cast hl
  have hr' : n < m+1 := by exact_mod_cast hr
  omega

private theorem vertical_edge_row_col {i j a b : ℤ} {p : Plane}
    (hp : p ∈ (Ioo ((i:ℝ)-1) ((i:ℝ)+1)).prod (Ioo (j:ℝ) ((j:ℝ)+1)))
    (hv : p ∈ segment ℝ (endpointVertexPoint (a,b)) (endpointVertexPoint (a,b+1))) :
    a = i ∧ b = j ∧ p.1 = (i:ℝ) := by
  have hv' : p ∈ segment ℝ ((a:ℝ),(b:ℝ)) ((a:ℝ),(b:ℝ)+1) := by
    simpa [endpointVertexPoint] using hv
  obtain ⟨hb0,hb1,ha⟩ := (vertical _ _ _).mp hv'
  have hai : a = i := int_of_strict_unit_window (ha ▸ hp.1.1) (ha ▸ hp.1.2)
  have hbj : b = j := int_of_strict_unit_window (by linarith [hp.2.1]) (by linarith [hp.2.2])
  exact ⟨hai,hbj,hai ▸ ha⟩

private theorem horizontal_edge_absurd {i j a b : ℤ} {p : Plane}
    (hp : p ∈ (Ioo ((i:ℝ)-1) ((i:ℝ)+1)).prod (Ioo (j:ℝ) ((j:ℝ)+1)))
    (hh : p ∈ segment ℝ (endpointVertexPoint (a,b)) (endpointVertexPoint (a+1,b))) :
    False := by
  have hh' : p ∈ segment ℝ ((a:ℝ),(b:ℝ)) ((a:ℝ)+1,(b:ℝ)) := by
    simpa [endpointVertexPoint] using hh
  have heq := ((horizontal _ _ _).mp hh').2.2
  exact no_int_in_unit_window (heq ▸ hp.2.1) (heq ▸ hp.2.2)

/-- On an open row strip restricted to a two-unit window, the boundary is
exactly the vertical edge at the center column, if that edge occurs. -/
theorem EndpointLatticeCircle.boundary_in_cell_window (C : EndpointLatticeCircle)
    (i j : ℤ) (p : Plane)
    (hp : p ∈ (Ioo ((i:ℝ)-1) ((i:ℝ)+1)).prod (Ioo (j:ℝ) ((j:ℝ)+1))) :
    p ∈ C.disk.boundary ↔ p.1 = (i:ℝ) ∧ C.crossesCellSide i j := by
  rw [← C.trace_eq_boundary]
  constructor
  · rintro ⟨k,hk⟩
    let v := C.vertex k
    let w := C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k)
    change p ∈ segment ℝ (endpointVertexPoint v) (endpointVertexPoint w) at hk
    have hAdj : latticeAdj v w := C.adjacent k
    have hAdj' := adj_four v w hAdj
    have hAdj'' : w = (v.1 + 1, v.2) ∨ v = (w.1 + 1, w.2) ∨
        w = (v.1,v.2+1) ∨ v = (w.1,w.2+1) := by
      rcases hAdj' with h | h | h | h
      · exact Or.inl h
      · right; left; rw [h]; apply Prod.ext <;> simp
      · exact Or.inr (Or.inr (Or.inl h))
      · right; right; right; rw [h]; apply Prod.ext <;> simp
    rcases hAdj'' with h | h | h | h
    · exact (horizontal_edge_absurd hp (by simpa only [h] using hk)).elim
    · rw [segment_symm] at hk
      exact (horizontal_edge_absurd hp (by simpa only [h] using hk)).elim
    · have hk' : p ∈ segment ℝ (endpointVertexPoint (v.1,v.2)) (endpointVertexPoint (v.1,v.2+1)) := by
        simpa only [h, Prod.eta] using hk
      obtain ⟨hvi,hvj,hpi⟩ := vertical_edge_row_col hp hk'
      have hv : v = (i,j) := Prod.ext hvi hvj
      have hw : w = (i,j+1) := by simpa only [hvi,hvj] using h
      exact ⟨hpi,⟨k,Or.inl ⟨hv,hw⟩⟩⟩
    · rw [segment_symm] at hk
      have hk' : p ∈ segment ℝ (endpointVertexPoint (w.1,w.2)) (endpointVertexPoint (w.1,w.2+1)) := by
        simpa only [h, Prod.eta] using hk
      obtain ⟨hwi,hwj,hpi⟩ := vertical_edge_row_col hp hk'
      have hw : w = (i,j) := Prod.ext hwi hwj
      have hv : v = (i,j+1) := by simpa only [hwi,hwj] using h
      exact ⟨hpi,⟨k,Or.inr ⟨hv,hw⟩⟩⟩
  · rintro ⟨hx,k,hk⟩
    have hseg : p ∈ segment ℝ (endpointVertexPoint (i,j)) (endpointVertexPoint (i,j+1)) := by
      have h := (vertical (i:ℝ) (j:ℝ) p).mpr ⟨hp.2.1.le,hp.2.2.le,hx⟩
      simpa [endpointVertexPoint] using h
    rcases hk with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨k, by rwa [ha,hb]⟩
    · exact ⟨k, by rwa [ha,hb,segment_symm]⟩

#print axioms EndpointLatticeCircle.boundary_in_cell_window

/-- Centers of the unit square faces along the horizontal testing ray. -/
noncomputable def latticeFaceCenter (i j : ℤ) : Plane := ((i:ℝ)+1/2,(j:ℝ)+1/2)

open Classical in
/-- Consecutive centers lie on opposite sides exactly when the common
vertical edge occurs in the polygon. -/
theorem EndpointLatticeCircle.faceCenter_toggle (C : EndpointLatticeCircle)
    (i j : ℤ) :
    latticeFaceCenter i j ∈ C.disk.openDisk ↔
      if C.crossesCellSide (i+1) j then latticeFaceCenter (i+1) j ∉ C.disk.openDisk
      else latticeFaceCenter (i+1) j ∈ C.disk.openDisk := by
  classical
  let t : ℝ := ((i+1:ℤ):ℝ)
  let u : ℝ := (j:ℝ)
  have ht : t = (i:ℝ)+1 := by simp [t]
  have ha : latticeFaceCenter i j ∈ (Ioo (t-1) t).prod (Ioo u (u+1)) := by
    change (t-1 < (i:ℝ)+1/2 ∧ (i:ℝ)+1/2 < t) ∧
      (u < (j:ℝ)+1/2 ∧ (j:ℝ)+1/2 < u+1)
    rw [ht]
    dsimp [u]
    constructor <;> constructor <;> linarith
  have hz : latticeFaceCenter (i+1) j ∈ (Ioo t (t+1)).prod (Ioo u (u+1)) := by
    change (t < t+1/2 ∧ t+1/2 < t+1) ∧
      (u < (j:ℝ)+1/2 ∧ (j:ℝ)+1/2 < u+1)
    dsimp [u]
    constructor <;> constructor <;> linarith
  by_cases h : C.crossesCellSide (i+1) j
  · rw [if_pos h]
    apply C.disk.vertical_local_crossing (y := u+1/2) (by linarith) (by linarith)
      (by linarith) (by linarith) _ ha hz
    intro p hp
    rw [C.boundary_in_cell_window (i+1) j p hp]
    simp [h,ht]
  · rw [if_neg h]
    let B : Set Plane := (Ioo (t-1) (t+1)).prod (Ioo u (u+1))
    have hdis : Disjoint B C.disk.boundary := by
      refine Set.disjoint_left.mpr fun p hp hb => h ?_
      exact ((C.boundary_in_cell_window (i+1) j p hp).mp hb).2
    apply C.disk.inside_iff_on_connected_avoiding
      (((convex_Ioo (t-1) (t+1)).prod (convex_Ioo u (u+1))).isPreconnected) hdis
    · exact ⟨⟨ha.1.1, by have := ha.1.2; linarith⟩,ha.2⟩
    · exact ⟨⟨by have := hz.1.1; linarith,hz.1.2⟩,hz.2⟩

/-- Odd signed horizontal ray crossing count puts the central face center
strictly inside, provided the terminal center is outside. Both orientations
can be counted with absolute weight one, or using signs. -/
theorem EndpointLatticeCircle.faceCenter_mem_of_odd_ray (C : EndpointLatticeCircle)
    (i j : ℤ) (N : ℕ) (w : ℕ → ℤ)
    (hwt : ∀ k < N, w k = -1 ∨ w k = 0 ∨ w k = 1)
    (hcount : ∀ k < N, w k ≠ 0 ↔ C.crossesCellSide (i+(k:ℤ)+1) j)
    (hend : latticeFaceCenter (i+(N:ℤ)) j ∉ C.disk.openDisk)
    (hodd : Odd (∑ k ∈ Finset.range N, w k)) :
    latticeFaceCenter i j ∈ C.disk.openDisk := by
  classical
  let inside : ℕ → ℤ := fun k =>
    if latticeFaceCenter (i+(k:ℤ)) j ∈ C.disk.openDisk then 1 else 0
  have step (k : ℕ) (hk : k < N) :
      (inside k - inside (k+1) - w k) % 2 = 0 := by
    have htoggle := C.faceCenter_toggle (i+(k:ℤ)) j
    have hcast : i+((k+1:ℕ):ℤ) = i+(k:ℤ)+1 := by push_cast; ring
    dsimp only [inside]
    rw [hcast]
    by_cases hhit : C.crossesCellSide (i+(k:ℤ)+1) j
    · rw [if_pos hhit] at htoggle
      have hn := (hcount k hk).mpr hhit
      rcases hwt k hk with hw | hw | hw
      · by_cases hp : latticeFaceCenter (i+(k:ℤ)) j ∈ C.disk.openDisk
        · simp [hw,hp,htoggle.mp hp]
        · have hq := not_not.mp (mt htoggle.mpr hp)
          simp [hw,hp,hq]
      · exact (hn hw).elim
      · by_cases hp : latticeFaceCenter (i+(k:ℤ)) j ∈ C.disk.openDisk
        · simp [hw,hp,htoggle.mp hp]
        · have hq := not_not.mp (mt htoggle.mpr hp)
          simp [hw,hp,hq]
    · rw [if_neg hhit] at htoggle
      have hw := not_ne_iff.mp (mt (hcount k hk).mp hhit)
      by_cases hp : latticeFaceCenter (i+(k:ℤ)) j ∈ C.disk.openDisk
      · simp [hw,hp,htoggle.mp hp]
      · simp [hw,hp,mt htoggle.mpr hp]
  have hp (n : ℕ) (hn : n ≤ N) :
      (inside 0 - inside n - ∑ k ∈ Finset.range n, w k) % 2 = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := step n (by omega)
      have hi := ih (by omega)
      omega
  have h := hp N le_rfl
  by_contra h0
  have hz : inside 0 = 0 := by simp [inside,h0]
  have he : inside N = 0 := by simp [inside,hend]
  obtain ⟨a,ha⟩ := hodd
  rw [hz,he] at h
  omega

#print axioms EndpointLatticeCircle.faceCenter_toggle
#print axioms EndpointLatticeCircle.faceCenter_mem_of_odd_ray

/-- The maximum of the first coordinate of a Jordan disk is on its boundary. -/
theorem JordanDisk.closedDisk_fst_le_of_boundary (D : JordanDisk) (a : ℝ)
    (hbound : ∀ z ∈ D.boundary, z.1 ≤ a) :
    ∀ z ∈ D.closedDisk, z.1 ≤ a := by
  intro z hz
  obtain ⟨q,hq,hmax⟩ := D.closedDisk_isCompact.exists_isMaxOn ⟨z,hz⟩ continuous_fst.continuousOn
  have hqb : q ∈ D.boundary := by
    rw [D.boundary_eq_closed_sdiff_open]
    refine ⟨hq, ?_⟩
    intro hqo
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp D.openDisk_isOpen q hqo
    let p : Plane := (q.1 + ε/2,q.2)
    have hp : p ∈ Metric.ball q ε := by
      simp only [p,Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,add_sub_cancel_left,sub_self,
        abs_zero]
      rw [abs_of_pos (by positivity)]
      constructor <;> linarith
    have hpc : p ∈ D.closedDisk := by
      rw [← D.closure_openDisk]
      exact subset_closure (hball hp)
    have hh : p.1 ≤ q.1 := hmax hpc
    dsimp [p] at hh
    linarith
  exact (hmax hz).trans (hbound q hqb)

#print axioms JordanDisk.closedDisk_fst_le_of_boundary
end Q23.Repair
