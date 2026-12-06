import RepairUniformSupplyPortIsolation
import RepairCircleArc

open Set

namespace Q23.Repair

/-- Integer measured coordinate in the chosen positive coarse direction. -/
def uniformSupplyLongInt (dir : Fin 2) (v : Vertex) : ℤ :=
  if dir.val = 0 then v.1 else v.2

theorem uniformSupply_long_real (dir : Fin 2) (v : Vertex) :
    longCoordinate dir (endpointVertexPoint v) = (uniformSupplyLongInt dir v : ℝ) := by
  by_cases h : dir.val = 0 <;> simp [longCoordinate,endpointVertexPoint,uniformSupplyLongInt,h]

private theorem uniformSupply_walk_coordinate_step {v : Vertex} {m : ℕ}
    (P : SAW v m) (dir : Fin 2) (i : Fin m) :
    |uniformSupplyLongInt dir (P.vertices i.castSucc) -
      uniformSupplyLongInt dir (P.vertices i.succ)| ≤ (1:ℤ) := by
  have h := P.adjacent i
  unfold latticeAdj at h
  unfold uniformSupplyLongInt
  split
  · have hh : Int.natAbs ((P.vertices i.castSucc).1 - (P.vertices i.succ).1) ≤ 1 := by omega
    have hc : (Int.natAbs ((P.vertices i.castSucc).1 - (P.vertices i.succ).1) : ℤ) ≤ 1 := by exact_mod_cast hh
    exact Int.natCast_natAbs _ ▸ hc
  · have hh : Int.natAbs ((P.vertices i.castSucc).2 - (P.vertices i.succ).2) ≤ 1 := by omega
    have hc : (Int.natAbs ((P.vertices i.castSucc).2 - (P.vertices i.succ).2) : ℤ) ≤ 1 := by exact_mod_cast hh
    exact Int.natCast_natAbs _ ▸ hc

/-- First actual crossing of a lattice coordinate level, from locally left
of that level. Every earlier vertex remains on the original side. -/
theorem uniformSupply_first_level {v : Vertex} {m : ℕ}
    (P : SAW v m) (dir : Fin 2) (a b : Fin (m+1)) (ab : a.val < b.val)
    (z : ℤ) (ha : uniformSupplyLongInt dir (P.vertices a) < z)
    (hb : z ≤ uniformSupplyLongInt dir (P.vertices b)) :
    ∃ c : Fin (m+1), a.val < c.val ∧ c.val ≤ b.val ∧
      uniformSupplyLongInt dir (P.vertices c) = z ∧
      (∀ k : Fin (m+1), a.val ≤ k.val → k.val < c.val →
        uniformSupplyLongInt dir (P.vertices k) < z) := by
  classical
  let S := Finset.univ.filter (fun k : Fin (m+1) =>
    a.val ≤ k.val ∧ k.val ≤ b.val ∧ z ≤ uniformSupplyLongInt dir (P.vertices k))
  have hS : S.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab.le,le_rfl,hb⟩⟩
  let c := S.min' hS
  obtain ⟨hca,hcb,hcz⟩ := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hac : a.val < c.val := by
    by_contra! hh
    have he : a = c := Fin.ext (by omega)
    exact (not_le_of_gt ha) (he.symm ▸ hcz)
  have hbefore (k : Fin (m+1)) (hk : a.val ≤ k.val) (hkc : k.val < c.val) :
      uniformSupplyLongInt dir (P.vertices k) < z := by
    by_contra! h
    exact Nat.not_le_of_lt hkc (S.min'_le k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,by omega,h⟩))
  let k : Fin m := ⟨c.val-1,by have := c.isLt; omega⟩
  have hk : k.succ = c := Fin.ext (by change c.val-1+1 = c.val; omega)
  have hkb := hbefore k.castSucc (by change a.val ≤ c.val-1; omega)
    (by change c.val-1 < c.val; omega)
  have hstep := abs_le.mp (uniformSupply_walk_coordinate_step P dir k)
  rw [hk] at hstep
  change z ≤ uniformSupplyLongInt dir (P.vertices c) at hcz
  exact ⟨c,hac,hcb,by omega,hbefore⟩

/-- Last actual crossing of a lattice coordinate level, ending locally to
its right. Every later vertex remains on the terminal side. -/
theorem uniformSupply_last_level {v : Vertex} {m : ℕ}
    (P : SAW v m) (dir : Fin 2) (a b : Fin (m+1)) (ab : a.val < b.val)
    (z : ℤ) (ha : uniformSupplyLongInt dir (P.vertices a) ≤ z)
    (hb : z < uniformSupplyLongInt dir (P.vertices b)) :
    ∃ c : Fin (m+1), a.val ≤ c.val ∧ c.val < b.val ∧
      uniformSupplyLongInt dir (P.vertices c) = z ∧
      (∀ k : Fin (m+1), c.val < k.val → k.val ≤ b.val →
        z < uniformSupplyLongInt dir (P.vertices k)) := by
  classical
  let S := Finset.univ.filter (fun k : Fin (m+1) =>
    a.val ≤ k.val ∧ k.val ≤ b.val ∧ uniformSupplyLongInt dir (P.vertices k) ≤ z)
  have hS : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,ab.le,ha⟩⟩
  let c := S.max' hS
  obtain ⟨hca,hcb,hcz⟩ := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hcb' : c.val < b.val := by
    by_contra! hh
    have he : b = c := Fin.ext (by omega)
    exact (not_le_of_gt hb) (he.symm ▸ hcz)
  have hafter (k : Fin (m+1)) (hkc : c.val < k.val) (hk : k.val ≤ b.val) :
      z < uniformSupplyLongInt dir (P.vertices k) := by
    by_contra! h
    exact Nat.not_le_of_lt hkc (S.le_max' k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,hk,h⟩))
  let k : Fin m := ⟨c.val,by have := b.isLt; omega⟩
  have hk : k.castSucc = c := Fin.ext rfl
  have hka := hafter k.succ (by change c.val < c.val+1; omega)
    (by change c.val+1 ≤ b.val; omega)
  have hstep := abs_le.mp (uniformSupply_walk_coordinate_step P dir k)
  rw [hk] at hstep
  change uniformSupplyLongInt dir (P.vertices c) ≤ z at hcz
  exact ⟨c,hca,hcb',by omega,hafter⟩

private theorem uniformSupply_section_subset {v : Vertex} {m : ℕ} (P : SAW v m)
    {a b c d : ℕ} (hac : a ≤ c) (hdb : d ≤ b) :
    endpointWalkSection P c d ⊆ endpointWalkSection P a b := by
  intro p hp
  rcases hp with ⟨i,hi₁,hi₂,hi₃⟩ | ⟨i,hi₁,hi₂,hi₃⟩
  · exact Or.inl ⟨i,hac.trans hi₁,hi₂.trans hdb,hi₃⟩
  · exact Or.inr ⟨i,hac.trans hi₁,hi₂.trans_le hdb,hi₃⟩

private theorem uniformSupply_section_long_range {v : Vertex} {m : ℕ} (P : SAW v m)
    (dir : Fin 2) (i j : Fin (m+1)) (lo hi : ℝ)
    (hb : ∀ k : Fin (m+1), i.val ≤ k.val → k.val ≤ j.val →
      lo ≤ longCoordinate dir (endpointVertexPoint (P.vertices k)) ∧
      longCoordinate dir (endpointVertexPoint (P.vertices k)) ≤ hi) :
    ∀ z ∈ endpointWalkSection P i.val j.val, lo ≤ longCoordinate dir z ∧ longCoordinate dir z ≤ hi := by
  intro z hz
  rcases hz with ⟨k,hki,hkj,rfl⟩ | ⟨k,hki,hkj,hz⟩
  · exact hb _ hki hkj
  · have h₁ := hb k.castSucc hki hkj.le
    have h₂ := hb k.succ (by change i.val ≤ k.val+1; omega)
      (by change k.val+1 ≤ j.val; omega)
    obtain ⟨a,b,ha,hbb,hab,he⟩ := hz
    have heq : a * longCoordinate dir (endpointVertexPoint (P.vertices k.castSucc)) +
        b * longCoordinate dir (endpointVertexPoint (P.vertices k.succ)) = longCoordinate dir z := by
      by_cases hd : dir.val = 0
      · simp only [longCoordinate,hd,if_true]
        exact congrArg Prod.fst he
      · simp only [longCoordinate,hd,if_false]
        exact congrArg Prod.snd he
    constructor
    · calc
        lo = a*lo+b*lo := by rw [← add_mul,hab,one_mul]
        _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha)
          (mul_le_mul_of_nonneg_left h₂.1 hbb)).trans_eq heq
    · calc
        _ = _ := heq.symm
        _ ≤ a*hi+b*hi := add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha)
          (mul_le_mul_of_nonneg_left h₂.2 hbb)
        _ = hi := by rw [← add_mul,hab,one_mul]

private theorem uniformSupply_corridor_far_coords (p : Vertex) (L : ℕ) (dir : Fin 2) :
    uniformSupplyLongInt dir (uniformSupplyCorridorEnd p L dir) =
      uniformSupplyLongInt dir p + 20*(L:ℤ) ∧
    transverseCoordinate dir (endpointVertexPoint (uniformSupplyCorridorEnd p L dir)) =
      transverseCoordinate dir (endpointVertexPoint p) := by
  by_cases h : dir.val = 0 <;>
    simp [uniformSupplyCorridorEnd,uniformSupplyLongInt,endpointVertexPoint,transverseCoordinate,h]

private theorem uniformSupply_box_long {p : Plane} {z : Plane} {R : ℝ}
    (dir : Fin 2) (h : z ∈ geometricBox p R) :
    |longCoordinate dir z - longCoordinate dir p| ≤ R := by
  by_cases hd : dir.val = 0
  · simpa [longCoordinate,hd] using h.1
  · simpa [longCoordinate,hd] using h.2

private theorem uniformSupply_box_of_long_transverse {p z : Plane} {R : ℝ}
    (dir : Fin 2) (h₁ : |longCoordinate dir z - longCoordinate dir p| ≤ R)
    (h₂ : |transverseCoordinate dir z - transverseCoordinate dir p| ≤ R) :
    z ∈ geometricBox p R := by
  by_cases hd : dir.val = 0
  · exact ⟨by simpa [longCoordinate,hd] using h₁,by simpa [transverseCoordinate,hd] using h₂⟩
  · exact ⟨by simpa [transverseCoordinate,hd] using h₂,by simpa [longCoordinate,hd] using h₁⟩

/-- Each actual trimmed corridor provides both compass tails. The positive
tail begins at the source port and reaches +3L from its source site; the
negative tail, read backwards, begins at the destination port and reaches
-3L from the destination site. Whole segment traces stay inside the two
respective radius-3L squares. -/
theorem uniformSupply_fixed_compass_tails {ω L p dir}
    (hL : 1 ≤ L)
    (A : UniformSupplyChosenCircle ω L p)
    (B : UniformSupplyChosenCircle ω L (uniformSupplyCorridorEnd p L dir))
    (C : UniformSupplyChosenConnector ω L p dir A.circle B.circle) :
    ∃ q r : Fin (C.length+1),
    C.s.val < q.val ∧ q.val ≤ C.t.val ∧ C.s.val ≤ r.val ∧ r.val < C.t.val ∧
    longCoordinate dir (endpointVertexPoint (C.walk.vertices q)) =
      longCoordinate dir (endpointVertexPoint p) + 3*(L:ℝ) ∧
    longCoordinate dir (endpointVertexPoint (C.walk.vertices r)) =
      longCoordinate dir (endpointVertexPoint (uniformSupplyCorridorEnd p L dir)) - 3*(L:ℝ) ∧
    endpointWalkSection C.walk C.s.val q.val ⊆ geometricBox (endpointVertexPoint p) (3*(L:ℝ)) ∧
    endpointWalkSection C.walk r.val C.t.val ⊆
      geometricBox (endpointVertexPoint (uniformSupplyCorridorEnd p L dir)) (3*(L:ℝ)) := by
  let p₁ := uniformSupplyCorridorEnd p L dir
  let z₀ := uniformSupplyLongInt dir p
  let z₁ := uniformSupplyLongInt dir p₁
  let z (k : Fin (C.length+1)) := uniformSupplyLongInt dir (C.walk.vertices k)
  have hz₁ : z₁ = z₀ + 20*(L:ℤ) := (uniformSupply_corridor_far_coords p L dir).1
  have htr := (uniformSupply_corridor_far_coords p L dir).2
  have hLz : (1:ℤ) ≤ L := by exact_mod_cast hL
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl : endpointVertexPoint (C.walk.vertices C.s) ∈ A.circle.disk.closedDisk := by
    have hl' : endpointVertexPoint (C.walk.vertices C.s) ∈
        endpointWalkSection C.walk C.s.val C.t.val ∩ A.circle.disk.closedDisk := by rw [C.left_contact]; rfl
    exact hl'.2
  have hr : endpointVertexPoint (C.walk.vertices C.t) ∈ B.circle.disk.closedDisk := by
    have hr' : endpointVertexPoint (C.walk.vertices C.t) ∈
        endpointWalkSection C.walk C.s.val C.t.val ∩ B.circle.disk.closedDisk := by rw [C.right_contact]; rfl
    exact hr'.2
  have hsl := uniformSupply_box_long dir (uniformSupply_disk_subset_box A.circle.disk _ _ A.outer hl)
  have htl := uniformSupply_box_long dir (uniformSupply_disk_subset_box B.circle.disk _ _ B.outer hr)
  simp only [uniformSupply_long_real] at hsl htl
  change |(z C.s:ℝ)-(z₀:ℝ)| ≤ 2*(L:ℝ) at hsl
  change |(z C.t:ℝ)-(z₁:ℝ)| ≤ 2*(L:ℝ) at htl
  have hslz : |z C.s - z₀| ≤ 2*(L:ℤ) := by exact_mod_cast hsl
  have htlz : |z C.t - z₁| ≤ 2*(L:ℤ) := by exact_mod_cast htl
  have hSu := (abs_le.mp hslz).2
  have hTd := (abs_le.mp htlz).1
  obtain ⟨q,hqs,hqt,hql,hq⟩ := uniformSupply_first_level C.walk dir C.s C.t C.st
    (z₀+3*(L:ℤ)) (by change z C.s < _; omega)
    (by change _ ≤ z C.t; omega)
  obtain ⟨r,hrs,hrt,hrl,hr⟩ := uniformSupply_last_level C.walk dir C.s C.t C.st
    (z₁-3*(L:ℤ)) (by change z C.s ≤ _; omega)
    (by change _ < z C.t; omega)
  have hfar : longCoordinate dir (endpointVertexPoint p₁) =
      longCoordinate dir (endpointVertexPoint p)+20*(L:ℝ) := by
    simp only [uniformSupply_long_real]
    exact_mod_cast hz₁
  have hqlevel : longCoordinate dir (endpointVertexPoint (C.walk.vertices q)) =
      longCoordinate dir (endpointVertexPoint p)+3*(L:ℝ) := by
    simp only [uniformSupply_long_real]
    exact_mod_cast hql
  have hrlevel : longCoordinate dir (endpointVertexPoint (C.walk.vertices r)) =
      longCoordinate dir (endpointVertexPoint p₁)-3*(L:ℝ) := by
    simp only [uniformSupply_long_real]
    exact_mod_cast hrl
  refine ⟨q,r,hqs,hqt,hrs,hrt,hqlevel,hrlevel,?_,?_⟩
  · have hsub := uniformSupply_section_subset C.walk (le_refl C.s.val) hqt
    have hlong := uniformSupply_section_long_range C.walk dir C.s q
      (longCoordinate dir (endpointVertexPoint p))
      (longCoordinate dir (endpointVertexPoint p)+3*(L:ℝ)) (by
        intro k hk hk'
        have hcorr := C.in_corridor (Or.inl ⟨k,hk,hk'.trans hqt,rfl⟩)
        refine ⟨hcorr.1,?_⟩
        by_cases he : k = q
        · subst k
          exact hqlevel.le
        · have hlt : k.val < q.val := lt_of_le_of_ne hk' (fun h => he (Fin.ext h))
          simp only [uniformSupply_long_real]
          exact_mod_cast (hq k hk hlt).le)
    intro y hy
    have hhy := hlong y hy
    have hcorr := C.in_corridor (hsub hy)
    apply uniformSupply_box_of_long_transverse dir
    · exact abs_le.mpr ⟨by linarith [hhy.1],by linarith [hhy.2]⟩
    · exact hcorr.2.2.trans (by linarith)
  · have hsub := uniformSupply_section_subset C.walk hrs (le_refl C.t.val)
    have hlong := uniformSupply_section_long_range C.walk dir r C.t
      (longCoordinate dir (endpointVertexPoint p₁)-3*(L:ℝ))
      (longCoordinate dir (endpointVertexPoint p₁)) (by
        intro k hk hk'
        have hcorr := C.in_corridor (Or.inl ⟨k,hrs.trans hk,hk',rfl⟩)
        refine ⟨?_,hfar.symm ▸ hcorr.2.1⟩
        by_cases he : k = r
        · subst k
          exact hrlevel.ge
        · have hlt : r.val < k.val := lt_of_le_of_ne hk (fun h => he (Fin.ext h.symm))
          simp only [uniformSupply_long_real]
          exact_mod_cast (hr k hlt hk').le)
    intro y hy
    have hhy := hlong y hy
    have hcorr := C.in_corridor (hsub hy)
    apply uniformSupply_box_of_long_transverse dir
    · exact abs_le.mpr ⟨by linarith [hhy.1],by linarith [hhy.2]⟩
    · rw [htr]
      exact hcorr.2.2.trans (by linarith)

/-- The full polygonal trace is path-connected, including for a zero-step walk.
This is proved by adding the actual closed edge segments in index order. -/
theorem uniformSupply_trace_pathConnected {s : Vertex} {n : ℕ} (γ : SAW s n) :
    IsPathConnected (endpointWalkTrace γ) := by
  have H : ∀ b : ℕ, b ≤ n → IsPathConnected (endpointWalkSection γ 0 b) := by
    intro b hb
    induction b with
    | zero =>
      have hzero : endpointWalkSection γ 0 0 = {endpointVertexPoint (γ.vertices 0)} := by
        ext p
        constructor
        · intro hp
          rcases hp with ⟨i, _, hi, rfl⟩ | ⟨i, _, hi, _⟩
          · have h : i = 0 := Fin.ext (by change i.val = 0; omega)
            simp [h]
          · omega
        · intro hp
          have hp' : p = endpointVertexPoint (γ.vertices 0) := by simpa using hp
          left
          exact ⟨0, by simp, by simp, hp'⟩
      rw [hzero]
      exact isPathConnected_singleton _
    | succ b ih =>
      have hbn : b < n := by omega
      let i : Fin n := ⟨b, hbn⟩
      have hstep : endpointWalkSection γ 0 (b + 1) = endpointWalkSection γ 0 b ∪
          segment ℝ (endpointVertexPoint (γ.vertices i.castSucc))
            (endpointVertexPoint (γ.vertices i.succ)) := by
        ext p
        constructor
        · intro hp
          rcases hp with ⟨j, hj0, hj, rfl⟩ | ⟨j, hj0, hj, hp⟩
          · by_cases h : j.val ≤ b
            · left; exact Or.inl ⟨j, hj0, h, rfl⟩
            · right
              have heq : j = i.succ := by apply Fin.ext; simp [i]; omega
              rw [heq]
              exact right_mem_segment ℝ _ _
          · by_cases h : j.val < b
            · left; exact Or.inr ⟨j, hj0, h, hp⟩
            · right
              have heq : j = i := by apply Fin.ext; simp [i]; omega
              simpa only [heq] using hp
        · rintro (hp | hp)
          · rcases hp with ⟨j, hj0, hj, hp⟩ | ⟨j, hj0, hj, hp⟩
            · exact Or.inl ⟨j, hj0, by omega, hp⟩
            · exact Or.inr ⟨j, hj0, by omega, hp⟩
          · right
            exact ⟨i, by simp, by simp [i], hp⟩
      rw [hstep]
      refine (ih (by omega)).union ((convex_segment _ _).isPathConnected ⟨_,left_mem_segment ℝ _ _⟩) ?_
      refine ⟨endpointVertexPoint (γ.vertices i.castSucc), ?_,left_mem_segment ℝ _ _⟩
      left
      exact ⟨i.castSucc, by simp, by simp [i], rfl⟩
  exact H n le_rfl

/-- Actual compass tail supported on the original chosen connector. The
target is its first encounter with the appropriate side when leaving the
port (the last encounter in the default orientation for an incoming edge). -/
structure UniformSupplyCompassTail {ω x L V} (N : UniformSupplyPortNetwork ω x L V)
    (e : UniformSupplyPatchEdge V × Bool) where
  endVertex : Vertex
  trace : Set Plane
  trace_connected : IsPathConnected trace
  port_mem : endpointVertexPoint (N.port e) ∈ trace
  end_mem : endpointVertexPoint endVertex ∈ trace
  trace_sub : trace ⊆ (N.connector e.1).trace
  in_square : trace ⊆ geometricBox
    (endpointVertexPoint (uniformSupplySite L x (UniformSupplyPatchEdge.portSite e).val)) (3*(L:ℝ))
  end_on_side : longCoordinate e.1.val.2 (endpointVertexPoint endVertex) =
    longCoordinate e.1.val.2
      (endpointVertexPoint (uniformSupplySite L x (UniformSupplyPatchEdge.portSite e).val)) +
      (if e.2 then -(3*(L:ℝ)) else 3*(L:ℝ))

private theorem uniformSupply_section_pathConnected {v : Vertex} {m : ℕ}
    (P : SAW v m) (a b : Fin (m+1)) (h : a.val ≤ b.val) :
    IsPathConnected (endpointWalkSection P a.val b.val) := by
  rw [← (uniformSupply_saw_interval_support P a b h).2.2.2]
  exact uniformSupply_trace_pathConnected _

private theorem uniformSupply_compass_circle_transport {ω L p q}
    (h : p = q) (B : UniformSupplyChosenCircle ω L q) :
    (h.symm ▸ B : UniformSupplyChosenCircle ω L p).circle = B.circle := by
  cases h
  rfl

/-- Applied on the coherent network, these are genuine tails for all incident
directions wherever the corresponding coarse edges are present. -/
theorem UniformSupplyPortNetwork.compass_tail_exists {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (hL : 1 ≤ L)
    (e : UniformSupplyPatchEdge V × Bool) : Nonempty (UniformSupplyCompassTail N e) := by
  obtain ⟨e,b⟩ := e
  let C := N.connector e
  let A := N.circle e.start
  have he : uniformSupplyCorridorEnd (uniformSupplySite L x e.val.1) L e.val.2 =
      uniformSupplySite L x e.finish.val :=
    uniformSupply_site_unitEnd x e.val.1 L e.val.2
  let B : UniformSupplyChosenCircle ω L
      (uniformSupplyCorridorEnd (uniformSupplySite L x e.val.1) L e.val.2) :=
    he.symm ▸ N.circle e.finish
  have hB : B.circle = (N.circle e.finish).circle := uniformSupply_compass_circle_transport he _
  let TailExists (B' : EndpointLatticeCircle)
      (C' : UniformSupplyChosenConnector ω L (uniformSupplySite L x e.val.1)
        e.val.2 (N.circle e.start).circle B') : Prop :=
    ∃ q r : Fin (C'.length+1),
      C'.s.val < q.val ∧ q.val ≤ C'.t.val ∧ C'.s.val ≤ r.val ∧ r.val < C'.t.val ∧
      longCoordinate e.val.2 (endpointVertexPoint (C'.walk.vertices q)) =
        longCoordinate e.val.2 (endpointVertexPoint (uniformSupplySite L x e.val.1)) + 3*(L:ℝ) ∧
      longCoordinate e.val.2 (endpointVertexPoint (C'.walk.vertices r)) =
        longCoordinate e.val.2 (endpointVertexPoint (uniformSupplySite L x e.finish.val)) - 3*(L:ℝ) ∧
      endpointWalkSection C'.walk C'.s.val q.val ⊆
        geometricBox (endpointVertexPoint (uniformSupplySite L x e.val.1)) (3*(L:ℝ)) ∧
      endpointWalkSection C'.walk r.val C'.t.val ⊆
        geometricBox (endpointVertexPoint (uniformSupplySite L x e.finish.val)) (3*(L:ℝ))
  have hh (B' : EndpointLatticeCircle) (hB' : B.circle = B')
      (C' : UniformSupplyChosenConnector ω L (uniformSupplySite L x e.val.1)
        e.val.2 (N.circle e.start).circle B') : TailExists B' C' := by
    subst B'
    simpa only [TailExists,UniformSupplyPatchEdge.start,he] using uniformSupply_fixed_compass_tails hL A B C'
  have hext := hh _ hB C
  obtain ⟨q,r,hq₁,hq₂,hr₁,hr₂,hq,hr,hqbox,hrbox⟩ := hext
  cases b
  · refine ⟨⟨C.walk.vertices q, endpointWalkSection C.walk C.s.val q.val,
        uniformSupply_section_pathConnected C.walk C.s q hq₁.le,
        Or.inl ⟨C.s,le_rfl,hq₁.le,rfl⟩,Or.inl ⟨q,hq₁.le,le_rfl,rfl⟩,?_,hqbox,hq⟩⟩
    exact uniformSupply_section_subset C.walk le_rfl hq₂
  · refine ⟨⟨C.walk.vertices r, endpointWalkSection C.walk r.val C.t.val,
        uniformSupply_section_pathConnected C.walk r C.t hr₂.le,
        Or.inl ⟨C.t,hr₂.le,le_rfl,rfl⟩,Or.inl ⟨r,le_rfl,hr₂.le,rfl⟩,?_,hrbox,?_⟩⟩
    · exact uniformSupply_section_subset C.walk hr₁ le_rfl
    · change _ = _ + -(3*(L:ℝ))
      rw [sub_eq_add_neg] at hr
      exact hr

/-- All tails on distinct chosen corridors are disjoint. In particular
the four compass tails at a given site separate outside that site's tree. -/
theorem UniformSupplyCompassTail.disjoint {ω x L V}
    {N : UniformSupplyPortNetwork ω x L V} (hL : 1 ≤ L)
    {e f : UniformSupplyPatchEdge V × Bool} (hne : e.1 ≠ f.1)
    (P : UniformSupplyCompassTail N e) (Q : UniformSupplyCompassTail N f) :
    Disjoint P.trace Q.trace :=
  (N.connectors_disjoint hL e.1 f.1 hne).mono P.trace_sub Q.trace_sub

/-- Contact with the site's closed disk is precisely the single actual port;
all other tail points avoid that closed disk, not just the circle edges. -/
theorem UniformSupplyCompassTail.contact {ω x L V}
    {N : UniformSupplyPortNetwork ω x L V} (hL : 1 ≤ L)
    {e : UniformSupplyPatchEdge V × Bool} (P : UniformSupplyCompassTail N e) :
    P.trace ∩ (N.circle (UniformSupplyPatchEdge.portSite e)).circle.disk.closedDisk =
      {endpointVertexPoint (N.port e)} := by
  obtain ⟨e,b⟩ := e
  have he : e.start ≠ e.finish := by
    intro h
    have hv : e.val.1 = uniformSupplyUnitEnd e.val.1 e.val.2 := congrArg Subtype.val h
    by_cases hd : e.val.2.val = 0
    · have h := congrArg Prod.fst hv
      simp only [uniformSupplyUnitEnd,hd,if_true] at h
      omega
    · have h := congrArg Prod.snd hv
      simp only [uniformSupplyUnitEnd,hd,if_false] at h
      omega
  have hh := N.connector_disk_intersection hL e (UniformSupplyPatchEdge.portSite (e,b))
  have hbig : (N.connector e).trace ∩ (N.circle (UniformSupplyPatchEdge.portSite (e,b))).circle.disk.closedDisk =
      {endpointVertexPoint (N.port (e,b))} := by
    cases b
    · simpa [UniformSupplyPatchEdge.portSite,he] using hh
    · simpa [UniformSupplyPatchEdge.portSite,he.symm] using hh
  apply Set.Subset.antisymm
  · intro p hp
    exact hbig ▸ (show p ∈ (N.connector e).trace ∩ _ from ⟨P.trace_sub hp.1,hp.2⟩)
  · intro p hp
    have heq : p = endpointVertexPoint (N.port (e,b)) := hp
    subst p
    exact ⟨P.port_mem,(hbig.symm ▸ (show endpointVertexPoint (N.port (e,b)) ∈
      ({endpointVertexPoint (N.port (e,b))} : Set Plane) from rfl)).2⟩

private def uniformSupplyComplex (p : Plane) : ℂ := (p.1:ℂ) + (p.2:ℂ) * Complex.I

private theorem uniformSupplyComplex_continuous : Continuous uniformSupplyComplex := by
  unfold uniformSupplyComplex
  fun_prop

private theorem uniformSupplyComplex_fst (p : Plane) : (uniformSupplyComplex p).re = p.1 := by
  simp [uniformSupplyComplex,Complex.mul_re]

private theorem uniformSupplyComplex_snd (p : Plane) : (uniformSupplyComplex p).im = p.2 := by
  simp [uniformSupplyComplex,Complex.mul_im]

/-- Point-set form of the physical square crossing theorem, for two chosen
path-connected traces connecting opposite pairs of sides. -/
theorem uniformSupply_square_joined_cross {z pW pE pS pN : Plane} {R : ℝ}
    (hR : 0 < R) (S T : Set Plane)
    (hS : JoinedIn S pW pE) (hT : JoinedIn T pS pN)
    (hSb : S ⊆ geometricBox z R) (hTb : T ⊆ geometricBox z R)
    (hW : pW.1 - z.1 = -R) (hE : pE.1 - z.1 = R)
    (hSouth : pS.2 - z.2 = -R) (hNorth : pN.2 - z.2 = R) :
    (S ∩ T).Nonempty := by
  obtain ⟨f,hf⟩ := hS.map uniformSupplyComplex_continuous
  obtain ⟨g,hg⟩ := hT.map uniformSupplyComplex_continuous
  have hSb' (t : UnitInterval) :
      |(f t).re - (uniformSupplyComplex z).re| ≤ R ∧
      |(f t).im - (uniformSupplyComplex z).im| ≤ R := by
    obtain ⟨a,ha,he⟩ := hf t
    rw [← he]
    simpa only [uniformSupplyComplex_fst,uniformSupplyComplex_snd,geometricBox,Set.mem_setOf_eq] using hSb ha
  have hTb' (t : UnitInterval) :
      |(g t).re - (uniformSupplyComplex z).re| ≤ R ∧
      |(g t).im - (uniformSupplyComplex z).im| ≤ R := by
    obtain ⟨a,ha,he⟩ := hg t
    rw [← he]
    simpa only [uniformSupplyComplex_fst,uniformSupplyComplex_snd,geometricBox,Set.mem_setOf_eq] using hTb ha
  obtain ⟨q,⟨s,hs⟩,⟨t,ht⟩⟩ := uniformSupply_square_paths_intersect hR f g hSb' hTb'
    (by simpa only [uniformSupplyComplex_fst] using hW)
    (by simpa only [uniformSupplyComplex_fst] using hE)
    (by simpa only [uniformSupplyComplex_snd] using hSouth)
    (by simpa only [uniformSupplyComplex_snd] using hNorth)
  obtain ⟨a,ha,hea⟩ := hf s
  obtain ⟨b,hb,heb⟩ := hg t
  have he : uniformSupplyComplex a = uniformSupplyComplex b := hea.trans (hs.trans ht.symm) |>.trans heb.symm
  have hab : a = b := Prod.ext
    (by simpa only [uniformSupplyComplex_fst] using congrArg Complex.re he)
    (by simpa only [uniformSupplyComplex_snd] using congrArg Complex.im he)
  exact ⟨a,ha,hab ▸ hb⟩

/-- Oppositely attached routes in the local tree must intersect: concatenate
their disjoint compass tails to the four physical square sides, use square
crossing, then rule out all intersection points on tails. The tree routes
are their whole physical traces, not just their index or vertex supports. -/
theorem uniformSupply_opposite_routes_meet {z pW pE pS pN rW rE rS rN : Plane} {R : ℝ}
    (hR : 0 < R) (D : JordanDisk)
    (hD : D.closedDisk ⊆ geometricBox z R)
    (W E S N H V : Set Plane)
    (hW : JoinedIn W rW pW) (hE : JoinedIn E rE pE)
    (hS : JoinedIn S rS pS) (hN : JoinedIn N rN pN)
    (hH : JoinedIn H rW rE) (hV : JoinedIn V rS rN)
    (hWb : W ⊆ geometricBox z R) (hEb : E ⊆ geometricBox z R)
    (hSb : S ⊆ geometricBox z R) (hNb : N ⊆ geometricBox z R)
    (hHd : H ⊆ D.closedDisk) (hVd : V ⊆ D.closedDisk)
    (hWc : W ∩ D.closedDisk = {rW}) (hEc : E ∩ D.closedDisk = {rE})
    (hSc : S ∩ D.closedDisk = {rS}) (hNc : N ∩ D.closedDisk = {rN})
    (hWS : Disjoint W S) (hWN : Disjoint W N)
    (hES : Disjoint E S) (hEN : Disjoint E N)
    (hw : pW.1 - z.1 = -R) (he : pE.1 - z.1 = R)
    (hs : pS.2 - z.2 = -R) (hn : pN.2 - z.2 = R) :
    (H ∩ V).Nonempty := by
  have hhor : JoinedIn (W ∪ H ∪ E) pW pE :=
    ((hW.symm.mono (subset_union_left.trans subset_union_left)).trans
      (hH.mono (subset_union_right.trans subset_union_left))).trans (hE.mono subset_union_right)
  have hver : JoinedIn (S ∪ V ∪ N) pS pN :=
    ((hS.symm.mono (subset_union_left.trans subset_union_left)).trans
      (hV.mono (subset_union_right.trans subset_union_left))).trans (hN.mono subset_union_right)
  have hportW : rW ∈ H := hH.source_mem
  have hportE : rE ∈ H := hH.target_mem
  have hportS : rS ∈ V := hV.source_mem
  have hportN : rN ∈ V := hV.target_mem
  obtain ⟨q,hq₁,hq₂⟩ := uniformSupply_square_joined_cross hR _ _ hhor hver
    (union_subset (union_subset hWb (hHd.trans hD)) hEb)
    (union_subset (union_subset hSb (hVd.trans hD)) hNb) hw he hs hn
  rcases hq₁ with (hqw | hqh) | hqe <;> rcases hq₂ with (hqs | hqv) | hqn
  · exact (Set.disjoint_left.mp hWS hqw hqs).elim
  · have hq : q ∈ W ∩ D.closedDisk := ⟨hqw,hVd hqv⟩
    rw [hWc] at hq
    have hq' : q = rW := hq
    exact ⟨q,hq'.symm ▸ hportW,hqv⟩
  · exact (Set.disjoint_left.mp hWN hqw hqn).elim
  · have hq : q ∈ S ∩ D.closedDisk := ⟨hqs,hHd hqh⟩
    rw [hSc] at hq
    have hq' : q = rS := hq
    exact ⟨q,hqh,hq'.symm ▸ hportS⟩
  · exact ⟨q,hqh,hqv⟩
  · have hq : q ∈ N ∩ D.closedDisk := ⟨hqn,hHd hqh⟩
    rw [hNc] at hq
    have hq' : q = rN := hq
    exact ⟨q,hqh,hq'.symm ▸ hportN⟩
  · exact (Set.disjoint_left.mp hES hqe hqs).elim
  · have hq : q ∈ E ∩ D.closedDisk := ⟨hqe,hVd hqv⟩
    rw [hEc] at hq
    have hq' : q = rE := hq
    exact ⟨q,hq'.symm ▸ hportE,hqv⟩
  · exact (Set.disjoint_left.mp hEN hqe hqn).elim

private theorem UniformSupplyPortNetwork.port_on_boundary {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (e : UniformSupplyPatchEdge V × Bool) :
    endpointVertexPoint (N.port e) ∈ (N.circle (UniformSupplyPatchEdge.portSite e)).circle.disk.boundary := by
  obtain ⟨e,b⟩ := e
  have h := uniformSupply_section_ports_boundary (N.connector e).walk (N.connector e).s (N.connector e).t
    (N.connector e).st (N.circle e.start).circle.disk (N.circle e.finish).circle.disk
    (N.connector e).left_contact (N.connector e).right_contact
  cases b
  · exact h.1
  · exact h.2

private theorem uniformSupply_cut_trace_boundary
    {C : EndpointLatticeCircle} {v : Vertex} {d : ℕ} (P : SAW v d)
    (hV : Set.range P.vertices ⊆ Set.range C.vertex)
    (hE : ∀ e ∈ walkEdges P, ∃ j : Fin C.length,
      e = edgeOfAdjacent (C.vertex j)
        (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) j))
        (C.adjacent j)) :
    endpointWalkTrace P ⊆ C.disk.boundary := by
  intro p hp
  rcases hp with ⟨i,_,_,rfl⟩ | ⟨i,_,_,hi⟩
  · obtain ⟨j,hj⟩ := hV ⟨i,rfl⟩
    rw [← hj]
    exact C.vertex_on_boundary j
  · let e := edgeOfAdjacent (P.vertices i.castSucc) (P.vertices i.succ) (P.adjacent i)
    have hem : e ∈ walkEdges P :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,hj⟩ := hE e hem
    have hh : p ∈ endpointEdgeTrace e :=
      ⟨P.vertices i.castSucc,P.vertices i.succ,rfl,hi⟩
    rw [hj] at hh
    exact C.edgeTrace_boundary j hh

/-- Unoriented physical interval on the actual selected, simple tree path. -/
def uniformSupply_tree_trace {v : Vertex} {m : ℕ} (P : SAW v m)
    (i j : Fin (m+1)) : Set Plane :=
  endpointWalkSection P (min i.val j.val) (max i.val j.val)

private theorem uniformSupply_tree_trace_joined {v : Vertex} {m : ℕ} (P : SAW v m)
    (i j : Fin (m+1)) :
    JoinedIn (uniformSupply_tree_trace P i j)
      (endpointVertexPoint (P.vertices i)) (endpointVertexPoint (P.vertices j)) := by
  by_cases h : i.val ≤ j.val
  · rw [uniformSupply_tree_trace,min_eq_left h,max_eq_right h]
    exact (uniformSupply_section_pathConnected P i j h).joinedIn _ (Or.inl ⟨i,le_rfl,h,rfl⟩)
      _ (Or.inl ⟨j,h,le_rfl,rfl⟩)
  · have h' : j.val ≤ i.val := le_of_not_ge h
    rw [uniformSupply_tree_trace,min_eq_right h',max_eq_left h']
    exact (uniformSupply_section_pathConnected P j i h').joinedIn _ (Or.inl ⟨i,h',le_rfl,rfl⟩)
      _ (Or.inl ⟨j,le_rfl,h',rfl⟩)

private theorem uniformSupply_tree_trace_subset {v : Vertex} {m : ℕ} (P : SAW v m)
    (i j : Fin (m+1)) :
    uniformSupply_tree_trace P i j ⊆ endpointWalkTrace P :=
  uniformSupply_section_subset P (Nat.zero_le _) (max_le
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))

/-- A four-valent interior coarse site supplies an actual physical tree cross:
on one and the same chosen open spanning lattice path, the two opposite-port
sections have nonempty whole-trace intersection. The compass inputs are
ordinary incident coarse edges with their two known approach signs. -/
theorem UniformSupplyPortNetwork.actual_tree_cross {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) (hL : 8 ≤ L) (w : V)
    (eW eE eS eN : UniformSupplyPatchEdge V)
    (hW : eW.finish = w) (hE : eE.start = w)
    (hS : eS.finish = w) (hN : eN.start = w)
    (hWd : eW.val.2 = 0) (hEd : eE.val.2 = 0)
    (hSd : eS.val.2 = 1) (hNd : eN.val.2 = 1) :
    ∃ v : Vertex, ∃ m : ℕ, ∃ P : SAW v m, isOpenWalk ω P ∧
      Set.range P.vertices = Set.range (M.circle w).circle.vertex ∧
      ∃ iW iE iS iN : Fin (m+1),
        P.vertices iW = M.port (eW,true) ∧ P.vertices iE = M.port (eE,false) ∧
        P.vertices iS = M.port (eS,true) ∧ P.vertices iN = M.port (eN,false) ∧
        (uniformSupply_tree_trace P iW iE ∩ uniformSupply_tree_trace P iS iN).Nonempty := by
  let C := (M.circle w).circle
  obtain ⟨k,m,P,hm,_,hPV,hPO,_,hPE⟩ := M.local_open_spanning_path hL w
  have hPB : endpointWalkTrace P ⊆ C.disk.boundary :=
    uniformSupply_cut_trace_boundary P hPV.le (fun e he => by
      obtain ⟨j,_,hj⟩ := hPE e he
      exact ⟨j,hj⟩)
  have hL' : 1 ≤ L := by omega
  let z : Plane := endpointVertexPoint (uniformSupplySite L x w.val)
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL'
  have hD : C.disk.closedDisk ⊆ geometricBox z (3*(L:ℝ)) := by
    intro p hp
    have hz := uniformSupply_disk_subset_box C.disk _ _ (M.circle w).outer hp
    exact ⟨hz.1.trans (by linarith),hz.2.trans (by linarith)⟩
  have hport (e : UniformSupplyPatchEdge V × Bool)
      (h : UniformSupplyPatchEdge.portSite e = w) :
      ∃ i : Fin (m+1), P.vertices i = M.port e := by
    have hh := M.port_on_boundary e
    rw [h] at hh
    obtain ⟨j,hj⟩ := C.lattice_boundary_vertex (M.port e) hh
    change M.port e ∈ Set.range P.vertices
    rw [hPV]
    exact ⟨j,hj⟩
  obtain ⟨iW,hiW⟩ := hport (eW,true) hW
  obtain ⟨iE,hiE⟩ := hport (eE,false) hE
  obtain ⟨iS,hiS⟩ := hport (eS,true) hS
  obtain ⟨iN,hiN⟩ := hport (eN,false) hN
  obtain ⟨W⟩ := M.compass_tail_exists hL' (eW,true)
  obtain ⟨E⟩ := M.compass_tail_exists hL' (eE,false)
  obtain ⟨S⟩ := M.compass_tail_exists hL' (eS,true)
  obtain ⟨N⟩ := M.compass_tail_exists hL' (eN,false)
  have hb (e : UniformSupplyPatchEdge V × Bool)
      (U : UniformSupplyCompassTail M e) (he : UniformSupplyPatchEdge.portSite e = w) :
      U.trace ⊆ geometricBox z (3*(L:ℝ)) := by
    have hh := U.in_square
    rwa [he] at hh
  have hc (e : UniformSupplyPatchEdge V × Bool)
      (U : UniformSupplyCompassTail M e) (he : UniformSupplyPatchEdge.portSite e = w) :
      U.trace ∩ C.disk.closedDisk = {endpointVertexPoint (M.port e)} := by
    have hh := U.contact hL'
    rwa [he] at hh
  have hside (e : UniformSupplyPatchEdge V × Bool)
      (U : UniformSupplyCompassTail M e) (he : UniformSupplyPatchEdge.portSite e = w) :
      longCoordinate e.1.val.2 (endpointVertexPoint U.endVertex) =
        longCoordinate e.1.val.2 z + (if e.2 then -(3*(L:ℝ)) else 3*(L:ℝ)) := by
    have hh := U.end_on_side
    rwa [he] at hh
  have hsideW := hside (eW,true) W hW
  have hsideE := hside (eE,false) E hE
  have hsideS := hside (eS,true) S hS
  have hsideN := hside (eN,false) N hN
  simp [hWd,longCoordinate] at hsideW
  simp [hEd,longCoordinate] at hsideE
  simp [hSd,longCoordinate] at hsideS
  simp [hNd,longCoordinate] at hsideN
  have hne (e f : UniformSupplyPatchEdge V) (he : e.val.2 = 0) (hf : f.val.2 = 1) : e ≠ f := by
    intro hh
    have hh' := congrArg (fun e : UniformSupplyPatchEdge V => e.val.2.val) hh
    simp [he,hf] at hh'
  have htree (i j : Fin (m+1)) :
      uniformSupply_tree_trace P i j ⊆ C.disk.closedDisk := by
    intro p hp
    have h := hPB (uniformSupply_tree_trace_subset P i j hp)
    rw [C.disk.boundary_eq_closed_sdiff_open] at h
    exact h.1
  have hh := uniformSupply_tree_trace_joined P iW iE
  have hv := uniformSupply_tree_trace_joined P iS iN
  rw [hiW,hiE] at hh
  rw [hiS,hiN] at hv
  refine ⟨_,m,P,hPO,hPV,iW,iE,iS,iN,hiW,hiE,hiS,hiN,?_⟩
  exact uniformSupply_opposite_routes_meet (by positivity : 0 < 3*(L:ℝ)) C.disk hD
    W.trace E.trace S.trace N.trace _ _
    (W.trace_connected.joinedIn _ W.port_mem _ W.end_mem)
    (E.trace_connected.joinedIn _ E.port_mem _ E.end_mem)
    (S.trace_connected.joinedIn _ S.port_mem _ S.end_mem)
    (N.trace_connected.joinedIn _ N.port_mem _ N.end_mem) hh hv
    (hb (eW,true) W hW) (hb (eE,false) E hE) (hb (eS,true) S hS) (hb (eN,false) N hN)
    (htree _ _) (htree _ _)
    (hc (eW,true) W hW) (hc (eE,false) E hE) (hc (eS,true) S hS) (hc (eN,false) N hN)
    (W.disjoint hL' (hne eW eS hWd hSd) S) (W.disjoint hL' (hne eW eN hWd hNd) N)
    (E.disjoint hL' (hne eE eS hEd hSd) S) (E.disjoint hL' (hne eE eN hEd hNd) N)
    (by linarith only [hsideW]) (by linarith only [hsideE])
    (by linarith only [hsideS]) (by linarith only [hsideN])

private theorem uniformSupply_compass_vertex_injective :
    Function.Injective endpointVertexPoint := by
  intro a b h
  have h₁ : (a.1:ℝ) = (b.1:ℝ) := congrArg Prod.fst h
  have h₂ : (a.2:ℝ) = (b.2:ℝ) := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- Intersection of physical sections of one simple lattice path has a
shared lattice vertex with a common index. This uses unit lattice segments,
not the false assertion that arbitrary planar straight segments cannot
cross away from their endpoints. -/
theorem uniformSupply_lattice_sections_overlap_index {v : Vertex} {n : ℕ}
    (P : SAW v n) (a b c d : ℕ)
    (h : (endpointWalkSection P a b ∩ endpointWalkSection P c d).Nonempty) :
    ∃ k : Fin (n+1), a ≤ k.val ∧ k.val ≤ b ∧ c ≤ k.val ∧ k.val ≤ d := by
  obtain ⟨p,h₁,h₂⟩ := h
  have hjoin (i j : Fin (n+1)) (hi₀ : a ≤ i.val) (hi₁ : i.val ≤ b)
      (hj₀ : c ≤ j.val) (hj₁ : j.val ≤ d) (he : P.vertices i = P.vertices j) :
      ∃ k : Fin (n+1), a ≤ k.val ∧ k.val ≤ b ∧ c ≤ k.val ∧ k.val ≤ d := by
    obtain rfl := P.injective he
    exact ⟨i,hi₀,hi₁,hj₀,hj₁⟩
  rcases h₁ with ⟨i,hi₀,hi₁,rfl⟩ | ⟨i,hi₀,hi₁,hi⟩ <;>
    rcases h₂ with ⟨j,hj₀,hj₁,hj⟩ | ⟨j,hj₀,hj₁,hj⟩
  · exact hjoin i j hi₀ hi₁ hj₀ hj₁ (uniformSupply_compass_vertex_injective hj)
  · rcases lattice_vertex_on_segment_endpoint _ _ _ (P.adjacent j) hj with h | h
    · exact hjoin i j.castSucc hi₀ hi₁ hj₀ hj₁.le h
    · exact hjoin i j.succ hi₀ hi₁ (by change c ≤ j.val+1; omega)
        (by change j.val+1 ≤ d; omega) h
  · rw [hj] at hi
    rcases lattice_vertex_on_segment_endpoint _ _ _ (P.adjacent i) hi with h | h
    · exact hjoin i.castSucc j hi₀ hi₁.le hj₀ hj₁ h.symm
    · exact hjoin i.succ j (by change a ≤ i.val+1; omega)
        (by change i.val+1 ≤ b; omega) hj₀ hj₁ h.symm
  · have hai : a ≤ i.succ.val := by change a ≤ i.val+1; omega
    have hbi : i.succ.val ≤ b := by change i.val+1 ≤ b; omega
    have hcj : c ≤ j.succ.val := by change c ≤ j.val+1; omega
    have hdj : j.succ.val ≤ d := by change j.val+1 ≤ d; omega
    rcases lattice_segments_inter_common_endpoint _ _ _ _ p (P.adjacent i) (P.adjacent j) hi hj
      with (h | h) | (h | h)
    · exact hjoin i.castSucc j.castSucc hi₀ hi₁.le hj₀ hj₁.le h
    · exact hjoin i.castSucc j.succ hi₀ hi₁.le hcj hdj h
    · exact hjoin i.succ j.castSucc hai hbi hj₀ hj₁.le h
    · exact hjoin i.succ j.succ hai hbi hcj hdj h

/-- The common vertex in the actual tree cross has an index in both tree
intervals, so the finite combinatorial lifting may use the genuine lattice
vertex, not an anonymous point on a geometric trace. -/
theorem UniformSupplyPortNetwork.actual_tree_cross_vertex {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) (hL : 8 ≤ L) (w : V)
    (eW eE eS eN : UniformSupplyPatchEdge V)
    (hW : eW.finish = w) (hE : eE.start = w)
    (hS : eS.finish = w) (hN : eN.start = w)
    (hWd : eW.val.2 = 0) (hEd : eE.val.2 = 0)
    (hSd : eS.val.2 = 1) (hNd : eN.val.2 = 1) :
    ∃ v : Vertex, ∃ m : ℕ, ∃ P : SAW v m, isOpenWalk ω P ∧
      Set.range P.vertices = Set.range (M.circle w).circle.vertex ∧
      ∃ iW iE iS iN k : Fin (m+1),
        P.vertices iW = M.port (eW,true) ∧ P.vertices iE = M.port (eE,false) ∧
        P.vertices iS = M.port (eS,true) ∧ P.vertices iN = M.port (eN,false) ∧
        min iW.val iE.val ≤ k.val ∧ k.val ≤ max iW.val iE.val ∧
        min iS.val iN.val ≤ k.val ∧ k.val ≤ max iS.val iN.val := by
  obtain ⟨v,m,P,ho,hv,iW,iE,iS,iN,hw,he,hs,hn,hi⟩ :=
    M.actual_tree_cross hL w eW eE eS eN hW hE hS hN hWd hEd hSd hNd
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := uniformSupply_lattice_sections_overlap_index P _ _ _ _ hi
  exact ⟨v,m,P,ho,hv,iW,iE,iS,iN,k,hw,he,hs,hn,h₁,h₂,h₃,h₄⟩

private theorem uniformSupply_section_split {v : Vertex} {m : ℕ} (P : SAW v m)
    (a b c : ℕ) :
    endpointWalkSection P a c ⊆ endpointWalkSection P a b ∪ endpointWalkSection P b c := by
  intro p hp
  rcases hp with ⟨k,h₁,h₂,h₃⟩ | ⟨k,h₁,h₂,h₃⟩
  · by_cases h : k.val ≤ b
    · exact Or.inl (Or.inl ⟨k,h₁,h,h₃⟩)
    · exact Or.inr (Or.inl ⟨k,by omega,h₂,h₃⟩)
  · by_cases h : k.val < b
    · exact Or.inl (Or.inr ⟨k,h₁,h,h₃⟩)
    · exact Or.inr (Or.inr ⟨k,by omega,h₂,h₃⟩)

/-- Positive-length intersection of index intervals gives the exact
intersection of their physical traces. The parts on opposite sides of the
common interval cannot share even a geometric point. -/
theorem uniformSupply_sections_inter_exact {v : Vertex} {n : ℕ}
    (P : SAW v n) (a b c d : ℕ) (h : max a c < min b d) :
    endpointWalkSection P a b ∩ endpointWalkSection P c d =
      endpointWalkSection P (max a c) (min b d) := by
  have hsame (a b c d : ℕ) (hac : a ≤ c) (hbd : b ≤ d) (hcb : c < b) :
      endpointWalkSection P a b ∩ endpointWalkSection P c d = endpointWalkSection P c b := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases uniformSupply_section_split P a c b hp.1 with hL | hC
      · rcases uniformSupply_section_split P c b d hp.2 with hC | hR
        · exact hC
        · exfalso
          obtain ⟨k,_,hk₁,hk₂,_⟩ := uniformSupply_lattice_sections_overlap_index P a c b d ⟨p,hL,hR⟩
          omega
      · exact hC
    · intro p hp
      exact ⟨uniformSupply_section_subset P hac le_rfl hp,
        uniformSupply_section_subset P le_rfl hbd hp⟩
  by_cases hac : a ≤ c
  · by_cases hbd : b ≤ d
    · rw [max_eq_right hac,min_eq_left hbd] at h ⊢
      exact hsame a b c d hac hbd h
    · have hdb : d ≤ b := by omega
      rw [max_eq_right hac,min_eq_right hdb]
      exact Set.inter_eq_right.mpr (uniformSupply_section_subset P hac hdb)
  · have hca : c ≤ a := by omega
    by_cases hdb : d ≤ b
    · rw [max_eq_left hca,min_eq_right hdb] at h ⊢
      rw [Set.inter_comm]
      exact hsame c d a b hca hdb h
    · have hbd : b ≤ d := by omega
      rw [max_eq_left hca,min_eq_left hbd]
      exact Set.inter_eq_left.mpr (uniformSupply_section_subset P hca hbd)

/-- At a real four-valent coarse site, the horizontal and vertical lifted
tree routes meet along exactly one connected physical open subpath. -/
theorem UniformSupplyPortNetwork.actual_tree_cross_exact {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) (hL : 8 ≤ L) (w : V)
    (eW eE eS eN : UniformSupplyPatchEdge V)
    (hW : eW.finish = w) (hE : eE.start = w)
    (hS : eS.finish = w) (hN : eN.start = w)
    (hWd : eW.val.2 = 0) (hEd : eE.val.2 = 0)
    (hSd : eS.val.2 = 1) (hNd : eN.val.2 = 1) :
    ∃ v : Vertex, ∃ m : ℕ, ∃ P : SAW v m, isOpenWalk ω P ∧
      Set.range P.vertices = Set.range (M.circle w).circle.vertex ∧
      ∃ iW iE iS iN : Fin (m+1),
        P.vertices iW = M.port (eW,true) ∧ P.vertices iE = M.port (eE,false) ∧
        P.vertices iS = M.port (eS,true) ∧ P.vertices iN = M.port (eN,false) ∧
        ∃ a b : Fin (m+1), a.val < b.val ∧
          ∃ Q : SAW (P.vertices a) (b.val-a.val),
            isOpenWalk ω Q ∧ endpointWalkTrace Q =
              uniformSupply_tree_trace P iW iE ∩ uniformSupply_tree_trace P iS iN := by
  obtain ⟨v,m,P,ho,hv,iW,iE,iS,iN,k,hw,he,hs,hn,h₁,h₂,h₃,h₄⟩ :=
    M.actual_tree_cross_vertex hL w eW eE eS eN hW hE hS hN hWd hEd hSd hNd
  have hL' : 1 ≤ L := by omega
  have hneq (e f : UniformSupplyPatchEdge V) (a b : Bool)
      (h₀ : e.val.2 = 0) (h₁ : f.val.2 = 1) :
      M.port (e,a) ≠ M.port (f,b) := by
    intro h
    have heq := congrArg (fun e : UniformSupplyPatchEdge V × Bool => e.1.val.2.val)
      (M.ports_injective hL' h)
    simp [h₀,h₁] at heq
  have hnWS : iW.val ≠ iS.val := fun h => hneq eW eS true true hWd hSd
    (hw.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hs))
  have hnWN : iW.val ≠ iN.val := fun h => hneq eW eN true false hWd hNd
    (hw.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hn))
  have hnES : iE.val ≠ iS.val := fun h => hneq eE eS false true hEd hSd
    (he.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hs))
  have hnEN : iE.val ≠ iN.val := fun h => hneq eE eN false false hEd hNd
    (he.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hn))
  have hnWE : iW.val ≠ iE.val := by
    intro h
    have heq := M.ports_injective hL' (hw.symm.trans ((congrArg P.vertices (Fin.ext h)).trans he))
    exact (by decide : true ≠ false) (congrArg Prod.snd heq)
  have hnSN : iS.val ≠ iN.val := by
    intro h
    have heq := M.ports_injective hL' (hs.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hn))
    exact (by decide : true ≠ false) (congrArg Prod.snd heq)
  let a := max (min iW.val iE.val) (min iS.val iN.val)
  let b := min (max iW.val iE.val) (max iS.val iN.val)
  have hab : a < b := by
    dsimp [a,b]
    omega
  let j : Fin (m+1) := ⟨b,by dsimp [b]; have := iW.isLt; have := iE.isLt; omega⟩
  let i : Fin (m+1) := ⟨a,by have := j.isLt; change b < m+1 at this; omega⟩
  let Q := uniformSupply_saw_interval P i j hab.le
  have hQ := uniformSupply_saw_interval_support P i j hab.le
  refine ⟨v,m,P,ho,hv,iW,iE,iS,iN,hw,he,hs,hn,i,j,hab,Q,
    fun e he => ho e (hQ.2.2.1 he),?_⟩
  rw [hQ.2.2.2, uniformSupply_tree_trace,uniformSupply_tree_trace,
    uniformSupply_sections_inter_exact _ _ _ _ _ hab]

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_first_level
#print axioms Q23.Repair.uniformSupply_last_level
#print axioms Q23.Repair.uniformSupply_fixed_compass_tails
#print axioms Q23.Repair.uniformSupply_trace_pathConnected
#print axioms Q23.Repair.UniformSupplyPortNetwork.compass_tail_exists
#print axioms Q23.Repair.UniformSupplyCompassTail.disjoint
#print axioms Q23.Repair.UniformSupplyCompassTail.contact
#print axioms Q23.Repair.uniformSupply_square_joined_cross
#print axioms Q23.Repair.uniformSupply_opposite_routes_meet
#print axioms Q23.Repair.UniformSupplyPortNetwork.actual_tree_cross
#print axioms Q23.Repair.uniformSupply_lattice_sections_overlap_index
#print axioms Q23.Repair.UniformSupplyPortNetwork.actual_tree_cross_vertex
#print axioms Q23.Repair.uniformSupply_sections_inter_exact
#print axioms Q23.Repair.UniformSupplyPortNetwork.actual_tree_cross_exact
