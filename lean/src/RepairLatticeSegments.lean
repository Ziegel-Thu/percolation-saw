import RepairEndpointData

open Set

namespace Q23.Repair

-- The four-neighbour derivation is adapted from HardCounting.lean:9–46;
-- its source hash is recorded in outbox/first-hit/reused-HardCounting.sha256.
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

private theorem unit_interval_inter (a c : ℤ) (p : ℝ)
    (ha : (a:ℝ) ≤ p ∧ p ≤ (a:ℝ)+1)
    (hc : (c:ℝ) ≤ p ∧ p ≤ (c:ℝ)+1) :
    ((c:ℝ) ≤ a ∧ (a:ℝ) ≤ (c:ℝ)+1) ∨
      ((c:ℝ) ≤ (a:ℝ)+1 ∧ (a:ℝ)+1 ≤ (c:ℝ)+1) := by
  have h1 : c ≤ a + 1 := by
    have h : (c:ℝ) ≤ ((a + 1 : ℤ):ℝ) := by push_cast; linarith [ha.2, hc.1]
    exact_mod_cast h
  have h2 : a ≤ c + 1 := by
    have h : (a:ℝ) ≤ ((c + 1 : ℤ):ℝ) := by push_cast; linarith [hc.2, ha.1]
    exact_mod_cast h
  have h3 : (c ≤ a ∧ a ≤ c+1) ∨ (c ≤ a+1 ∧ a+1 ≤ c+1) := by omega
  rcases h3 with h | h
  · left
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  · right
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2

private theorem integer_in_unit_interval (a c : ℤ)
    (h : (a:ℝ) ≤ c ∧ (c:ℝ) ≤ (a:ℝ)+1) : c = a ∨ c = a+1 := by
  have h1 : a ≤ c := by exact_mod_cast h.1
  have h2 : c ≤ a+1 := by
    have : (c:ℝ) ≤ ((a+1:ℤ):ℝ) := by push_cast; exact h.2
    exact_mod_cast this
  omega

private theorem edge_hh (a b c d : ℤ) (p : Plane)
    (hp : p ∈ segment ℝ (endpointVertexPoint (a,b)) (endpointVertexPoint (a+1,b)))
    (hq : p ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c+1,d))) :
    endpointVertexPoint (a,b) ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c+1,d)) ∨
    endpointVertexPoint (a+1,b) ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c+1,d)) := by
  have hp' := (horizontal (a:ℝ) (b:ℝ) p).mp (by simpa [endpointVertexPoint] using hp)
  have hq' := (horizontal (c:ℝ) (d:ℝ) p).mp (by simpa [endpointVertexPoint] using hq)
  have hd : (b:ℝ) = d := by linarith [hp'.2.2, hq'.2.2]
  rcases unit_interval_inter a c p.1 ⟨hp'.1, hp'.2.1⟩ ⟨hq'.1, hq'.2.1⟩ with h | h
  · left
    have hh : endpointVertexPoint (a,b) ∈ segment ℝ ((c:ℝ),(d:ℝ)) ((c:ℝ)+1,(d:ℝ)) := by
      apply (horizontal (c:ℝ) (d:ℝ) _).mpr
      simpa [endpointVertexPoint] using And.intro h.1 (And.intro h.2 hd)
    simpa [endpointVertexPoint] using hh
  · right
    have hh : endpointVertexPoint (a+1,b) ∈ segment ℝ ((c:ℝ),(d:ℝ)) ((c:ℝ)+1,(d:ℝ)) := by
      apply (horizontal (c:ℝ) (d:ℝ) _).mpr
      simpa [endpointVertexPoint] using And.intro h.1 (And.intro h.2 hd)
    simpa [endpointVertexPoint] using hh

private theorem edge_hv (a b c d : ℤ) (p : Plane)
    (hp : p ∈ segment ℝ (endpointVertexPoint (a,b)) (endpointVertexPoint (a+1,b)))
    (hq : p ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c,d+1))) :
    endpointVertexPoint (a,b) ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c,d+1)) ∨
    endpointVertexPoint (a+1,b) ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c,d+1)) := by
  have hp' := (horizontal (a:ℝ) (b:ℝ) p).mp (by simpa [endpointVertexPoint] using hp)
  have hq' := (vertical (c:ℝ) (d:ℝ) p).mp (by simpa [endpointVertexPoint] using hq)
  have hint : (a:ℝ) ≤ (c:ℝ) ∧ (c:ℝ) ≤ (a:ℝ)+1 := by
    rw [← hq'.2.2]
    exact ⟨hp'.1, hp'.2.1⟩
  rcases integer_in_unit_interval a c hint with hc | hc
  · left
    have he : endpointVertexPoint (a,b) = p := by
      apply Prod.ext <;> simp only [endpointVertexPoint, Prod.fst, Prod.snd]
      · rw [← hc]; exact hq'.2.2.symm
      · exact hp'.2.2.symm
    rw [he]; exact hq
  · right
    have he : endpointVertexPoint (a+1,b) = p := by
      apply Prod.ext <;> simp only [endpointVertexPoint, Prod.fst, Prod.snd]
      · rw [← hc]; exact hq'.2.2.symm
      · exact hp'.2.2.symm
    rw [he]; exact hq

private theorem edge_vv (a b c d : ℤ) (p : Plane)
    (hp : p ∈ segment ℝ (endpointVertexPoint (a,b)) (endpointVertexPoint (a,b+1)))
    (hq : p ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c,d+1))) :
    endpointVertexPoint (a,b) ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c,d+1)) ∨
    endpointVertexPoint (a,b+1) ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c,d+1)) := by
  have hp' := (vertical (a:ℝ) (b:ℝ) p).mp (by simpa [endpointVertexPoint] using hp)
  have hq' := (vertical (c:ℝ) (d:ℝ) p).mp (by simpa [endpointVertexPoint] using hq)
  have hd : (a:ℝ) = c := by linarith [hp'.2.2, hq'.2.2]
  rcases unit_interval_inter b d p.2 ⟨hp'.1, hp'.2.1⟩ ⟨hq'.1, hq'.2.1⟩ with h | h
  · left
    have hh : endpointVertexPoint (a,b) ∈ segment ℝ ((c:ℝ),(d:ℝ)) ((c:ℝ),(d:ℝ)+1) := by
      apply (vertical (c:ℝ) (d:ℝ) _).mpr
      simpa [endpointVertexPoint] using And.intro h.1 (And.intro h.2 hd)
    simpa [endpointVertexPoint] using hh
  · right
    have hh : endpointVertexPoint (a,b+1) ∈ segment ℝ ((c:ℝ),(d:ℝ)) ((c:ℝ),(d:ℝ)+1) := by
      apply (vertical (c:ℝ) (d:ℝ) _).mpr
      simpa [endpointVertexPoint] using And.intro h.1 (And.intro h.2 hd)
    simpa [endpointVertexPoint] using hh

private theorem edge_vh (a b c d : ℤ) (p : Plane)
    (hp : p ∈ segment ℝ (endpointVertexPoint (a,b)) (endpointVertexPoint (a,b+1)))
    (hq : p ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c+1,d))) :
    endpointVertexPoint (a,b) ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c+1,d)) ∨
    endpointVertexPoint (a,b+1) ∈ segment ℝ (endpointVertexPoint (c,d)) (endpointVertexPoint (c+1,d)) := by
  have hp' := (vertical (a:ℝ) (b:ℝ) p).mp (by simpa [endpointVertexPoint] using hp)
  have hq' := (horizontal (c:ℝ) (d:ℝ) p).mp (by simpa [endpointVertexPoint] using hq)
  have hint : (b:ℝ) ≤ (d:ℝ) ∧ (d:ℝ) ≤ (b:ℝ)+1 := by
    rw [← hq'.2.2]
    exact ⟨hp'.1, hp'.2.1⟩
  rcases integer_in_unit_interval b d hint with hd | hd
  · left
    have he : endpointVertexPoint (a,b) = p := by
      apply Prod.ext <;> simp only [endpointVertexPoint, Prod.fst, Prod.snd]
      · exact hp'.2.2.symm
      · rw [← hd]; exact hq'.2.2.symm
    rw [he]; exact hq
  · right
    have he : endpointVertexPoint (a,b+1) = p := by
      apply Prod.ext <;> simp only [endpointVertexPoint, Prod.fst, Prod.snd]
      · exact hp'.2.2.symm
      · rw [← hd]; exact hq'.2.2.symm
    rw [he]; exact hq

private theorem edge_h_any (a b : ℤ) (c d : Vertex) (p : Plane)
    (hcd : latticeAdj c d)
    (hp : p ∈ segment ℝ (endpointVertexPoint (a,b)) (endpointVertexPoint (a+1,b)))
    (hq : p ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d)) :
    endpointVertexPoint (a,b) ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d) ∨
    endpointVertexPoint (a+1,b) ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d) := by
  obtain ⟨x,y⟩ := c
  rcases adj_four (x,y) d hcd with hd | hd | hd | hd
  · subst d
    exact edge_hh a b x y p hp hq
  · subst d
    have hq' : p ∈ segment ℝ (endpointVertexPoint (x-1,y)) (endpointVertexPoint ((x-1)+1,y)) := by
      simpa only [sub_add_cancel, segment_symm] using hq
    have hh := edge_hh a b (x-1) y p hp hq'
    simpa only [sub_add_cancel, segment_symm] using hh
  · subst d
    exact edge_hv a b x y p hp hq
  · subst d
    have hq' : p ∈ segment ℝ (endpointVertexPoint (x,y-1)) (endpointVertexPoint (x,(y-1)+1)) := by
      simpa only [sub_add_cancel, segment_symm] using hq
    have hh := edge_hv a b x (y-1) p hp hq'
    simpa only [sub_add_cancel, segment_symm] using hh

private theorem edge_v_any (a b : ℤ) (c d : Vertex) (p : Plane)
    (hcd : latticeAdj c d)
    (hp : p ∈ segment ℝ (endpointVertexPoint (a,b)) (endpointVertexPoint (a,b+1)))
    (hq : p ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d)) :
    endpointVertexPoint (a,b) ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d) ∨
    endpointVertexPoint (a,b+1) ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d) := by
  obtain ⟨x,y⟩ := c
  rcases adj_four (x,y) d hcd with hd | hd | hd | hd
  · subst d
    exact edge_vh a b x y p hp hq
  · subst d
    have hq' : p ∈ segment ℝ (endpointVertexPoint (x-1,y)) (endpointVertexPoint ((x-1)+1,y)) := by
      simpa only [sub_add_cancel, segment_symm] using hq
    have hh := edge_vh a b (x-1) y p hp hq'
    simpa only [sub_add_cancel, segment_symm] using hh
  · subst d
    exact edge_vv a b x y p hp hq
  · subst d
    have hq' : p ∈ segment ℝ (endpointVertexPoint (x,y-1)) (endpointVertexPoint (x,(y-1)+1)) := by
      simpa only [sub_add_cancel, segment_symm] using hq
    have hh := edge_vv a b x (y-1) p hp hq'
    simpa only [sub_add_cancel, segment_symm] using hh

/-- A lattice point on a unit lattice edge is one of its two endpoints. -/
theorem lattice_vertex_on_segment_endpoint (x a b : Vertex) (hab : latticeAdj a b)
    (hx : endpointVertexPoint x ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b)) :
    x = a ∨ x = b := by
  have hh (u v : ℤ) (hp : endpointVertexPoint x ∈
      segment ℝ (endpointVertexPoint (u,v)) (endpointVertexPoint (u+1,v))) :
      x = (u,v) ∨ x = (u+1,v) := by
    have hp' := (horizontal (u:ℝ) (v:ℝ) (endpointVertexPoint x)).mp (by
      simpa [endpointVertexPoint] using hp)
    have hc : x.2 = v := by
      have : (x.2:ℝ) = (v:ℝ) := by simpa [endpointVertexPoint] using hp'.2.2
      exact_mod_cast this
    have hl : (u:ℝ) ≤ (x.1:ℝ) ∧ (x.1:ℝ) ≤ (u:ℝ)+1 := by
      simpa [endpointVertexPoint] using And.intro hp'.1 hp'.2.1
    rcases integer_in_unit_interval u x.1 hl with he | he
    · exact Or.inl (Prod.ext he hc)
    · exact Or.inr (Prod.ext he hc)
  have hv (u v : ℤ) (hp : endpointVertexPoint x ∈
      segment ℝ (endpointVertexPoint (u,v)) (endpointVertexPoint (u,v+1))) :
      x = (u,v) ∨ x = (u,v+1) := by
    have hp' := (vertical (u:ℝ) (v:ℝ) (endpointVertexPoint x)).mp (by
      simpa [endpointVertexPoint] using hp)
    have hc : x.1 = u := by
      have : (x.1:ℝ) = (u:ℝ) := by simpa [endpointVertexPoint] using hp'.2.2
      exact_mod_cast this
    have hl : (v:ℝ) ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ (v:ℝ)+1 := by
      simpa [endpointVertexPoint] using And.intro hp'.1 hp'.2.1
    rcases integer_in_unit_interval v x.2 hl with he | he
    · exact Or.inl (Prod.ext hc he)
    · exact Or.inr (Prod.ext hc he)
  obtain ⟨u,v⟩ := a
  rcases adj_four (u,v) b hab with hb | hb | hb | hb
  · subst b
    exact hh u v hx
  · subst b
    have hx' : endpointVertexPoint x ∈ segment ℝ (endpointVertexPoint (u-1,v))
        (endpointVertexPoint ((u-1)+1,v)) := by
      simpa only [sub_add_cancel, segment_symm] using hx
    simpa only [sub_add_cancel, or_comm] using hh (u-1) v hx'
  · subst b
    exact hv u v hx
  · subst b
    have hx' : endpointVertexPoint x ∈ segment ℝ (endpointVertexPoint (u,v-1))
        (endpointVertexPoint (u,(v-1)+1)) := by
      simpa only [sub_add_cancel, segment_symm] using hx
    simpa only [sub_add_cancel, or_comm] using hv u (v-1) hx'

/-- If two actual unit lattice edges meet, one endpoint of the first edge lies
on the second. This includes shared endpoints and complete overlap. -/
theorem lattice_segments_inter_endpoint (a b c d : Vertex) (p : Plane)
    (hab : latticeAdj a b) (hcd : latticeAdj c d)
    (hp : p ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b))
    (hq : p ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d)) :
    endpointVertexPoint a ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d) ∨
    endpointVertexPoint b ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d) := by
  obtain ⟨x,y⟩ := a
  rcases adj_four (x,y) b hab with hb | hb | hb | hb
  · subst b
    exact edge_h_any x y c d p hcd hp hq
  · subst b
    have hp' : p ∈ segment ℝ (endpointVertexPoint (x-1,y)) (endpointVertexPoint ((x-1)+1,y)) := by
      simpa only [sub_add_cancel, segment_symm] using hp
    have hh := edge_h_any (x-1) y c d p hcd hp' hq
    simpa only [sub_add_cancel, or_comm] using hh
  · subst b
    exact edge_v_any x y c d p hcd hp hq
  · subst b
    have hp' : p ∈ segment ℝ (endpointVertexPoint (x,y-1)) (endpointVertexPoint (x,(y-1)+1)) := by
      simpa only [sub_add_cancel, segment_symm] using hp
    have hh := edge_v_any x (y-1) c d p hcd hp' hq
    simpa only [sub_add_cancel, or_comm] using hh

/-- Any intersection of two unit lattice segments forces a common lattice endpoint. -/
theorem lattice_segments_inter_common_endpoint (a b c d : Vertex) (p : Plane)
    (hab : latticeAdj a b) (hcd : latticeAdj c d)
    (hp : p ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b))
    (hq : p ∈ segment ℝ (endpointVertexPoint c) (endpointVertexPoint d)) :
    (a = c ∨ a = d) ∨ (b = c ∨ b = d) := by
  rcases lattice_segments_inter_endpoint a b c d p hab hcd hp hq with ha | hb
  · exact Or.inl (lattice_vertex_on_segment_endpoint a c d hcd ha)
  · exact Or.inr (lattice_vertex_on_segment_endpoint b c d hcd hb)

theorem segment_circle_hit_endpoint (C : EndpointLatticeCircle) (a b : Vertex)
    (hab : latticeAdj a b) (p : Plane)
    (hp : p ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b))
    (hc : p ∈ C.disk.boundary) :
    endpointVertexPoint a ∈ C.disk.boundary ∨ endpointVertexPoint b ∈ C.disk.boundary := by
  rw [← C.trace_eq_boundary] at hc ⊢
  obtain ⟨i, hi⟩ := hc
  rcases lattice_segments_inter_endpoint a b (C.vertex i)
    (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) i)) p
    hab (C.adjacent i) hp hi with h | h
  · exact Or.inl ⟨i, h⟩
  · exact Or.inr ⟨i, h⟩

end Q23.Repair

#print axioms Q23.Repair.lattice_vertex_on_segment_endpoint
#print axioms Q23.Repair.lattice_segments_inter_endpoint
#print axioms Q23.Repair.lattice_segments_inter_common_endpoint
#print axioms Q23.Repair.segment_circle_hit_endpoint
