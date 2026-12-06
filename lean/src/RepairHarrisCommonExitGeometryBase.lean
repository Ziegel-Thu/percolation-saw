import RepairHarrisCommonExit

open Set
namespace Q23.RepairPercolation.Harris

private theorem odd_square_not_even_sum (n : ℕ) (x y : ℤ) :
    (4*(n : ℤ)+1)^2 ≠ (2*x)^2 + (2*y)^2 := by
  intro h
  have ho : (4*(n : ℤ)+1)^2 = 2*(8*(n : ℤ)^2+4*(n : ℤ))+1 := by ring
  have he : (2*x)^2 + (2*y)^2 = 2*(2*x^2+2*y^2) := by ring
  rw [ho,he] at h
  omega

private theorem odd_square_not_twice (n : ℕ) (x : ℤ) :
    (4*(n : ℤ)+1)^2 ≠ 2*x^2 := by
  intro h
  have ho : (4*(n : ℤ)+1)^2 = 2*(8*(n : ℤ)^2+4*(n : ℤ))+1 := by ring
  rw [ho] at h
  omega

theorem physical_vertices_off_commonBoundary (n : ℕ) (dual : Bool) (v : Vertex) :
    exitPoint dual v ∉ commonBoundary n := by
  intro h
  change (exitPoint dual v).1^2 + (exitPoint dual v).2^2 = (exitRadius n)^2 at h
  cases dual
  · change (v.1 : ℝ)^2 + (v.2 : ℝ)^2 = ((n : ℝ)+1/4)^2 at h
    apply odd_square_not_even_sum n (2*v.1) (2*v.2)
    have e : (4*(n : ℝ)+1)^2 = (2*(2*(v.1 : ℝ)))^2 + (2*(2*(v.2 : ℝ)))^2 := by nlinarith
    exact_mod_cast e
  · change ((v.1 : ℝ)+1/2)^2 + ((v.2 : ℝ)+1/2)^2 = ((n : ℝ)+1/4)^2 at h
    apply odd_square_not_even_sum n (2*v.1+1) (2*v.2+1)
    have e : (4*(n : ℝ)+1)^2 =
        (2*(2*(v.1 : ℝ)+1))^2 + (2*(2*(v.2 : ℝ)+1))^2 := by nlinarith
    exact_mod_cast e

private theorem no_diagonal_fixed_coord (n : ℕ) (dual : Bool) (k : ℤ)
    (p : ℝ × ℝ) (hp : p ∈ commonBoundary n) (hdiag : p.1^2 = p.2^2)
    (fix : p.1 = (if dual then (k : ℝ)+1/2 else (k : ℝ)) ∨
      p.2 = (if dual then (k : ℝ)+1/2 else (k : ℝ))) : False := by
  change p.1^2 + p.2^2 = ((n : ℝ)+1/4)^2 at hp
  cases dual
  · simp only [Bool.false_eq_true,if_false] at fix
    have he : (4*(n : ℝ)+1)^2 = 2*(4*(k : ℝ))^2 := by
      rcases fix with h|h
      · rw [h] at hp hdiag
        nlinarith
      · rw [h] at hp hdiag
        nlinarith
    exact odd_square_not_twice n (4*k) (by exact_mod_cast he)
  · simp only [if_true] at fix
    have he : (4*(n : ℝ)+1)^2 = 2*(4*(k : ℝ)+2)^2 := by
      rcases fix with h|h
      · rw [h] at hp hdiag
        nlinarith
      · rw [h] at hp hdiag
        nlinarith
    exact odd_square_not_twice n (4*k+2) (by exact_mod_cast he)

private theorem edge_segment_fixed_coordinate (dual : Bool) (x y : Vertex)
    (h : latticeAdj x y) (p : ℝ × ℝ) (hp : p ∈ segment ℝ (exitPoint dual x) (exitPoint dual y)) :
    p.1 = (if dual then (x.1 : ℝ)+1/2 else (x.1 : ℝ)) ∨
    p.2 = (if dual then (x.2 : ℝ)+1/2 else (x.2 : ℝ)) := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hp
  have coords : x.1 = y.1 ∨ x.2 = y.2 := by
    unfold latticeAdj at h
    by_contra! nh
    have h1 : Int.natAbs (x.1 - y.1) ≠ 0 := by
      intro hz
      exact nh.1 (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
    have h2 : Int.natAbs (x.2 - y.2) ≠ 0 := by
      intro hz
      exact nh.2 (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
    omega
  rcases coords with h|h
  · left
    have eq := congrArg Prod.fst he
    change a*(exitPoint dual x).1+b*(exitPoint dual y).1 = p.1 at eq
    have eq' : (exitPoint dual x).1 = (exitPoint dual y).1 := by cases dual <;> simp [exitPoint,h]
    have hx : (exitPoint dual x).1 = (if dual then (x.1 : ℝ)+1/2 else (x.1 : ℝ)) := by
      cases dual <;> simp [exitPoint]
    rw [← eq',← add_mul,hab,one_mul] at eq
    exact eq.symm.trans hx
  · right
    have eq := congrArg Prod.snd he
    change a*(exitPoint dual x).2+b*(exitPoint dual y).2 = p.2 at eq
    have eq' : (exitPoint dual x).2 = (exitPoint dual y).2 := by cases dual <;> simp [exitPoint,h]
    have hx : (exitPoint dual x).2 = (if dual then (x.2 : ℝ)+1/2 else (x.2 : ℝ)) := by
      cases dual <;> simp [exitPoint]
    rw [← eq',← add_mul,hab,one_mul] at eq
    exact eq.symm.trans hx

/-- The four arcs partition all genuine lattice-edge exits, since
no crossing of the common circle lies at an arc separation point. -/
theorem boundary_edge_exit_off_arc_endpoints (n : ℕ) (dual : Bool) (x y : Vertex)
    (h : latticeAdj x y) (p : ℝ × ℝ) (hp : p ∈ segment ℝ (exitPoint dual x) (exitPoint dual y))
    (hb : p ∈ commonBoundary n) : |p.1| ≠ |p.2| := by
  intro e
  have e2 := congrArg (fun t : ℝ => t^2) e
  have hd : p.1 ^ 2 = p.2 ^ 2 := by simpa only [sq_abs] using e2
  rcases edge_segment_fixed_coordinate dual x y h p hp with h1 | h2
  · exact no_diagonal_fixed_coord n dual x.1 p hb hd (Or.inl h1)
  · exact no_diagonal_fixed_coord n dual x.2 p hb hd (Or.inr h2)

theorem boundary_edge_exit_some_arc (n : ℕ) (dual : Bool) (x y : Vertex)
    (h : latticeAdj x y) (p : ℝ × ℝ) (hp : p ∈ segment ℝ (exitPoint dual x) (exitPoint dual y))
    (hb : p ∈ commonBoundary n) : ∃ s : Fin 4, p ∈ exitArc n s := by
  rcases lt_or_gt_of_ne (boundary_edge_exit_off_arc_endpoints n dual x y h p hp hb) with h|h
  · by_cases hh : 0 ≤ p.2
    · refine ⟨1,hb,?_⟩
      change |p.1| < p.2
      simpa only [abs_of_nonneg hh] using h
    · refine ⟨3,hb,?_⟩
      change p.2 < -|p.1|
      rw [abs_of_neg (lt_of_not_ge hh)] at h
      linarith
  · by_cases hh : 0 ≤ p.1
    · refine ⟨2,hb,?_⟩
      change |p.2| < p.1
      simpa only [abs_of_nonneg hh] using h
    · refine ⟨0,hb,?_⟩
      change p.1 < -|p.2|
      rw [abs_of_neg (lt_of_not_ge hh)] at h
      linarith

theorem commonExit_monotone (n : ℕ) (d : Bool) (s : Fin 4)
    {ω η : Environment} (h : ω ≤ η) : CommonExit n d s ω → CommonExit n d s η := by
  have edge {x y : Vertex} (he : openAdj ω x y) : openAdj η x y := by
    obtain ⟨p,hp⟩ := he
    have q := h (edgeOfAdjacent x y p)
    rw [hp] at q
    exact ⟨p,le_antisymm le_top q⟩
  rintro ⟨x,y,p,hxy,hs,hi,houtside,f,hf,hy,hrest⟩
  exact ⟨x,y,p,edge hxy,hs,hi,houtside,f,hf,hy,fun i => ⟨edge (hrest i).1,(hrest i).2⟩⟩

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.physical_vertices_off_commonBoundary
#print axioms Q23.RepairPercolation.Harris.boundary_edge_exit_some_arc

#print axioms Q23.RepairPercolation.Harris.commonExit_monotone
