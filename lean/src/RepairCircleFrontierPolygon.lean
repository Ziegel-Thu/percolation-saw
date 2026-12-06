import RepairCircleFrontierCycle
import RepairDiskTopology

namespace Q23.Repair
open Set

private theorem directionStep_zero : directionStep 0 = (1,0) := by decide
private theorem directionStep_one : directionStep 1 = (-1,0) := by decide
private theorem directionStep_two : directionStep 2 = (0,1) := by decide
private theorem directionStep_three : directionStep 3 = (0,-1) := by decide

private theorem directionStep_cases (d : Fin 4) :
    directionStep d = (1,0) ∨ directionStep d = (-1,0) ∨
    directionStep d = (0,1) ∨ directionStep d = (0,-1) := by
  fin_cases d
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inl (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))

theorem frontierAdjacent (e : FrontierArc) : latticeAdj (frontierSrc e) (frontierDst e) := by
  rcases e with ⟨⟨i,j⟩,d⟩
  rcases directionStep_cases d with h|h|h|h <;>
    simp [latticeAdj,frontierSrc,frontierDst,h,
      show i-(i+1) = -1 by omega,show i-(i+(-1)) = 1 by omega,
      show j-(j+1) = -1 by omega,show j-(j+(-1)) = 1 by omega]

theorem frontierPhysicalEdge_actual (e : FrontierArc) :
    frontierPhysicalEdge e = edgeOfAdjacent _ _ (frontierAdjacent e) := by
  rcases e with ⟨⟨i,j⟩,d⟩
  fin_cases d <;> apply Subtype.ext <;>
    simp [frontierPhysicalEdge,circleHorizontalEdge,circleVerticalEdge,edgeOfAdjacent,
      frontierSrc,frontierDst,directionStep_zero,directionStep_one,directionStep_two,directionStep_three,show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide,
      Sym2.eq_swap,sub_eq_add_neg]

def frontierSegment (e : FrontierArc) : Set Plane :=
  segment ℝ (endpointVertexPoint (frontierSrc e)) (endpointVertexPoint (frontierDst e))

private theorem horizontal_segment_bounds {i j : ℤ} {p : Plane}
    (hp : p ∈ segment ℝ (endpointVertexPoint (i,j)) (endpointVertexPoint (i+1,j))) :
    (i:ℝ) ≤ p.1 ∧ p.1 ≤ (i:ℝ)+1 ∧ p.2 = (j:ℝ) := by
  obtain ⟨a,b,ha,hb,hab,hp⟩ := hp
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  change a*(i:ℝ)+b*((i+1:ℤ):ℝ) = p.1 at hx
  change a*(j:ℝ)+b*(j:ℝ) = p.2 at hy
  push_cast at hx
  refine ⟨?_,?_,?_⟩ <;> nlinarith [congrArg (fun t : ℝ => t*(i:ℝ)) hab,
    congrArg (fun t : ℝ => t*(j:ℝ)) hab]

private theorem vertical_segment_bounds {i j : ℤ} {p : Plane}
    (hp : p ∈ segment ℝ (endpointVertexPoint (i,j)) (endpointVertexPoint (i,j+1))) :
    p.1 = (i:ℝ) ∧ (j:ℝ) ≤ p.2 ∧ p.2 ≤ (j:ℝ)+1 := by
  obtain ⟨a,b,ha,hb,hab,hp⟩ := hp
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  change a*(i:ℝ)+b*(i:ℝ) = p.1 at hx
  change a*(j:ℝ)+b*((j+1:ℤ):ℝ) = p.2 at hy
  push_cast at hy
  refine ⟨?_,?_,?_⟩ <;> nlinarith [congrArg (fun t : ℝ => t*(i:ℝ)) hab,
    congrArg (fun t : ℝ => t*(j:ℝ)) hab]

private theorem east_avoids_inner {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (i j : ℤ) (h : S.east i j ≠ 0) :
    Disjoint (segment ℝ (endpointVertexPoint (i,j)) (endpointVertexPoint (i+1,j)))
      (geometricBox (endpointVertexPoint x) L) := by
  classical
  apply Set.disjoint_left.mpr
  intro p hp hpi
  obtain ⟨ha,hb,hc⟩ := horizontal_segment_bounds hp
  change |p.1-(x.1:ℝ)| ≤ L ∧ |p.2-(x.2:ℝ)| ≤ L at hpi
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hpi.1
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hpi.2
  have hi₀ : x.1-(L:ℤ)-1 ≤ i := by exact_mod_cast (show (x.1:ℝ)-(L:ℝ)-1 ≤ i by linarith)
  have hi₁ : i ≤ x.1+(L:ℤ) := by exact_mod_cast (show (i:ℝ) ≤ (x.1:ℝ)+L by linarith)
  have hj₀ : x.2-(L:ℤ) ≤ j := by exact_mod_cast (show (x.2:ℝ)-(L:ℝ) ≤ j by linarith)
  have hj₁ : j ≤ x.2+(L:ℤ) := by exact_mod_cast (show (j:ℝ) ≤ (x.2:ℝ)+L by linarith)
  have ha' : (i,j) ∈ S.faces := S.inner ⟨⟨hi₀,hi₁⟩,⟨by omega,hj₁⟩⟩
  have hb' : (i,j-1) ∈ S.faces := S.inner ⟨⟨hi₀,hi₁⟩,⟨by omega,by omega⟩⟩
  exact h (by simp [CircleFaceSeparator.east,CircleFaceSeparator.indicator,ha',hb'])

private theorem north_avoids_inner {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (i j : ℤ) (h : S.north i j ≠ 0) :
    Disjoint (segment ℝ (endpointVertexPoint (i,j)) (endpointVertexPoint (i,j+1)))
      (geometricBox (endpointVertexPoint x) L) := by
  classical
  apply Set.disjoint_left.mpr
  intro p hp hpi
  obtain ⟨ha,hb,hc⟩ := vertical_segment_bounds hp
  change |p.1-(x.1:ℝ)| ≤ L ∧ |p.2-(x.2:ℝ)| ≤ L at hpi
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hpi.1
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hpi.2
  have hi₀ : x.1-(L:ℤ) ≤ i := by exact_mod_cast (show (x.1:ℝ)-(L:ℝ) ≤ i by linarith)
  have hi₁ : i ≤ x.1+(L:ℤ) := by exact_mod_cast (show (i:ℝ) ≤ (x.1:ℝ)+L by linarith)
  have hj₀ : x.2-(L:ℤ)-1 ≤ j := by exact_mod_cast (show (x.2:ℝ)-(L:ℝ)-1 ≤ j by linarith)
  have hj₁ : j ≤ x.2+(L:ℤ) := by exact_mod_cast (show (j:ℝ) ≤ (x.2:ℝ)+L by linarith)
  have ha' : (i-1,j) ∈ S.faces := S.inner ⟨⟨by omega,by omega⟩,⟨hj₀,hj₁⟩⟩
  have hb' : (i,j) ∈ S.faces := S.inner ⟨⟨by omega,hi₁⟩,⟨hj₀,hj₁⟩⟩
  exact h (by simp [CircleFaceSeparator.north,CircleFaceSeparator.indicator,ha',hb'])

theorem CircleFaceSeparator.frontier_segment_avoids_inner {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (e : FrontierArc) (he : e ∈ S.arcSupport) :
    Disjoint (frontierSegment e) (geometricBox (endpointVertexPoint x) L) := by
  have h := (S.mem_arcSupport e).mp he
  rcases e with ⟨⟨i,j⟩,d⟩
  fin_cases d
  · have h' : 0 < S.east i j := by simpa [CircleFaceSeparator.arcFlux] using h
    simpa [frontierSegment,frontierSrc,frontierDst,directionStep_zero,directionStep_one,directionStep_two,directionStep_three] using east_avoids_inner S i j h'.ne'
  · have h' : 0 < -S.east (i-1) j := by simpa [CircleFaceSeparator.arcFlux] using h
    have hb := east_avoids_inner S (i-1) j (by omega)
    rw [segment_symm] at hb
    simpa [frontierSegment,frontierSrc,frontierDst,directionStep_zero,directionStep_one,directionStep_two,directionStep_three,sub_eq_add_neg] using hb
  · have h20 : (2:Fin 4) ≠ 0 := by decide
    have h21 : (2:Fin 4) ≠ 1 := by decide
    have h' : 0 < S.north i j := by simpa [CircleFaceSeparator.arcFlux,h20,h21] using h
    simpa [frontierSegment,frontierSrc,frontierDst,directionStep_zero,directionStep_one,directionStep_two,directionStep_three,h20,h21] using north_avoids_inner S i j h'.ne'
  · have h30 : (3:Fin 4) ≠ 0 := by decide
    have h31 : (3:Fin 4) ≠ 1 := by decide
    have h32 : (3:Fin 4) ≠ 2 := by decide
    have h' : 0 < -S.north i (j-1) := by simpa [CircleFaceSeparator.arcFlux,h30,h31,h32] using h
    have hb := north_avoids_inner S i (j-1) (by omega)
    rw [segment_symm] at hb
    simpa [frontierSegment,frontierSrc,frontierDst,directionStep_zero,directionStep_one,directionStep_two,directionStep_three,h30,h31,h32,sub_eq_add_neg] using hb

private theorem convex_geometricBox (x : Plane) (r : ℝ) : Convex ℝ (geometricBox x r) := by
  have h : geometricBox x r = Icc (x.1-r) (x.1+r) ×ˢ Icc (x.2-r) (x.2+r) := by
    ext p
    change (|p.1-x.1| ≤ r ∧ |p.2-x.2| ≤ r) ↔ _
    simp only [abs_le,Set.mem_prod,Set.mem_Icc]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [h]
  exact convex_Icc _ _ |>.prod (convex_Icc _ _)

theorem CircleFaceSeparator.frontier_segment_in_outer {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (hL : 1 ≤ L) (h4 : 4 ∣ L)
    (e : FrontierArc) (he : e ∈ S.arcSupport) :
    frontierSegment e ⊆ geometricBox (endpointVertexPoint x) (2*(L:ℝ)) := by
  have h := S.arcSupport_box e he
  have hRad : L+L/4+3 ≤ 2*L := by obtain ⟨a,ha⟩ := h4; omega
  have bound (p q : ℤ) (h0 : q-((L+L/4:ℕ):ℤ)-2 ≤ p)
      (h1 : p ≤ q+((L+L/4:ℕ):ℤ)+2) :
      |(p:ℝ)-(q:ℝ)| ≤ ((L+L/4+2:ℕ):ℝ) := by
    have ha : -(↑(L+L/4+2:ℕ):ℤ) ≤ p-q := by omega
    have hb : p-q ≤ (↑(L+L/4+2:ℕ):ℤ) := by omega
    have hr₀ := (Int.cast_le (R:=ℝ)).mpr ha
    have hr₁ := (Int.cast_le (R:=ℝ)).mpr hb
    push_cast at hr₀ hr₁ ⊢
    exact abs_le.mpr ⟨hr₀,hr₁⟩
  have hs₀ := bound _ _ h.1 h.2.1
  have hs₁ := bound _ _ h.2.2.1 h.2.2.2
  have hRad' : ((L+L/4+2:ℕ):ℝ)+1 ≤ 2*(L:ℝ) := by exact_mod_cast hRad
  have hstep (d : Fin 4) :
      |((directionStep d).1:ℝ)| ≤ 1 ∧ |((directionStep d).2:ℝ)| ≤ 1 := by
    rcases directionStep_cases d with h|h|h|h <;> rw [h] <;> norm_num
  apply (convex_geometricBox _ _).segment_subset
  · exact ⟨hs₀.trans (by linarith),hs₁.trans (by linarith)⟩
  · change |(((e.1.1+(directionStep e.2).1):ℤ):ℝ)-(x.1:ℝ)| ≤ _ ∧
      |(((e.1.2+(directionStep e.2).2):ℤ):ℝ)-(x.2:ℝ)| ≤ _
    push_cast
    constructor
    · rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans (le_trans (add_le_add hs₀ (hstep e.2).1) hRad')
    · rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans (le_trans (add_le_add hs₁ (hstep e.2).2) hRad')

private def reverseDir (d : Fin 4) : Fin 4 :=
  if d = 0 then 1 else if d = 1 then 0 else if d = 2 then 3 else 2

private def reverseFrontierArc (e : FrontierArc) : FrontierArc :=
  (frontierDst e,reverseDir e.2)

private theorem directionStep_injective : Function.Injective directionStep := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

private theorem reverseDir_directionStep (d : Fin 4) :
    directionStep (reverseDir d) = (-(directionStep d).1,-(directionStep d).2) := by
  fin_cases d <;> decide

private theorem reverseFrontierArc_unique (e f : FrontierArc)
    (h1 : frontierDst e = frontierSrc f) (h2 : frontierDst f = frontierSrc e) :
    f = reverseFrontierArc e := by
  apply Prod.ext
  · exact h1.symm
  · apply directionStep_injective
    change directionStep f.2 = directionStep (reverseDir e.2)
    rw [reverseDir_directionStep]
    have h1x := congrArg Prod.fst h1
    have h1y := congrArg Prod.snd h1
    have h2x := congrArg Prod.fst h2
    have h2y := congrArg Prod.snd h2
    simp only [frontierDst,frontierSrc] at h1x h1y h2x h2y
    apply Prod.ext <;> dsimp <;> omega

private theorem frontier_flux_reverse {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (e : FrontierArc) :
    S.arcFlux (reverseFrontierArc e) = -S.arcFlux e := by
  rcases e with ⟨⟨i,j⟩,d⟩
  have h0 : (⟨0,by decide⟩ : Fin 4) = 0 := by decide
  have h1 : (⟨1,by decide⟩ : Fin 4) = 1 := by decide
  have h2 : (⟨2,by decide⟩ : Fin 4) = 2 := by decide
  have h3 : (⟨3,by decide⟩ : Fin 4) = 3 := by decide
  have h20 : (2:Fin 4) ≠ 0 := by decide
  have h21 : (2:Fin 4) ≠ 1 := by decide
  have h30 : (3:Fin 4) ≠ 0 := by decide
  have h31 : (3:Fin 4) ≠ 1 := by decide
  have h32 : (3:Fin 4) ≠ 2 := by decide
  fin_cases d <;>
    norm_num [reverseFrontierArc,reverseDir,CircleFaceSeparator.arcFlux,frontierDst,
      directionStep,h0,h1,h2,h3,h20,h21,h30,h31,h32,← sub_eq_add_neg]

private theorem frontier_parity_step (e : FrontierArc) :
    ((frontierDst e).1+(frontierDst e).2)%2 =
      1-((frontierSrc e).1+(frontierSrc e).2)%2 := by
  rcases directionStep_cases e.2 with h|h|h|h <;>
    simp only [frontierDst,frontierSrc,h,add_zero] <;> omega

theorem CircleFaceSeparator.frontier_cycle_length_ge_four {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (C : SimpleDirectedCycle frontierSrc frontierDst S.arcSupport) :
    4 ≤ C.length := by
  let p : Fin C.length → ℤ := fun i =>
    ((frontierSrc (C.edge i)).1+(frontierSrc (C.edge i)).2)%2
  have hStep (i : Fin C.length) : p (finRotate C.length i) = 1-p i := by
    have h := frontier_parity_step (C.edge i)
    rwa [C.joins i] at h
  have hsum : (∑ i, p i) = (C.length:ℤ) - (∑ i, p i) := by
    calc
      _ = ∑ i, p (finRotate C.length i) := (Equiv.sum_comp (finRotate C.length) p).symm
      _ = (∑ i : Fin C.length, ((1:ℤ)-p i)) := Finset.sum_congr rfl (fun i _ => hStep i)
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hPos := C.positive
  by_contra! hn
  have h2 : C.length = 2 := by omega
  let i0 : Fin C.length := ⟨0,by omega⟩
  let i1 : Fin C.length := ⟨1,by omega⟩
  have h01 : finRotate C.length i0 = i1 := by
    apply Fin.ext
    rw [finRotate_val_if_last]
    simp [i0,i1,h2]
  have h10 : finRotate C.length i1 = i0 := by
    apply Fin.ext
    rw [finRotate_val_if_last]
    simp [i0,i1,h2]
  have hr := reverseFrontierArc_unique (C.edge i0) (C.edge i1)
    (by simpa only [h01] using C.joins i0) (by simpa only [h10] using C.joins i1)
  have hf0 := (S.mem_arcSupport _).mp (C.mem_support i0)
  have hf1 := (S.mem_arcSupport _).mp (C.mem_support i1)
  rw [hr,frontier_flux_reverse] at hf1
  omega

/-- Fully verified pre-topological data for the last local-circle step:
a real simple open lattice polygon, with odd ray intersection, bounded in
the outer square and disjoint from every point of the closed inner square. -/
structure CertifiedFrontierPolygon {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) where
  cycle : SimpleDirectedCycle frontierSrc frontierDst S.arcSupport
  length_ge_four : 4 ≤ cycle.length
  physicalOpen : ∀ i, ω (frontierPhysicalEdge (cycle.edge i)) = true
  oddRay : Odd (∑ i, frontierRayWeight x L (cycle.edge i))
  outer : ∀ i, frontierSegment (cycle.edge i) ⊆ geometricBox (endpointVertexPoint x) (2*(L:ℝ))
  avoidsInner : ∀ i, Disjoint (frontierSegment (cycle.edge i)) (geometricBox (endpointVertexPoint x) L)

theorem CircleFaceSeparator.certified_polygon_exists {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (hL : 1 ≤ L) (h4 : 4 ∣ L) :
    Nonempty (CertifiedFrontierPolygon S) := by
  obtain ⟨C,hOpen,hOdd⟩ := S.exists_open_odd_cycle
  exact ⟨⟨C,S.frontier_cycle_length_ge_four C,hOpen,hOdd,
    fun i => S.frontier_segment_in_outer hL h4 _ (C.mem_support i),
    fun i => S.frontier_segment_avoids_inner _ (C.mem_support i)⟩⟩

private theorem cycleNext_finRotate {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cycleNext n hn i = finRotate n i := by
  apply Fin.ext
  rw [finRotate_val_if_last]
  change (i.val+1)%n = _
  split_ifs with h
  · rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)

abbrev CertifiedFrontierPolygon.trace {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S) : Set Plane :=
  {p | ∃ i, p ∈ frontierSegment (P.cycle.edge i)}

/-- After a genuine disk parametrization is supplied, its polygon boundary
and the actual open-edge data realize precisely an EndpointLatticeCircle. -/
def CertifiedFrontierPolygon.toEndpointLatticeCircle {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S) (D : JordanDisk)
    (htrace : P.trace = D.boundary) : EndpointLatticeCircle where
  disk := D
  length := P.cycle.length
  length_ge_four := P.length_ge_four
  vertex := frontierSrc ∘ P.cycle.edge
  vertex_injective := P.cycle.vertex_injective
  adjacent := by
    intro i
    change latticeAdj (frontierSrc (P.cycle.edge i)) (frontierSrc (P.cycle.edge _))
    rw [cycleNext_finRotate,← P.cycle.joins]
    exact frontierAdjacent _
  trace_eq_boundary := by
    rw [← htrace]
    ext p
    apply exists_congr
    intro i
    change p ∈ segment ℝ (endpointVertexPoint (frontierSrc (P.cycle.edge i)))
      (endpointVertexPoint (frontierSrc (P.cycle.edge _))) ↔ p ∈ frontierSegment (P.cycle.edge i)
    rw [cycleNext_finRotate,← P.cycle.joins]
    rfl

theorem CertifiedFrontierPolygon.toEndpointLatticeCircle_isOpen
    {x : Vertex} {L : ℕ} {ω : Environment} {S : CircleFaceSeparator x L ω}
    (P : CertifiedFrontierPolygon S) (D : JordanDisk) (htrace : P.trace = D.boundary) :
    (P.toEndpointLatticeCircle D htrace).isOpen ω := by
  intro i
  let j := cycleNext P.cycle.length (by have := P.length_ge_four; omega) i
  have hj : frontierSrc (P.cycle.edge j) = frontierDst (P.cycle.edge i) := by
    dsimp only [j]
    rw [cycleNext_finRotate]
    exact (P.cycle.joins i).symm
  have hedge (h : latticeAdj (frontierSrc (P.cycle.edge i)) (frontierSrc (P.cycle.edge j))) :
      edgeOfAdjacent _ _ h = frontierPhysicalEdge (P.cycle.edge i) := by
    rw [frontierPhysicalEdge_actual]
    apply Subtype.ext
    change s(frontierSrc (P.cycle.edge i), frontierSrc (P.cycle.edge j)) =
      s(frontierSrc (P.cycle.edge i), frontierDst (P.cycle.edge i))
    rw [hj]
  change ω (edgeOfAdjacent (frontierSrc (P.cycle.edge i)) (frontierSrc (P.cycle.edge j)) _) = true
  rw [hedge]
  exact P.physicalOpen i

/-- Once a single point of the inner box is strictly inside the realized
Jordan disk, all of its closed inner box is, since the polygon is disjoint
from that box and its complement cannot contain a second side there. -/
theorem CertifiedFrontierPolygon.inner_of_center_inside
    {x : Vertex} {L : ℕ} {ω : Environment} {S : CircleFaceSeparator x L ω}
    (P : CertifiedFrontierPolygon S) (D : JordanDisk) (htrace : P.trace = D.boundary)
    (z : Plane) (hz : z ∈ geometricBox (endpointVertexPoint x) L)
    (hzD : z ∈ D.openDisk) :
    geometricBox (endpointVertexPoint x) L ⊆ D.openDisk := by
  have hd : Disjoint (geometricBox (endpointVertexPoint x) L) D.boundary := by
    rw [← htrace]
    apply Set.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,hi⟩ := hy'
    exact Set.disjoint_left.mp (P.avoidsInner i) hi hy
  intro y hy
  by_contra hyOpen
  have hyOut : y ∉ D.closedDisk := by
    intro hyc
    apply Set.disjoint_left.mp hd hy
    rw [D.boundary_eq_closed_sdiff_open]
    exact ⟨hyc,hyOpen⟩
  apply D.connected_avoids_boundary_outside _ ((convex_geometricBox _ _).isPreconnected) hd
    ⟨y,hy,hyOut⟩ hz
  obtain ⟨p,_,hp⟩ := hzD
  exact ⟨p,hp⟩

theorem CertifiedFrontierPolygon.outer_of_boundary
    {x : Vertex} {L : ℕ} {ω : Environment} {S : CircleFaceSeparator x L ω}
    (P : CertifiedFrontierPolygon S) (D : JordanDisk) (htrace : P.trace = D.boundary) :
    D.boundary ⊆ geometricBox (endpointVertexPoint x) (2*(L:ℝ)) := by
  rw [← htrace]
  rintro p ⟨i,hi⟩
  exact P.outer i hi

#print axioms CertifiedFrontierPolygon.toEndpointLatticeCircle_isOpen
#print axioms CertifiedFrontierPolygon.inner_of_center_inside
#print axioms CircleFaceSeparator.frontier_cycle_length_ge_four
#print axioms CircleFaceSeparator.certified_polygon_exists
#print axioms frontierPhysicalEdge_actual
#print axioms CircleFaceSeparator.frontier_segment_avoids_inner
#print axioms CircleFaceSeparator.frontier_segment_in_outer
end Q23.Repair
