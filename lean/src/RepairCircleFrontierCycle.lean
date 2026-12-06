import RepairCircleFrontierArcs

namespace Q23.Repair
open Set
noncomputable section

/-- The two orientations crossing the ray from the central dual face. -/
def frontierRayNorth (x : Vertex) (k : ℕ) : FrontierArc :=
  ((x.1+(k:ℤ)+1,x.2),2)

def frontierRaySouth (x : Vertex) (k : ℕ) : FrontierArc :=
  ((x.1+(k:ℤ)+1,x.2+1),3)

def frontierRayWeight (x : Vertex) (L : ℕ) (e : FrontierArc) : ℤ :=
  (if e ∈ (Finset.range (L+L/4+1)).image (frontierRayNorth x) then 1 else 0) -
  (if e ∈ (Finset.range (L+L/4+1)).image (frontierRaySouth x) then 1 else 0)

private theorem frontierRayNorth_injective (x : Vertex) : Function.Injective (frontierRayNorth x) := by
  intro i j h
  have he := congrArg (fun e : FrontierArc => e.1.1) h
  dsimp [frontierRayNorth] at he
  omega

private theorem frontierRaySouth_injective (x : Vertex) : Function.Injective (frontierRaySouth x) := by
  intro i j h
  have he := congrArg (fun e : FrontierArc => e.1.1) h
  dsimp [frontierRaySouth] at he
  omega

private theorem sum_indicator_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : β → α) (hf : Function.Injective f) :
    (∑ e ∈ s, if e ∈ t.image f then (1:ℤ) else 0) =
      ∑ i ∈ t, if f i ∈ s then (1:ℤ) else 0 := by
  classical
  rw [← Finset.sum_filter,← Finset.sum_filter]
  have hh : s.filter (fun e => e ∈ t.image f) =
      (t.filter (fun d => f d ∈ s)).image f := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨hs,i,hi,rfl⟩
      exact ⟨i,⟨hi,hs⟩,rfl⟩
    · rintro ⟨i,⟨hi,hs⟩,rfl⟩
      exact ⟨hs,i,hi,rfl⟩
  rw [hh,Finset.sum_image (fun i _ j _ h => hf h)]

private theorem norm_signed_indicator {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (a b : Vertex) :
    (if 0 < S.indicator a.1 a.2 - S.indicator b.1 b.2 then (1:ℤ) else 0) -
      (if 0 < -(S.indicator a.1 a.2 - S.indicator b.1 b.2) then (1:ℤ) else 0) =
      S.indicator a.1 a.2 - S.indicator b.1 b.2 := by
  classical
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  unfold CircleFaceSeparator.indicator
  by_cases h : (i,j) ∈ S.faces <;> by_cases h' : (k,l) ∈ S.faces <;> simp [h,h']

theorem CircleFaceSeparator.arcSupport_ray_weight {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) :
    (∑ e ∈ S.arcSupport, frontierRayWeight x L e) = 1 := by
  classical
  simp only [frontierRayWeight,Finset.sum_sub_distrib]
  rw [sum_indicator_image _ _ _ (frontierRayNorth_injective x),
    sum_indicator_image _ _ _ (frontierRaySouth_injective x),← Finset.sum_sub_distrib]
  refine Eq.trans ?_ S.east_ray_flux
  apply Finset.sum_congr rfl
  intro k _
  have h20 : (2:Fin 4) ≠ 0 := by decide
  have h21 : (2:Fin 4) ≠ 1 := by decide
  have h30 : (3:Fin 4) ≠ 0 := by decide
  have h31 : (3:Fin 4) ≠ 1 := by decide
  have h32 : (3:Fin 4) ≠ 2 := by decide
  simp only [S.mem_arcSupport,arcFlux,frontierRayNorth,frontierRaySouth,h20,h21,h30,h31,h32,
    if_false,if_true,add_sub_cancel_right]
  exact norm_signed_indicator S (x.1+(k:ℤ)+1-1,x.2) (x.1+(k:ℤ)+1,x.2)

def frontierPhysicalEdge (e : FrontierArc) : Edge :=
  if e.2 = 0 then circleHorizontalEdge e.1.1 e.1.2 else
    if e.2 = 1 then circleHorizontalEdge (e.1.1-1) e.1.2 else
    if e.2 = 2 then circleVerticalEdge e.1.1 e.1.2 else circleVerticalEdge e.1.1 (e.1.2-1)

theorem CircleFaceSeparator.frontier_edge_isOpen {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (e : FrontierArc) (he : e ∈ S.arcSupport) :
    ω (frontierPhysicalEdge e) = true := by
  have h := (S.mem_arcSupport e).mp he
  rcases e with ⟨⟨i,j⟩,d⟩
  fin_cases d
  · have h' : 0 < S.east i j := by simpa [arcFlux] using h
    simpa [frontierPhysicalEdge] using S.east_open i j h'.ne'
  · have h' : 0 < -S.east (i-1) j := by simpa [arcFlux] using h
    simpa [frontierPhysicalEdge] using S.east_open (i-1) j (by omega)
  · have h20 : (2:Fin 4) ≠ 0 := by decide
    have h21 : (2:Fin 4) ≠ 1 := by decide
    have h' : 0 < S.north i j := by simpa [arcFlux,h20,h21] using h
    simpa [frontierPhysicalEdge,h20,h21] using S.north_open i j h'.ne'
  · have h30 : (3:Fin 4) ≠ 0 := by decide
    have h31 : (3:Fin 4) ≠ 1 := by decide
    have h32 : (3:Fin 4) ≠ 2 := by decide
    have h' : 0 < -S.north i (j-1) := by simpa [arcFlux,h30,h31,h32] using h
    simpa [frontierPhysicalEdge,h30,h31,h32] using S.north_open i (j-1) (by omega)

/-- The verified directed simple open cycle extracted from the actual
frontier has strictly positive signed crossing of the central ray. -/
theorem CircleFaceSeparator.exists_open_positive_cycle {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) :
    ∃ C : SimpleDirectedCycle frontierSrc frontierDst S.arcSupport,
      (∀ i, ω (frontierPhysicalEdge (C.edge i)) = true) ∧
      0 < ∑ i, frontierRayWeight x L (C.edge i) := by
  classical
  have h : 0 < ∑ e ∈ S.arcSupport, frontierRayWeight x L e := by
    rw [S.arcSupport_ray_weight]
    norm_num
  obtain ⟨C,hC⟩ := directedCycle_positive_of_balanced
    frontierSrc frontierDst S.arcSupport (frontierRayWeight x L) S.arcSupport_balanced h
  exact ⟨C,fun i => S.frontier_edge_isOpen _ (C.mem_support i),hC⟩

theorem CircleFaceSeparator.exists_open_odd_cycle {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) :
    ∃ C : SimpleDirectedCycle frontierSrc frontierDst S.arcSupport,
      (∀ i, ω (frontierPhysicalEdge (C.edge i)) = true) ∧
      Odd (∑ i, frontierRayWeight x L (C.edge i)) := by
  classical
  have h : Odd (∑ e ∈ S.arcSupport, frontierRayWeight x L e) := by
    rw [S.arcSupport_ray_weight]
    norm_num
  obtain ⟨C,hC⟩ := directedCycle_odd_of_balanced
    frontierSrc frontierDst S.arcSupport (frontierRayWeight x L) S.arcSupport_balanced h
  exact ⟨C,fun i => S.frontier_edge_isOpen _ (C.mem_support i),hC⟩

#print axioms CircleFaceSeparator.exists_open_odd_cycle
#print axioms CircleFaceSeparator.arcSupport_ray_weight
#print axioms CircleFaceSeparator.frontier_edge_isOpen
#print axioms CircleFaceSeparator.exists_open_positive_cycle
end
end Q23.Repair
