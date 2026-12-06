import RepairCircleRayParity
import RepairCircleFrontierPolygon

open Set
namespace Q23.Repair
noncomputable section

private theorem rayNorth_inj (x : Vertex) : Function.Injective (frontierRayNorth x) := by
  intro i j h
  have he := congrArg (fun e : FrontierArc => e.1.1) h
  dsimp [frontierRayNorth] at he
  omega

private theorem raySouth_inj (x : Vertex) : Function.Injective (frontierRaySouth x) := by
  intro i j h
  have he := congrArg (fun e : FrontierArc => e.1.1) h
  dsimp [frontierRaySouth] at he
  omega

private theorem sum_ray_indicator {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : β → α) (hf : Function.Injective f) :
    (∑ e ∈ s, if e ∈ t.image f then (1:ℤ) else 0) =
      ∑ i ∈ t, if f i ∈ s then (1:ℤ) else 0 := by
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

/-- Signed count of the two orientations at a single lattice column. -/
def CertifiedFrontierPolygon.rayColumnWeight {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S) (k : ℕ) : ℤ :=
  let edges := Finset.univ.image P.cycle.edge
  (if frontierRayNorth x k ∈ edges then 1 else 0) -
    (if frontierRaySouth x k ∈ edges then 1 else 0)

theorem CertifiedFrontierPolygon.sum_rayColumnWeight {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S) :
    (∑ k ∈ Finset.range (L+L/4+1), P.rayColumnWeight k) =
      ∑ i, frontierRayWeight x L (P.cycle.edge i) := by
  classical
  rw [← Finset.sum_image (g := P.cycle.edge) (f := frontierRayWeight x L) (fun i _ j _ h => P.cycle.edge_injective h)]
  simp only [frontierRayWeight,Finset.sum_sub_distrib,CertifiedFrontierPolygon.rayColumnWeight]
  rw [sum_ray_indicator _ _ _ (rayNorth_inj x),sum_ray_indicator _ _ _ (raySouth_inj x)]

private theorem frontier_vertical_arc_iff {e : FrontierArc} {a b : ℤ} :
    (frontierSrc e = (a,b) ∧ frontierDst e = (a,b+1)) ↔ e = ((a,b),2) := by
  rcases e with ⟨⟨i,j⟩,d⟩
  fin_cases d
  all_goals
    first
    | change (frontierSrc ((i,j),0) = (a,b) ∧ frontierDst ((i,j),0) = (a,b+1)) ↔
        (((i,j),0):FrontierArc) = ((a,b),2)
    | change (frontierSrc ((i,j),1) = (a,b) ∧ frontierDst ((i,j),1) = (a,b+1)) ↔
        (((i,j),1):FrontierArc) = ((a,b),2)
    | change (frontierSrc ((i,j),2) = (a,b) ∧ frontierDst ((i,j),2) = (a,b+1)) ↔
        (((i,j),2):FrontierArc) = ((a,b),2)
    | change (frontierSrc ((i,j),3) = (a,b) ∧ frontierDst ((i,j),3) = (a,b+1)) ↔
        (((i,j),3):FrontierArc) = ((a,b),2)
  all_goals
    norm_num [frontierSrc,frontierDst,directionStep,Prod.mk.injEq,Fin.mk_eq_mk,Fin.val_ofNat,
      show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide] <;>
    omega

private theorem frontier_vertical_reverse_arc_iff {e : FrontierArc} {a b : ℤ} :
    (frontierSrc e = (a,b+1) ∧ frontierDst e = (a,b)) ↔ e = ((a,b+1),3) := by
  rcases e with ⟨⟨i,j⟩,d⟩
  fin_cases d
  all_goals
    first
    | change (frontierSrc ((i,j),0) = (a,b+1) ∧ frontierDst ((i,j),0) = (a,b)) ↔
        (((i,j),0):FrontierArc) = ((a,b+1),3)
    | change (frontierSrc ((i,j),1) = (a,b+1) ∧ frontierDst ((i,j),1) = (a,b)) ↔
        (((i,j),1):FrontierArc) = ((a,b+1),3)
    | change (frontierSrc ((i,j),2) = (a,b+1) ∧ frontierDst ((i,j),2) = (a,b)) ↔
        (((i,j),2):FrontierArc) = ((a,b+1),3)
    | change (frontierSrc ((i,j),3) = (a,b+1) ∧ frontierDst ((i,j),3) = (a,b)) ↔
        (((i,j),3):FrontierArc) = ((a,b+1),3)
  all_goals
    norm_num [frontierSrc,frontierDst,directionStep,Prod.mk.injEq,Fin.mk_eq_mk,Fin.val_ofNat,
      show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide] <;>
    omega

private theorem ray_cycleNext_rotate {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cycleNext n hn i = finRotate n i := by
  apply Fin.ext
  rw [finRotate_val_if_last]
  change (i.val+1)%n = _
  split_ifs with h
  · rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)

private theorem vertical_arc_in_cycle_iff {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S)
    (D : JordanDisk) (htrace : P.trace = D.boundary) (k : ℕ) :
    (P.toEndpointLatticeCircle D htrace).crossesCellSide (x.1+(k:ℤ)+1) x.2 ↔
      frontierRayNorth x k ∈ Finset.univ.image P.cycle.edge ∨
      frontierRaySouth x k ∈ Finset.univ.image P.cycle.edge := by
  simp only [EndpointLatticeCircle.crossesCellSide,CertifiedFrontierPolygon.toEndpointLatticeCircle,
    Function.comp_apply,ray_cycleNext_rotate,← P.cycle.joins,
    frontier_vertical_arc_iff,frontier_vertical_reverse_arc_iff,Finset.mem_image,Finset.mem_univ,true_and,
    frontierRayNorth,frontierRaySouth]
  exact exists_or

private theorem not_both_ray_orientations {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S) (k : ℕ)
    (hn : frontierRayNorth x k ∈ Finset.univ.image P.cycle.edge)
    (hs : frontierRaySouth x k ∈ Finset.univ.image P.cycle.edge) : False := by
  obtain ⟨inorth,_,hnorth⟩ := Finset.mem_image.mp hn
  obtain ⟨isouth,_,hsouth⟩ := Finset.mem_image.mp hs
  have hn := P.cycle.mem_support inorth
  have hs := P.cycle.mem_support isouth
  rw [hnorth, S.mem_arcSupport] at hn
  rw [hsouth, S.mem_arcSupport] at hs
  have hp : 0 < S.north (x.1+(k:ℤ)+1) x.2 := by
    simpa [CircleFaceSeparator.arcFlux,frontierRayNorth,
      show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide] using hn
  have hq : 0 < -S.north (x.1+(k:ℤ)+1) x.2 := by
    simpa [CircleFaceSeparator.arcFlux,frontierRaySouth,
      show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 2 by decide] using hs
  omega

theorem CertifiedFrontierPolygon.rayColumnWeight_cases {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S) (k : ℕ) :
    P.rayColumnWeight k = -1 ∨ P.rayColumnWeight k = 0 ∨ P.rayColumnWeight k = 1 := by
  classical
  by_cases hn : frontierRayNorth x k ∈ Finset.univ.image P.cycle.edge <;>
    by_cases hs : frontierRaySouth x k ∈ Finset.univ.image P.cycle.edge <;>
    norm_num [CertifiedFrontierPolygon.rayColumnWeight,hn,hs]

theorem CertifiedFrontierPolygon.rayColumnWeight_ne_zero_iff {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (P : CertifiedFrontierPolygon S) (D : JordanDisk)
    (htrace : P.trace = D.boundary) (k : ℕ) :
    P.rayColumnWeight k ≠ 0 ↔
      (P.toEndpointLatticeCircle D htrace).crossesCellSide (x.1+(k:ℤ)+1) x.2 := by
  rw [vertical_arc_in_cycle_iff]
  classical
  by_cases hn : frontierRayNorth x k ∈ Finset.univ.image P.cycle.edge <;>
    by_cases hs : frontierRaySouth x k ∈ Finset.univ.image P.cycle.edge
  · exact (not_both_ray_orientations P k hn hs).elim
  all_goals norm_num [CertifiedFrontierPolygon.rayColumnWeight,hn,hs]

#print axioms CertifiedFrontierPolygon.sum_rayColumnWeight
#print axioms CertifiedFrontierPolygon.rayColumnWeight_ne_zero_iff

private theorem diff_nonzero_mem_faces {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (u v : Vertex)
    (h : S.indicator u.1 u.2 - S.indicator v.1 v.2 ≠ 0) :
    u ∈ S.faces ∨ v ∈ S.faces := by
  classical
  by_contra! hn
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  exact h (by simp [CircleFaceSeparator.indicator,hn.1,hn.2])

private theorem arcSupport_fst_exact_upper {x : Vertex} {L : ℕ} {ω : Environment}
    {S : CircleFaceSeparator x L ω} (e : FrontierArc) (he : e ∈ S.arcSupport) :
    (frontierSrc e).1 ≤ x.1+((L+L/4+1:ℕ):ℤ) ∧
      (frontierDst e).1 ≤ x.1+((L+L/4+1:ℕ):ℤ) := by
  have face_upper (u : Vertex) (hu : u ∈ S.faces) :
      u.1 ≤ x.1+((L+L/4:ℕ):ℤ) := by
    have h := S.outer hu
    simp only [circleSeedFaces,Set.mem_prod,Set.mem_Icc] at h
    exact h.1.2
  have hf := (S.mem_arcSupport e).mp he
  rcases e with ⟨⟨i,j⟩,d⟩
  fin_cases d
  · have h : S.indicator i j - S.indicator i (j-1) ≠ 0 :=
      (show 0 < S.indicator i j - S.indicator i (j-1) from
        by simpa [CircleFaceSeparator.arcFlux,CircleFaceSeparator.east] using hf).ne'
    rcases diff_nonzero_mem_faces S (i,j) (i,j-1) h with hm | hm <;>
      have hh := face_upper _ hm <;>
      simp [frontierSrc,frontierDst,directionStep] <;> dsimp at hh <;> omega
  · have h' : 0 < -(S.indicator (i-1) j - S.indicator (i-1) (j-1)) := by
      simpa [CircleFaceSeparator.arcFlux,CircleFaceSeparator.east] using hf
    have h : S.indicator (i-1) j - S.indicator (i-1) (j-1) ≠ 0 := by omega
    rcases diff_nonzero_mem_faces S (i-1,j) (i-1,j-1) h with hm | hm <;>
      have hh := face_upper _ hm <;>
      simp [frontierSrc,frontierDst,directionStep] <;> dsimp at hh <;> omega
  · have h20 : (2:Fin 4) ≠ 0 := by decide
    have h21 : (2:Fin 4) ≠ 1 := by decide
    have h : S.indicator (i-1) j - S.indicator i j ≠ 0 :=
      (show 0 < S.indicator (i-1) j - S.indicator i j from
        by simpa [CircleFaceSeparator.arcFlux,CircleFaceSeparator.north,h20,h21] using hf).ne'
    rcases diff_nonzero_mem_faces S (i-1,j) (i,j) h with hm | hm <;>
      have hh := face_upper _ hm <;>
      simp [frontierSrc,frontierDst,directionStep,h20,h21] <;> dsimp at hh <;> omega
  · have h30 : (3:Fin 4) ≠ 0 := by decide
    have h31 : (3:Fin 4) ≠ 1 := by decide
    have h32 : (3:Fin 4) ≠ 2 := by decide
    have h' : 0 < -(S.indicator (i-1) (j-1) - S.indicator i (j-1)) := by
      simpa [CircleFaceSeparator.arcFlux,CircleFaceSeparator.north,h30,h31,h32] using hf
    have h : S.indicator (i-1) (j-1) - S.indicator i (j-1) ≠ 0 := by omega
    rcases diff_nonzero_mem_faces S (i-1,j-1) (i,j-1) h with hm | hm <;>
      have hh := face_upper _ hm <;>
      simp [frontierSrc,frontierDst,directionStep,h30,h31,h32] <;> dsimp at hh <;> omega

theorem CertifiedFrontierPolygon.trace_fst_exact_upper
    {x : Vertex} {L : ℕ} {ω : Environment} {S : CircleFaceSeparator x L ω}
    (P : CertifiedFrontierPolygon S) {z : Plane} (hz : z ∈ P.trace) :
    z.1 ≤ ((x.1+((L+L/4+1:ℕ):ℤ) : ℤ) : ℝ) := by
  obtain ⟨i,hi⟩ := hz
  obtain ⟨u,v,hu,hv,huv,hz⟩ := hi
  obtain ⟨h₁,h₂⟩ := arcSupport_fst_exact_upper _ (P.cycle.mem_support i)
  have hs : ((frontierSrc (P.cycle.edge i)).1:ℝ) ≤
      ((x.1+((L+L/4+1:ℕ):ℤ) : ℤ) : ℝ) := by exact_mod_cast h₁
  have ht : ((frontierDst (P.cycle.edge i)).1:ℝ) ≤
      ((x.1+((L+L/4+1:ℕ):ℤ) : ℤ) : ℝ) := by exact_mod_cast h₂
  have h := congrArg Prod.fst hz
  change u*((frontierSrc (P.cycle.edge i)).1:ℝ) +
    v*((frontierDst (P.cycle.edge i)).1:ℝ) = z.1 at h
  calc
    z.1 = u*((frontierSrc (P.cycle.edge i)).1:ℝ) +
      v*((frontierDst (P.cycle.edge i)).1:ℝ) := h.symm
    _ ≤ u*((x.1+((L+L/4+1:ℕ):ℤ) : ℤ) : ℝ) +
      v*((x.1+((L+L/4+1:ℕ):ℤ) : ℤ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hs hu) (mul_le_mul_of_nonneg_left ht hv)
    _ = _ := by rw [← add_mul,huv,one_mul]

/-- An embedded disk bounded by the certified polygon contains the central
face center, with no collection of abstract crossing-side assumptions. -/
theorem CertifiedFrontierPolygon.faceCenter_mem_openDisk
    {x : Vertex} {L : ℕ} {ω : Environment} {S : CircleFaceSeparator x L ω}
    (P : CertifiedFrontierPolygon S) (D : JordanDisk) (htrace : P.trace = D.boundary) :
    latticeFaceCenter x.1 x.2 ∈ D.openDisk := by
  have hbound : ∀ z ∈ D.boundary, z.1 ≤ ((x.1+((L+L/4+1:ℕ):ℤ) : ℤ) : ℝ) := by
    rw [← htrace]
    exact fun _ hz => P.trace_fst_exact_upper hz
  have hend : latticeFaceCenter (x.1+((L+L/4+1:ℕ):ℤ)) x.2 ∉ D.openDisk := by
    intro h
    have hc : latticeFaceCenter (x.1+((L+L/4+1:ℕ):ℤ)) x.2 ∈ D.closedDisk := by
      rw [← D.closure_openDisk]
      exact subset_closure h
    have hmax := D.closedDisk_fst_le_of_boundary _ hbound _ hc
    change ((x.1+((L+L/4+1:ℕ):ℤ) : ℤ) : ℝ)+1/2 ≤ _ at hmax
    linarith
  have hodd : Odd (∑ k ∈ Finset.range (L+L/4+1), P.rayColumnWeight k) := by
    rw [P.sum_rayColumnWeight]
    exact P.oddRay
  exact (P.toEndpointLatticeCircle D htrace).faceCenter_mem_of_odd_ray x.1 x.2
    (L+L/4+1) P.rayColumnWeight (fun k _ => P.rayColumnWeight_cases k)
    (fun k _ => P.rayColumnWeight_ne_zero_iff D htrace k) hend hodd

#print axioms CertifiedFrontierPolygon.trace_fst_exact_upper
#print axioms CertifiedFrontierPolygon.faceCenter_mem_openDisk
end
end Q23.Repair
