import RepairLocalFailureCircle
import RepairFiniteCirculation

namespace Q23.Repair
open Set
noncomputable section

/-- A directed original lattice edge in compass order E,W,N,S. -/
abbrev FrontierArc := Vertex × Fin 4

def frontierSrc (e : FrontierArc) : Vertex := e.1

def directionStep (d : Fin 4) : Vertex :=
  if d = 0 then (1,0) else if d = 1 then (-1,0) else if d = 2 then (0,1) else (0,-1)

def frontierDst (e : FrontierArc) : Vertex :=
  (e.1.1+(directionStep e.2).1,e.1.2+(directionStep e.2).2)

private def intoAt (v : Vertex) (d : Fin 4) : FrontierArc :=
  ((v.1-(directionStep d).1,v.2-(directionStep d).2),d)

private theorem intoAt_destination (v : Vertex) (d : Fin 4) : frontierDst (intoAt v d) = v := by
  ext <;> simp [frontierDst,intoAt]

private theorem intoAt_recover (e : FrontierArc) : intoAt (frontierDst e) e.2 = e := by
  rcases e with ⟨⟨i,j⟩,d⟩
  apply Prod.ext
  · apply Prod.ext <;> simp [frontierDst,intoAt]
  · rfl

private def fromAt (v : Vertex) (d : Fin 4) : FrontierArc := (v,d)

def CircleFaceSeparator.arcFlux {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (e : FrontierArc) : ℤ :=
  if e.2 = 0 then S.east e.1.1 e.1.2 else
    if e.2 = 1 then - S.east (e.1.1-1) e.1.2 else
    if e.2 = 2 then S.north e.1.1 e.1.2 else - S.north e.1.1 (e.1.2-1)

private theorem indicator_pos_left {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (a b : Vertex)
    (h : 0 < S.indicator a.1 a.2 - S.indicator b.1 b.2) : a ∈ S.faces := by
  classical
  by_contra ha
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  unfold CircleFaceSeparator.indicator at h
  simp only [ha,if_false,zero_sub] at h
  split at h <;> omega

private def frontierBox (x : Vertex) (L : ℕ) : Finset Vertex :=
  (Finset.Icc (x.1-((L+L/4:ℕ):ℤ)-2) (x.1+((L+L/4:ℕ):ℤ)+2)) ×ˢ
    (Finset.Icc (x.2-((L+L/4:ℕ):ℤ)-2) (x.2+((L+L/4:ℕ):ℤ)+2))

def CircleFaceSeparator.arcSupport {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) : Finset FrontierArc :=
  (frontierBox x L ×ˢ Finset.univ).filter (fun e => 0 < S.arcFlux e)

theorem CircleFaceSeparator.mem_arcSupport {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (e : FrontierArc) :
    e ∈ S.arcSupport ↔ 0 < S.arcFlux e := by
  rw [arcSupport,Finset.mem_filter,Finset.mem_product]
  simp only [Finset.mem_univ,and_true]
  refine ⟨And.right,fun hp => ⟨?_,hp⟩⟩
  have hB (a : Vertex) (ha : a ∈ S.faces) :
      x.1-((L+L/4:ℕ):ℤ)-1 ≤ a.1 ∧ a.1 ≤ x.1+((L+L/4:ℕ):ℤ) ∧
      x.2-((L+L/4:ℕ):ℤ)-1 ≤ a.2 ∧ a.2 ≤ x.2+((L+L/4:ℕ):ℤ) := by
    have h := S.outer ha
    simp only [circleSeedFaces,Set.mem_prod,Set.mem_Icc] at h
    exact ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩
  rcases e with ⟨⟨i,j⟩,d⟩
  simp only [frontierBox,Finset.mem_product,Finset.mem_Icc]
  fin_cases d
  · have h : 0 < S.indicator i j - S.indicator i (j-1) := by simpa [arcFlux,east] using hp
    have := hB (i,j) (indicator_pos_left S (i,j) (i,j-1) h)
    dsimp at this
    omega
  · have h : 0 < S.indicator (i-1) (j-1) - S.indicator (i-1) j := by
      simpa [arcFlux,east,neg_sub] using hp
    have := hB (i-1,j-1) (indicator_pos_left S (i-1,j-1) (i-1,j) h)
    dsimp at this
    omega
  · have h : 0 < S.indicator (i-1) j - S.indicator i j := by simpa [arcFlux,north] using hp
    have := hB (i-1,j) (indicator_pos_left S (i-1,j) (i,j) h)
    dsimp at this
    omega
  · have h : 0 < S.indicator i (j-1) - S.indicator (i-1) (j-1) := by
      simpa [arcFlux,north,neg_sub] using hp
    have := hB (i,j-1) (indicator_pos_left S (i,j-1) (i-1,j-1) h)
    dsimp at this
    omega

theorem CircleFaceSeparator.arcSupport_box {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (e : FrontierArc) (he : e ∈ S.arcSupport) :
    x.1-((L+L/4:ℕ):ℤ)-2 ≤ e.1.1 ∧ e.1.1 ≤ x.1+((L+L/4:ℕ):ℤ)+2 ∧
    x.2-((L+L/4:ℕ):ℤ)-2 ≤ e.1.2 ∧ e.1.2 ≤ x.2+((L+L/4:ℕ):ℤ)+2 := by
  have hh := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  simp only [frontierBox,Finset.mem_product,Finset.mem_Icc] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2.1,hh.2.2⟩

private theorem sum_endpoint_indicator (s : Finset FrontierArc) (v : Vertex)
    (endpoint : FrontierArc → Vertex) (lift : Fin 4 → FrontierArc)
    (hinj : Function.Injective lift)
    (hEnd : ∀ d, endpoint (lift d) = v)
    (hCover : ∀ e, endpoint e = v → ∃ d, lift d = e) :
    (∑ e ∈ s, if endpoint e = v then (1:ℤ) else 0) =
      ∑ d, if lift d ∈ s then (1:ℤ) else 0 := by
  classical
  rw [← Finset.sum_filter,← Finset.sum_filter]
  have heq : s.filter (fun e => endpoint e = v) =
      (Finset.univ.filter (fun d => lift d ∈ s)).image lift := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hs,he⟩
      obtain ⟨d,rfl⟩ := hCover e he
      exact ⟨d,hs,rfl⟩
    · rintro ⟨d,hs,rfl⟩
      exact ⟨hs,hEnd d⟩
  rw [heq,Finset.sum_image (fun i _ j _ h => hinj h)]

private theorem oriented_pair_signed {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) (a b : Vertex) :
    (if 0 < S.indicator a.1 a.2 - S.indicator b.1 b.2 then (1:ℤ) else 0) -
      (if 0 < -(S.indicator a.1 a.2 - S.indicator b.1 b.2) then (1:ℤ) else 0) =
      S.indicator a.1 a.2 - S.indicator b.1 b.2 := by
  classical
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  unfold CircleFaceSeparator.indicator
  by_cases h : (i,j) ∈ S.faces <;> by_cases h' : (k,l) ∈ S.faces <;> simp [h,h']

theorem CircleFaceSeparator.arcSupport_balanced {x : Vertex} {L : ℕ} {ω : Environment}
    (S : CircleFaceSeparator x L ω) :
    DirectedBalanced frontierSrc frontierDst S.arcSupport := by
  classical
  rintro ⟨i,j⟩
  rw [sum_endpoint_indicator S.arcSupport (i,j) frontierSrc (fromAt (i,j))
      (fun _ _ h => congrArg Prod.snd h) (fun _ => rfl)
      (by rintro ⟨a,d⟩ h; exact ⟨d,Prod.ext h.symm rfl⟩),
    sum_endpoint_indicator S.arcSupport (i,j) frontierDst (intoAt (i,j))
      (fun _ _ h => congrArg Prod.snd h) (intoAt_destination _)
      (by intro e h; exact ⟨e.2,by rw [← h,intoAt_recover]⟩)]
  simp only [Fin.sum_univ_four]
  have h20 : (2:Fin 4) ≠ 0 := by decide
  have h21 : (2:Fin 4) ≠ 1 := by decide
  have h30 : (3:Fin 4) ≠ 0 := by decide
  have h31 : (3:Fin 4) ≠ 1 := by decide
  have h32 : (3:Fin 4) ≠ 2 := by decide
  norm_num [S.mem_arcSupport,arcFlux,fromAt,intoAt,directionStep,h20,h21,h30,h31,h32]
  have hE := oriented_pair_signed S (i,j) (i,j-1)
  have hW := oriented_pair_signed S (i-1,j) (i-1,j-1)
  have hN := oriented_pair_signed S (i-1,j) (i,j)
  have hS := oriented_pair_signed S (i-1,j-1) (i,j-1)
  change (if 0 < S.east i j then (1:ℤ) else 0) - (if 0 < - S.east i j then 1 else 0) = S.east i j at hE
  change (if 0 < S.east (i-1) j then (1:ℤ) else 0) - (if 0 < - S.east (i-1) j then 1 else 0) = S.east (i-1) j at hW
  change (if 0 < S.north i j then (1:ℤ) else 0) - (if 0 < - S.north i j then 1 else 0) = S.north i j at hN
  change (if 0 < S.north i (j-1) then (1:ℤ) else 0) - (if 0 < - S.north i (j-1) then 1 else 0) = S.north i (j-1) at hS
  simp only [neg_pos] at hE hW hN hS
  linarith [S.frontier_balance i j]

#print axioms CircleFaceSeparator.mem_arcSupport
#print axioms CircleFaceSeparator.arcSupport_balanced
end
end Q23.Repair
