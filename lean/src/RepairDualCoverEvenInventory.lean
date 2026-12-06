import RepairDualCoverRaySpec
import Mathlib.Data.ZMod.Basic

open Set
namespace Q23.RepairPercolation

noncomputable def coverFrontierCandidates (S : Finset Vertex) : Finset CoverDualBond := by
  classical
  exact (S.image (fun z => (false,(z.1-1,z.2)))) ∪
    (S.image (fun z => (false,(z.1-1,z.2-1)))) ∪
    (S.image (fun z => (true,(z.1,z.2-1)))) ∪
    (S.image (fun z => (true,(z.1-1,z.2-1))))

noncomputable def coverFrontierFinset (S : Finset Vertex) : Finset CoverDualBond := by
  classical
  exact (coverFrontierCandidates S).filter (coverFrontier S)

@[simp] theorem mem_coverFrontierFinset (S : Finset Vertex) (e : CoverDualBond) :
    e ∈ coverFrontierFinset S ↔ coverFrontier S e := by
  classical
  unfold coverFrontierFinset
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have hm : coverPrimalSrc e ∈ S ∨ coverPrimalDst e ∈ S := by
    by_contra! hh
    exact h (iff_of_false hh.1 hh.2)
  rcases e with ⟨b,x,y⟩
  simp only [coverFrontierCandidates,Finset.mem_union]
  cases b
  · rcases hm with hs|hd
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr
        ⟨(x+1,y),hs,by simp⟩)))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr
        ⟨(x+1,y+1),hd,by simp⟩)))
  · rcases hm with hs|hd
    · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(x,y+1),hs,by simp⟩))
    · exact Or.inr (Finset.mem_image.mpr ⟨(x+1,y+1),hd,by simp⟩)

private theorem cover_src_candidates (e : CoverDualBond) (v : Vertex) :
    coverDualSrc e = v ↔ e = (false,v) ∨ e = (true,v) := by
  rcases e with ⟨b,z⟩
  cases b <;> simp [coverDualSrc]

private theorem cover_dst_candidates (e : CoverDualBond) (v : Vertex) :
    coverDualDst e = v ↔
      e = (false,(v.1-1,v.2)) ∨ e = (true,(v.1,v.2-1)) := by
  rcases e with ⟨b,x,y⟩
  rcases v with ⟨u,v⟩
  cases b <;> simp [coverDualDst, Prod.mk.injEq] <;> omega

private theorem two_candidate_sum {E : Type} (F : Finset E) (x y : E) (hxy : x ≠ y)
    (p : E → Prop) [DecidablePred p] [DecidableEq E]
    (hp : ∀ e, p e ↔ e = x ∨ e = y) :
    (∑ e ∈ F, if p e then (1 : ZMod 2) else 0) =
      (if x ∈ F then 1 else 0) + (if y ∈ F then 1 else 0) := by
  have he (e : E) :
      (if p e then (1 : ZMod 2) else 0) =
      (if e = x then 1 else 0) + (if e = y then 1 else 0) := by
    by_cases ex : e = x
    · subst e
      simp [hp,hxy]
    · by_cases ey : e = y
      · subst e
        simp [hp,hxy.symm]
      · simp [hp,ex,ey]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq']

theorem cover_frontier_degree_parity (S : Finset Vertex) (v : Vertex) :
    (∑ e ∈ coverFrontierFinset S, ((if coverDualSrc e = v then (1 : ZMod 2) else 0) +
      (if coverDualDst e = v then 1 else 0))) = 0 := by
  classical
  rw [Finset.sum_add_distrib, two_candidate_sum _ (false,v) (true,v) (by simp)
    _ (fun e => cover_src_candidates e v),
    two_candidate_sum _ (false,(v.1-1,v.2)) (true,(v.1,v.2-1)) (by simp)
      _ (fun e => cover_dst_candidates e v)]
  rcases v with ⟨x,y⟩
  simp only [mem_coverFrontierFinset,coverFrontier,coverPrimalSrc,coverPrimalDst,
    Bool.false_eq_true, if_false, if_pos rfl, add_sub_cancel_right, sub_add_cancel]
  by_cases h0 : (x,y) ∈ S <;> by_cases h1 : (x+1,y) ∈ S <;>
    by_cases h2 : (x+1,y+1) ∈ S <;> by_cases h3 : (x,y+1) ∈ S <;>
    simp [h0,h1,h2,h3] <;> decide

/-- A finite set of vertices is sufficient for the even-frontier
handshaking calculation, without assuming a finite ambient lattice. -/
theorem finite_cover_frontier_cross_cut_even (S : Finset Vertex) (side : Vertex → Bool) :
    Even (((coverFrontierFinset S).filter fun e =>
      side (coverDualSrc e) ≠ side (coverDualDst e)).card) := by
  classical
  let E := coverFrontierFinset S
  let V := (E.image coverDualSrc) ∪ (E.image coverDualDst)
  let b (v : Vertex) : ZMod 2 := if side v then 1 else 0
  let inc (v : Vertex) (e : CoverDualBond) : ZMod 2 :=
    (if coverDualSrc e = v then 1 else 0) + (if coverDualDst e = v then 1 else 0)
  have hv (v : Vertex) : (∑ e ∈ E, inc v e) = 0 := cover_frontier_degree_parity S v
  have htotal : (∑ v ∈ V, ∑ e ∈ E, b v * inc v e) = 0 := by
    simp only [← Finset.mul_sum,hv,mul_zero,Finset.sum_const_zero]
  have hs (e : CoverDualBond) (he : e ∈ E) :
      (∑ v ∈ V, b v * inc v e) = b (coverDualSrc e)+b (coverDualDst e) := by
    have hsrc : coverDualSrc e ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    have hdst : coverDualDst e ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    simp only [inc,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq,Finset.sum_ite_eq,if_pos hsrc,if_pos hdst]
  rw [Finset.sum_comm] at htotal
  have hs' : (∑ e ∈ E, (b (coverDualSrc e)+b (coverDualDst e))) = 0 := by
    rw [← Finset.sum_congr rfl hs] 
    exact htotal
  have hterm (e : CoverDualBond) :
      (if side (coverDualSrc e) ≠ side (coverDualDst e) then (1 : ZMod 2) else 0) =
        b (coverDualSrc e)+b (coverDualDst e) := by
    cases hs : side (coverDualSrc e) <;> cases ht : side (coverDualDst e) <;>
      simp [b,hs,ht] <;> decide
  have hcast : (((E.filter (fun e => side (coverDualSrc e) ≠ side (coverDualDst e))).card : ℕ) :
      ZMod 2) = 0 := by
    have hs'' : (∑ e ∈ E, if side (coverDualSrc e) ≠ side (coverDualDst e) then (1 : ZMod 2) else 0) = 0 := by
      simp only [hterm]
      exact hs'
    simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_one,mul_one] using hs''
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hcast)

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.mem_coverFrontierFinset
#print axioms Q23.RepairPercolation.finite_cover_frontier_cross_cut_even
