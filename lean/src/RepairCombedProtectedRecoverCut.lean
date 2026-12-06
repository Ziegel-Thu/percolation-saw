import RepairCombedProtectedRecoverSpec
import RepairPathOps

open Set
namespace Q23.Repair

/-- Cut at the original indicated edge, with no change to any other edge,
and with the start and finish in the original forward orientation. -/
theorem protected_cut_exact {G : FiniteMultigraph} (C : GraphCycle G)
    (b : Fin C.length) :
    let a := cycleNext C.length (by have := C.length_ge_two; omega) b
    ∃ P : GraphPath G, P.start = C.vertex a ∧ P.finish = C.vertex b ∧
      P.vertexSet = C.vertexSet ∧ P.edgeSet = C.edgeSet \ {C.edge b} := by
  dsimp only
  let a := cycleNext C.length (by have := C.length_ge_two; omega) b
  have hn := C.length_ge_two
  have ha : a.val = (b.val+1)%C.length := rfl
  have hab : a ≠ b := by
    intro he
    have hv := congrArg Fin.val he
    by_cases h : b.val+1 < C.length
    · rw [Nat.mod_eq_of_lt h] at ha
      omega
    · have hh : b.val+1=C.length := by have := b.isLt; omega
      rw [hh,Nat.mod_self] at ha
      omega
  have hdist (i : Fin C.length) : cycleForwardDistance C.length a i ≤ C.length - 1 := by
    unfold cycleForwardDistance
    have hmod := Nat.mod_lt (i.val + C.length - a.val) (show 0 < C.length by omega)
    omega
  have hstrict (i : Fin C.length) : cycleForwardDistance C.length a i < C.length-1 ↔ i ≠ b := by
    have hi := i.isLt
    have hb := b.isLt
    unfold cycleForwardDistance
    rw [Fin.ne_iff_vne]
    by_cases h : b.val+1 < C.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha]
      by_cases hi' : i.val < b.val+1
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show i.val+C.length-(b.val+1) = C.length + (i.val-(b.val+1)) by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega
    · have hh : b.val+1=C.length := by omega
      rw [hh,Nat.mod_self] at ha
      rw [ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
      omega
  have hd : cycleForwardDistance C.length a b = C.length-1 := by
    have h := hdist b
    have hne : ¬cycleForwardDistance C.length a b < C.length-1 := fun h' => (hstrict b).mp h' rfl
    omega
  obtain ⟨P,_,_,hs,ht,hV,hE⟩ := graphCycle_forward_arc C a b hab
  refine ⟨P,hs,ht,?_,?_⟩
  · rw [hV, hd]
    ext u
    constructor
    · rintro ⟨i,hi,_⟩
      exact ⟨i,hi.symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl,hdist i⟩
  · rw [hE, hd]
    ext e
    constructor
    · rintro ⟨i,rfl,hi⟩
      exact ⟨⟨i,rfl⟩,fun h => (hstrict i).mp hi (C.edge_injective h)⟩
    · rintro ⟨⟨i,rfl⟩,hne⟩
      exact ⟨i,rfl,(hstrict i).mpr (fun h => hne (congrArg C.edge h))⟩

/-- Equality of a physical edge label with its lattice endpoints makes those
endpoints genuine adjacent lattice sites, in either orientation. -/
theorem edge_endpoint_adj {e : Edge} {x y : Vertex} (he : e.val = s(x,y)) :
    latticeAdj x y := by
  obtain ⟨a,b,hab,ha⟩ := e.property
  have h := Sym2.eq_iff.mp (he.symm.trans ha)
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [hx,hy]
    exact hab
  · rw [hx,hy]
    unfold latticeAdj at *
    rw [show b.1 - a.1 = -(a.1-b.1) by omega,
      show b.2-a.2 = -(a.2-b.2) by omega, Int.natAbs_neg,Int.natAbs_neg]
    exact hab

end Q23.Repair

#print axioms Q23.Repair.protected_cut_exact
