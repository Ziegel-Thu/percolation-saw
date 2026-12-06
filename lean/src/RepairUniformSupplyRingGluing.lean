import RepairUniformSupplyRingIntersections
import RepairUniformSupplyCycleGluing

open Set
namespace Q23.Repair

private def supply_ring_slot (n : ℕ) (i : Fin n) (b : Bool) : Fin (2*n) :=
  ⟨2*i.val + (if b then 1 else 0),by cases b <;> simp <;> have := i.isLt <;> omega⟩

private theorem supply_ring_slot_bijective (n : ℕ) :
    Function.Bijective (fun s : Fin n × Bool => supply_ring_slot n s.1 s.2) := by
  constructor
  · rintro ⟨i,bi⟩ ⟨j,bj⟩ h
    have he := congrArg Fin.val h
    cases bi <;> cases bj <;> simp only [supply_ring_slot, Bool.false_eq_true, if_false, if_true] at he
    all_goals
      first | (exfalso; omega) | (congr 1; apply Fin.ext; omega)
  · intro i
    have hi := i.isLt
    let j : Fin n := ⟨i.val / 2,by omega⟩
    refine ⟨(j,i.val%2 = 1),?_⟩
    apply Fin.ext
    change 2*(i.val/2)+(if decide (i.val%2=1) = true then 1 else 0) = i.val
    split_ifs with h
    · have hh : i.val%2 = 1 := of_decide_eq_true h
      omega
    · have hh : i.val%2 ≠ 1 := fun hh => h (decide_eq_true hh)
      omega

private noncomputable def supply_ring_equiv (n : ℕ) : Fin n × Bool ≃ Fin (2*n) :=
  Equiv.ofBijective (fun s => supply_ring_slot n s.1 s.2) (supply_ring_slot_bijective n)

private theorem supply_ring_slot_even_next (n : ℕ) (hn : 0 < n) (i : Fin n) :
    cycleNext (2*n) (by omega) (supply_ring_slot n i false) =
      supply_ring_slot n i true := by
  apply Fin.ext
  change (2*i.val+1)%(2*n) = 2*i.val+1
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

private theorem supply_ring_slot_odd_next (n : ℕ) (hn : 0 < n) (i : Fin n) :
    cycleNext (2*n) (by omega) (supply_ring_slot n i true) =
      supply_ring_slot n (cycleNext n hn i) false := by
  apply Fin.ext
  change (2*i.val+1+1)%(2*n) = 2*((i.val+1)%n)+0
  have hi := i.isLt
  by_cases hh : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt (by omega : 2*i.val+1+1 < 2*n)]
    omega
  · have he : i.val+1 = n := by omega
    rw [he,Nat.mod_self,show 2*i.val+1+1 = 2*n by omega,Nat.mod_self]

private theorem supply_cycle_previous_next (n : ℕ) (hn : 0 < n) (i : Fin n) :
    cyclePrevious n hn (cycleNext n hn i) = i := by
  apply Fin.ext
  change ((i.val+1)%n+n-1)%n = i.val
  have hi := i.isLt
  by_cases hh : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hh,show i.val+1+n-1 = i.val+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · have he : i.val+1 = n := by omega
    rw [he,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega : n-1 < n)]
    omega

/-- Assemble the alternating local and corridor pieces into one genuine
Jordan lattice cycle, not just a claimed coarse circular image. -/
theorem UniformSupplyCyclePieces.lifted_cycle {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {n : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (F : UniformSupplyCyclePieces M v hn)
    (hL : 1 ≤ L) (hv : Function.Injective v) :
    ∃ P : UniformSupplyLatticeGraph, ∃ S : EmbeddedJordanCycle P.drawing,
      (∀ e, ω (P.bond e) = true) ∧
      S.disk.boundary = (⋃ i, endpointWalkTrace (F.localPath i)) ∪
        ⋃ i, endpointWalkTrace (F.corridorPath i) := by
  classical
  let E := supply_ring_equiv n
  let prev := cyclePrevious n (by omega)
  let Nxt := cycleNext n (by omega)
  let port (s : Fin n × Bool) : UniformSupplyPatchEdge V × Bool :=
    if s.2 then ((F.step s.1).edge,!(F.step s.1).forward) else
      ((F.step (prev s.1)).edge,(F.step (prev s.1)).forward)
  have hi : Function.Injective port := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp only [port, Bool.false_eq_true, if_false, if_true] at h
    · have hh := F.step_injective (congrArg Prod.fst h)
      have he := congrArg Nxt hh
      change cycleNext n (by omega) (prev i) = cycleNext n (by omega) (prev j) at he
      have hp (l : Fin n) : cycleNext n (by omega) (prev l) = l :=
        supply_cycle_next_previous n (by omega) l
      rw [hp, hp] at he
      exact Prod.ext he rfl
    · have he := F.step_injective (congrArg Prod.fst h)
      have hf := congrArg Prod.snd h
      rw [he] at hf
      cases hh : (F.step j).forward <;> simp [hh] at hf
    · have he := F.step_injective (congrArg Prod.fst h)
      have hf := congrArg Prod.snd h
      rw [he] at hf
      cases hh : (F.step (prev j)).forward <;> simp [hh] at hf
    · exact Prod.ext (F.step_injective (congrArg Prod.fst h)) rfl
  let J : Fin (2*n) → Vertex := fun i => M.port (port (E.symm i))
  let len (s : Fin n × Bool) := if s.2 then F.corridorLength s.1 else F.localLength s.1
  let piece (s : Fin n × Bool) : SAW (M.port (port s)) (len s) :=
    match s with
    | (i, false) => F.localPath i
    | (i, true) => F.corridorPath i
  let finishPoint (s : Fin n × Bool) : Vertex :=
    (piece s).vertices (Fin.last (len s))
  let trace (s : Fin n × Bool) : Set Plane := endpointWalkTrace (piece s)
  have coord (i : Fin n) (b : Bool) : E.symm (supply_ring_slot n i b) = (i,b) :=
    E.symm_apply_apply (i,b)
  have hslot (i : Fin n) (b : Bool) : E (i,b) = supply_ring_slot n i b := rfl
  let A : UniformSupplyPhysicalCyclePieces ω (2*n) :=
    { k_ge_two := by omega
      joint := J
      joint_injective := (M.ports_injective hL).comp (hi.comp E.symm.injective)
      steps := fun i => len (E.symm i)
      piece := fun i => piece (E.symm i)
      positive := by
        intro i
        obtain ⟨⟨l,b⟩,rfl⟩ := E.surjective i
        rw [E.symm_apply_apply]
        cases b
        · exact F.local_positive l
        · exact F.corridor_positive l
      finish := by
        intro i
        obtain ⟨⟨l,b⟩,rfl⟩ := E.surjective i
        cases b
        · rw [hslot]
          change finishPoint (E.symm (supply_ring_slot n l false)) = _
          simp only [coord, J, supply_ring_slot_even_next n (by omega)]
          exact F.local_finish l
        · rw [hslot]
          change finishPoint (E.symm (supply_ring_slot n l true)) = _
          simp only [coord, J, supply_ring_slot_odd_next n (by omega)]
          change (F.corridorPath l).vertices _ =
            M.port ((F.step (prev (Nxt l))).edge,(F.step (prev (Nxt l))).forward)
          have hh : prev (Nxt l) = l := supply_cycle_previous_next n (by omega) l
          rw [hh]
          exact F.corridor_finish l
      all_open := by
        intro i
        obtain ⟨⟨l,b⟩,rfl⟩ := E.surjective i
        change isOpenWalk ω (piece (E.symm (E (l,b))))
        rw [E.symm_apply_apply]
        cases b
        · exact F.local_open l
        · exact F.corridor_open l
      only_joint_intersections := by
        intro i j hne p hp hq
        change p ∈ trace (E.symm i) at hp
        change p ∈ trace (E.symm j) at hq
        have ei := E.apply_symm_apply i
        have ej := E.apply_symm_apply j
        rcases hi' : E.symm i with ⟨a,(_|_)⟩ <;>
          rcases hj' : E.symm j with ⟨b,(_|_)⟩ <;>
          rw [hi',hslot] at ei <;> rw [hj',hslot] at ej <;> subst i <;> subst j
        all_goals try simp only [coord] at hp hq
        · exact (disjoint_left.mp (F.local_traces_disjoint hL hv
            (fun hab => hne (congrArg (fun t => supply_ring_slot n t false) hab))) hp hq).elim
        · rcases F.corridor_site_intersection hL hv hq hp with ⟨hab,he⟩|⟨hab,he⟩
          · subst a
            refine ⟨supply_ring_slot n b true,?_,?_,Or.inl rfl⟩
            · change p = endpointVertexPoint (M.port (port (E.symm (supply_ring_slot n b true))))
              rw [coord]
              exact he
            · exact Or.inr (supply_ring_slot_even_next n (by omega) b).symm
          · subst a
            refine ⟨supply_ring_slot n (Nxt b) false,?_,Or.inl rfl,?_⟩
            · change p = endpointVertexPoint (M.port (port (E.symm (supply_ring_slot n (Nxt b) false))))
              rw [coord]
              change p = endpointVertexPoint
                (M.port ((F.step (prev (Nxt b))).edge,(F.step (prev (Nxt b))).forward))
              rw [show prev (Nxt b) = b from supply_cycle_previous_next n (by omega) b]
              exact he
            · exact Or.inr (supply_ring_slot_odd_next n (by omega) b).symm
        · rcases F.corridor_site_intersection hL hv hp hq with ⟨hab,he⟩|⟨hab,he⟩
          · subst b
            refine ⟨supply_ring_slot n a true,?_,Or.inl rfl,?_⟩
            · change p = endpointVertexPoint (M.port (port (E.symm (supply_ring_slot n a true))))
              rw [coord]
              exact he
            · exact Or.inr (supply_ring_slot_even_next n (by omega) a).symm
          · subst b
            refine ⟨supply_ring_slot n (Nxt a) false,?_,?_,Or.inl rfl⟩
            · change p = endpointVertexPoint (M.port (port (E.symm (supply_ring_slot n (Nxt a) false))))
              rw [coord]
              change p = endpointVertexPoint
                (M.port ((F.step (prev (Nxt a))).edge,(F.step (prev (Nxt a))).forward))
              rw [show prev (Nxt a) = a from supply_cycle_previous_next n (by omega) a]
              exact he
            · exact Or.inr (supply_ring_slot_odd_next n (by omega) a).symm
        · exact (disjoint_left.mp (F.corridor_traces_disjoint hL
            (fun hab => hne (congrArg (fun t => supply_ring_slot n t true) hab))) hp hq).elim }
  obtain ⟨P,S,ho,htrace⟩ := A.exists_physical_cycle
  refine ⟨P,S,ho,?_⟩
  rw [htrace]
  ext p
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    change p ∈ endpointWalkTrace (piece (E.symm i)) at hi
    rcases hh : E.symm i with ⟨l,(_|_)⟩ <;> rw [hh] at hi
    · exact Or.inl ⟨l,hi⟩
    · exact Or.inr ⟨l,hi⟩
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · refine ⟨supply_ring_slot n i false,?_⟩
      change p ∈ endpointWalkTrace (piece (E.symm _))
      rw [coord]
      exact hi
    · refine ⟨supply_ring_slot n i true,?_⟩
      change p ∈ endpointWalkTrace (piece (E.symm _))
      rw [coord]
      exact hi

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyCyclePieces.lifted_cycle
