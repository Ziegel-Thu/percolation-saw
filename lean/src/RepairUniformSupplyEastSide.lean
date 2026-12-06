import RepairUniformSupplyRailGluing

open Set
namespace Q23.Repair

private def cycleIntervalIndex {n a k : ℕ} (hk : a+k < n) (i : Fin (k+1)) : Fin n :=
  ⟨a+i.val,by have := i.isLt; omega⟩

private theorem cycleIntervalIndex_injective {n a k : ℕ} (hk : a+k < n) :
    Function.Injective (cycleIntervalIndex hk) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change a+i.val = a+j.val at h'
  omega

private theorem cycleIntervalIndex_next {n a k : ℕ} (hk : a+k < n) (i : Fin k) :
    cycleNext n (by omega) (cycleIntervalIndex hk i.castSucc) =
      cycleIntervalIndex hk i.succ := by
  apply Fin.ext
  change (a+i.val+1)%n = a+(i.val+1)
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega : a+i.val+1 < n)]
  omega

private theorem cycleIntervalIndex_prev {n a k : ℕ} (hk : a+k < n) (i : Fin k) :
    cyclePrevious n (by omega) (cycleIntervalIndex hk i.succ) =
      cycleIntervalIndex hk i.castSucc := by
  apply Fin.ext
  change (a+(i.val+1)+n-1)%n = a+i.val
  rw [show a+(i.val+1)+n-1 = a+i.val+n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by have := i.isLt; omega : a+i.val < n)]

private def stepRetarget {V : Set Vertex} {a b c : V}
    (h : b = c) (S : UniformSupplyPatchStep a b) : UniformSupplyPatchStep a c :=
  h ▸ S

private theorem stepRetarget_edge {V : Set Vertex} {a b c : V}
    (h : b = c) (S : UniformSupplyPatchStep a b) : (stepRetarget h S).edge = S.edge := by
  cases h; rfl

private theorem stepRetarget_forward {V : Set Vertex} {a b c : V}
    (h : b = c) (S : UniformSupplyPatchStep a b) :
    (stepRetarget h S).forward = S.forward := by
  cases h; rfl

abbrev UniformSupplyCyclePieces.inKey {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    {n : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (R : UniformSupplyCyclePieces M v hn)
    (i : Fin n) : UniformSupplyPatchEdge V × Bool :=
  let s := R.step (cyclePrevious n (by omega) i)
  (s.edge,s.forward)

abbrev UniformSupplyCyclePieces.outKey {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    {n : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (R : UniformSupplyCyclePieces M v hn)
    (i : Fin n) : UniformSupplyPatchEdge V × Bool :=
  ((R.step i).edge,!(R.step i).forward)

private theorem UniformSupplyCyclePieces.inKey_site {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    {n : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (R : UniformSupplyCyclePieces M v hn)
    (i : Fin n) : UniformSupplyPatchEdge.portSite (UniformSupplyCyclePieces.inKey R i) = v i := by
  unfold UniformSupplyCyclePieces.inKey
  rw [(R.step _).finish_port_site, supply_cycle_next_previous]

private def cycleIntervalPorts {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    {n a k : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (R : UniformSupplyCyclePieces M v hn)
    (hk : a+k < n) :
    UniformSupplyLinearPorts (fun i => v (cycleIntervalIndex hk i)) where
  step i := stepRetarget (congrArg v (cycleIntervalIndex_next hk i)) (R.step _)
  startPort := UniformSupplyCyclePieces.inKey R (cycleIntervalIndex hk 0)
  startSite := UniformSupplyCyclePieces.inKey_site R _
  endPort := UniformSupplyCyclePieces.outKey R (cycleIntervalIndex hk (Fin.last k))
  endSite := (R.step _).start_port_site

private theorem cycleIntervalPorts_in {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    {n a k : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (R : UniformSupplyCyclePieces M v hn)
    (hk : a+k < n) (i : Fin (k+1)) :
    (cycleIntervalPorts R hk).inPort i = UniformSupplyCyclePieces.inKey R (cycleIntervalIndex hk i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [UniformSupplyLinearPorts.inPort, cycleIntervalPorts]
  · rw [UniformSupplyLinearPorts.inPort_succ]
    simp only [cycleIntervalPorts, stepRetarget_edge, stepRetarget_forward, UniformSupplyCyclePieces.inKey]
    rw [cycleIntervalIndex_prev hk j]

private theorem cycleIntervalPorts_out {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    {n a k : ℕ} {v : Fin n → V} {hn : 3 ≤ n} (R : UniformSupplyCyclePieces M v hn)
    (hk : a+k < n) (i : Fin (k+1)) :
    (cycleIntervalPorts R hk).outPort i = UniformSupplyCyclePieces.outKey R (cycleIntervalIndex hk i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [UniformSupplyLinearPorts.outPort, cycleIntervalPorts]
  · rw [UniformSupplyLinearPorts.outPort_castSucc]
    simp only [cycleIntervalPorts, stepRetarget_edge, stepRetarget_forward, UniformSupplyCyclePieces.outKey]

private def sawRetarget {s t : Vertex} {m : ℕ} (h : s = t) (P : SAW s m) : SAW t m := h ▸ P
private theorem sawRetarget_trace {s t : Vertex} {m : ℕ} (h : s = t) (P : SAW s m) :
    endpointWalkTrace (sawRetarget h P) = endpointWalkTrace P := by cases h; rfl
private theorem sawRetarget_open {ω : Environment} {s t : Vertex} {m : ℕ}
    (h : s = t) (P : SAW s m) (hP : isOpenWalk ω P) :
    isOpenWalk ω (sawRetarget h P) := by cases h; exact hP
private theorem sawRetarget_finish {s t : Vertex} {m : ℕ} (h : s = t) (P : SAW s m) :
    (sawRetarget h P).vertices (Fin.last m) = P.vertices (Fin.last m) := by cases h; rfl


/-- A non-wrapping interval of a coherent ring is an actual open SAW. Its
trace is precisely the old cycle pieces, without replacing any local route. -/
theorem UniformSupplyCyclePieces.lifted_interval {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {n : ℕ} {v : Fin n → V} {hn : 3 ≤ n}
    (R : UniformSupplyCyclePieces M v hn) (T : ∀ w, UniformSupplySiteTree M w)
    (hcoh : ∀ i, ∃ (hi : UniformSupplyPatchEdge.portSite (UniformSupplyCyclePieces.inKey R i) = v i)
        (ho : UniformSupplyPatchEdge.portSite (UniformSupplyCyclePieces.outKey R i) = v i),
        endpointWalkTrace (R.localPath i) =
          uniformSupply_tree_trace (T (v i)).path ((T (v i)).portIndex _ hi)
            ((T (v i)).portIndex _ ho))
    (hL : 1 ≤ L) (hv : Function.Injective v) (a k : ℕ) (hk : a+k < n) :
    let start := M.port (UniformSupplyCyclePieces.inKey R ⟨a,by omega⟩)
    let finish := M.port (UniformSupplyCyclePieces.outKey R ⟨a+k,hk⟩)
    ∃ m, ∃ P : SAW start m, isOpenWalk ω P ∧
      P.vertices (Fin.last m) = finish ∧
      endpointWalkTrace P =
        {z | ∃ i : Fin n, a ≤ i.val ∧ i.val ≤ a+k ∧ z ∈ endpointWalkTrace (R.localPath i)} ∪
        {z | ∃ i : Fin n, a ≤ i.val ∧ i.val < a+k ∧ z ∈ endpointWalkTrace (R.corridorPath i)} := by
  let F := cycleIntervalPorts R hk
  let j := cycleIntervalIndex hk
  have hin (i) : F.inPort i = UniformSupplyCyclePieces.inKey R (j i) := cycleIntervalPorts_in R hk i
  have hout (i) : F.outPort i = UniformSupplyCyclePieces.outKey R (j i) := cycleIntervalPorts_out R hk i
  have hedge (i : Fin k) : (F.step i).edge = (R.step (j i.castSucc)).edge :=
    stepRetarget_edge _ _
  have hforward (i : Fin k) : (F.step i).forward = (R.step (j i.castSucc)).forward :=
    stepRetarget_forward _ _
  have hcstart (i : Fin k) : M.port (UniformSupplyCyclePieces.outKey R (j i.castSucc)) =
      M.port ((F.step i).edge,!(F.step i).forward) := by rw [hedge,hforward]
  let S : UniformSupplyLinearPieces M F T :=
    { localLength := fun i => R.localLength (j i)
      localPath := fun i => sawRetarget (congrArg M.port (hin i).symm) (R.localPath (j i))
      local_finish := fun i => by rw [sawRetarget_finish,R.local_finish,hout]
      local_open := fun i => sawRetarget_open _ _ (R.local_open _)
      local_trace := fun i => by
        rw [sawRetarget_trace]
        obtain ⟨hi,ho,ht⟩ := hcoh (j i)
        rw [ht]
        congr 2
        · exact (hin i).symm
        · exact (hout i).symm
      local_boundary := fun i => by rw [sawRetarget_trace]; exact R.local_trace _
      corridorLength := fun i => R.corridorLength (j i.castSucc)
      corridorPath := fun i => sawRetarget (hcstart i) (R.corridorPath (j i.castSucc))
      corridor_finish := fun i => by rw [sawRetarget_finish,R.corridor_finish,hedge,hforward]
      corridor_open := fun i => sawRetarget_open _ _ (R.corridor_open _)
      corridor_trace := fun i => by rw [sawRetarget_trace,R.corridor_trace,hedge]
      corridor_positive := fun i => R.corridor_positive _ }
  obtain ⟨m,P,hP,hf,ht⟩ := S.lifted_path hL (hv.comp (cycleIntervalIndex_injective hk))
  have hfirst : j 0 = ⟨a,by omega⟩ := Fin.ext (by simp [j,cycleIntervalIndex])
  have hlast : j (Fin.last k) = ⟨a+k,hk⟩ := rfl
  have hs := congrArg M.port ((hin 0).trans (congrArg (UniformSupplyCyclePieces.inKey R) hfirst))
  refine ⟨m,sawRetarget hs P,sawRetarget_open _ _ hP,?_,?_⟩
  · rw [sawRetarget_finish,hf,hout,hlast]
  · rw [sawRetarget_trace,ht]
    ext z
    simp only [mem_union,mem_iUnion,mem_setOf_eq]
    apply or_congr
    · constructor
      · rintro ⟨i,hi⟩
        change _ ∈ endpointWalkTrace (sawRetarget _ (R.localPath (j i))) at hi
        rw [sawRetarget_trace] at hi
        have := i.isLt
        exact ⟨j i,by change a ≤ a+i.val; omega,by change a+i.val ≤ a+k; omega,hi⟩
      · rintro ⟨i,ha,hk',hi⟩
        let u : Fin (k+1) := ⟨i.val-a,by omega⟩
        refine ⟨u,?_⟩
        change z ∈ endpointWalkTrace (sawRetarget _ (R.localPath (j u)))
        rw [sawRetarget_trace, show j u = i from Fin.ext (by change a+(i.val-a)=i.val; omega)]
        exact hi
    · constructor
      · rintro ⟨i,hi⟩
        change _ ∈ endpointWalkTrace (sawRetarget _ (R.corridorPath (j i.castSucc))) at hi
        rw [sawRetarget_trace] at hi
        have := i.isLt
        exact ⟨j i.castSucc,by change a ≤ a+i.val; omega,by change a+i.val < a+k; omega,hi⟩
      · rintro ⟨i,ha,hk',hi⟩
        let u : Fin k := ⟨i.val-a,by omega⟩
        refine ⟨u,?_⟩
        change z ∈ endpointWalkTrace (sawRetarget _ (R.corridorPath (j u.castSucc)))
        rw [sawRetarget_trace, show j u.castSucc = i from Fin.ext (by change a+(i.val-a)=i.val; omega)]
        exact hi

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyCyclePieces.lifted_interval

open Set
namespace Q23.Repair

/-- The east side is the closed site interval from the southeast corner to
the northeast corner, and uses exactly the north-going corridors between them. -/
theorem UniformSupplyCyclePieces.lifted_east_side {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {r : ℕ} (hr : 0 < r)
    {v : Fin (8*r) → V} {hn : 3 ≤ 8*r}
    (R : UniformSupplyCyclePieces M v hn) (T : ∀ w, UniformSupplySiteTree M w)
    (hcoh : ∀ i, ∃ (hi : UniformSupplyPatchEdge.portSite (R.inKey i) = v i)
        (ho : UniformSupplyPatchEdge.portSite (R.outKey i) = v i),
        endpointWalkTrace (R.localPath i) =
          uniformSupply_tree_trace (T (v i)).path ((T (v i)).portIndex _ hi)
            ((T (v i)).portIndex _ ho))
    (hL : 1 ≤ L) (hv : Function.Injective v) :
    let iS : Fin (8*r) := ⟨2*r,by omega⟩
    let iN : Fin (8*r) := ⟨4*r,by omega⟩
    let start := M.port (R.inKey iS)
    let finish := M.port (R.outKey iN)
    ∃ m, ∃ P : SAW start m, isOpenWalk ω P ∧
      P.vertices (Fin.last m) = finish ∧
      endpointVertexPoint start ∈ (M.circle (v iS)).circle.disk.boundary ∧
      endpointVertexPoint finish ∈ (M.circle (v iN)).circle.disk.boundary ∧
      endpointWalkTrace P =
        {z | ∃ i : Fin (8*r), 2*r ≤ i.val ∧ i.val ≤ 4*r ∧ z ∈ endpointWalkTrace (R.localPath i)} ∪
        {z | ∃ i : Fin (8*r), 2*r ≤ i.val ∧ i.val < 4*r ∧ z ∈ endpointWalkTrace (R.corridorPath i)} := by
  dsimp only
  have he : 2*r+2*r = 4*r := by omega
  obtain ⟨m,P,hP,hf,ht⟩ := R.lifted_interval T hcoh hL hv (2*r) (2*r) (by omega)
  simp only [he] at P hf ht
  refine ⟨m,P,hP,hf,?_,?_,ht⟩
  · apply R.local_trace ⟨2*r,by omega⟩
    exact Or.inl ⟨0,by omega,by omega,congrArg endpointVertexPoint (R.localPath _).start.symm⟩
  · apply R.local_trace ⟨4*r,by omega⟩
    refine Or.inl ⟨Fin.last _,by omega,by simp,?_⟩
    exact congrArg endpointVertexPoint (R.local_finish _).symm

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyCyclePieces.lifted_east_side
