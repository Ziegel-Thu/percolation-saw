import RepairUniformSupplyRingRailContactMesh

open Set
namespace Q23.Repair

private def sharedSiteTrace {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    (T : ∀ w, UniformSupplySiteTree M w) (w : V)
    (e f : UniformSupplyPatchEdge V × Bool)
    (he : UniformSupplyPatchEdge.portSite e = w)
    (hf : UniformSupplyPatchEdge.portSite f = w) : Set Plane :=
  uniformSupply_tree_trace (T w).path ((T w).portIndex e he) ((T w).portIndex f hf)

private theorem sharedSiteTrace_congr {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    (T : ∀ w, UniformSupplySiteTree M w) {w w' : V} (h : w = w')
    {e f e' f' : UniformSupplyPatchEdge V × Bool} (he : e = e') (hf : f = f')
    (ha : UniformSupplyPatchEdge.portSite e = w) (hb : UniformSupplyPatchEdge.portSite f = w)
    (ha' : UniformSupplyPatchEdge.portSite e' = w') (hb' : UniformSupplyPatchEdge.portSite f' = w') :
    sharedSiteTrace T w e f ha hb = sharedSiteTrace T w' e' f' ha' hb' := by
  subst w' e' f'
  rfl

private theorem sharedSiteTrace_comm {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    (T : ∀ w, UniformSupplySiteTree M w) {w : V}
    (e f : UniformSupplyPatchEdge V × Bool) (he : UniformSupplyPatchEdge.portSite e = w)
    (hf : UniformSupplyPatchEdge.portSite f = w) :
    sharedSiteTrace T w e f he hf = sharedSiteTrace T w f e hf he := by
  simp only [sharedSiteTrace,uniformSupply_tree_trace,min_comm,max_comm]

private theorem sharedSiteTrace_port {ω x L V} {M : UniformSupplyPortNetwork ω x L V}
    (T : ∀ w, UniformSupplySiteTree M w) {w : V}
    (e f : UniformSupplyPatchEdge V × Bool) (he : UniformSupplyPatchEdge.portSite e = w)
    (hf : UniformSupplyPatchEdge.portSite f = w) :
    endpointVertexPoint (M.port e) ∈ sharedSiteTrace T w e f he hf := by
  exact Or.inl ⟨(T w).portIndex e he,min_le_left _ _,le_max_left _ _,
    (congrArg endpointVertexPoint ((T w).portIndex_spec _ _)).symm⟩

/-- An interior rail meeting uses the four distinct compass ports. Their
two physical routes have exactly a single positive common open walk. -/
theorem uniformSupply_ring_rail_compass_contact {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {m n : ℕ} {u : Fin m → V} {v : Fin (n+1) → V} {hm : 3 ≤ m}
    (C : UniformSupplyCyclePieces M u hm) {F : UniformSupplyLinearPorts v}
    {T : ∀ w, UniformSupplySiteTree M w} (R : UniformSupplyLinearPieces M F T)
    (hL : 1 ≤ L) {a : Fin m} {b : Fin (n+1)} (hab : u a = v b)
    (huniq : ∀ i j, u i = v j → i = a ∧ j = b)
    (hstep : ∀ i, (F.step i).edge.val.2 = 0 ∧ (F.step i).forward = false)
    (hb₁ : 0 < b.val) (hb₂ : b.val < n)
    (hC :
      let z := cyclePrevious m (by omega) a
      let inp := ((C.step z).edge,(C.step z).forward)
      let out := ((C.step a).edge,!(C.step a).forward)
      ∃ (hi : UniformSupplyPatchEdge.portSite inp = u a)
        (ho : UniformSupplyPatchEdge.portSite out = u a),
        endpointWalkTrace (C.localPath a) = sharedSiteTrace T (u a) inp out hi ho)
    (hS : let z := cyclePrevious m (by omega) a
      (C.step z).forward = true ∧ (C.step z).edge.val.2 = 1 ∧ (C.step z).edge.finish = u a)
    (hN : (C.step a).forward = true ∧ (C.step a).edge.val.2 = 1 ∧ (C.step a).edge.start = u a) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : Vertex, ∃ P : SAW y d, isOpenWalk ω P ∧
      endpointWalkTrace P = endpointWalkTrace (C.localPath a) ∩ endpointWalkTrace (R.localPath b) := by
  let z := cyclePrevious m (by omega) a
  let l : Fin n := ⟨b.val-1,by omega⟩
  let k : Fin n := ⟨b.val,hb₂⟩
  have hl : l.succ = b := Fin.ext (by change b.val-1+1 = b.val; omega)
  have hk : k.castSucc = b := Fin.ext rfl
  let E := (F.step l).edge
  let W := (F.step k).edge
  let S := (C.step z).edge
  let N := (C.step a).edge
  have hi : F.inPort b = (E,false) := by
    calc
      _ = F.inPort l.succ := congrArg F.inPort hl.symm
      _ = _ := by rw [F.inPort_succ,(hstep l).2]
  have ho : F.outPort b = (W,true) := by
    calc
      _ = F.outPort k.castSucc := congrArg F.outPort hk.symm
      _ = _ := by rw [F.outPort_castSucc,(hstep k).2]; rfl
  have hW : W.finish = u a := by
    have h := F.outPort_site b
    rw [ho, ← hab] at h
    exact h
  have hE : E.start = u a := by
    have h := F.inPort_site b
    rw [hi, ← hab] at h
    exact h
  obtain ⟨hin,hout,hCT⟩ := hC
  have hCt : endpointWalkTrace (C.localPath a) =
      sharedSiteTrace T (u a) (S,true) (N,false) hS.2.2 hN.2.2 :=
    hCT.trans (sharedSiteTrace_congr T rfl (by simp [S,z,hS.1]) (by simp [N,hN.1]) _ _ _ _)
  have hRt : endpointWalkTrace (R.localPath b) =
      sharedSiteTrace T (u a) (W,true) (E,false) hW hE := by
    refine (R.local_trace b).trans ((sharedSiteTrace_congr T hab.symm hi ho _ _ hE hW).trans ?_)
    exact sharedSiteTrace_comm T _ _ _ _
  obtain ⟨p,q,hpq,P,hOpen,hTrace⟩ :=
    (T (u a)).compass_cross_exact hL W E S N hW hE hS.2.2 hN.2.2
      (hstep k).1 (hstep l).1 hS.2.1 hN.2.1
  refine ⟨q.val-p.val,by omega,_,P,hOpen,?_⟩
  rw [hCt,hRt, inter_comm]
  exact hTrace


/-- At either rail endpoint, the rail and ring have an actual common north
port and their entire common trace is one interval of the chosen open tree. -/
theorem uniformSupply_ring_rail_tee_contact {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V}
    {m n : ℕ} {u : Fin m → V} {v : Fin (n+1) → V} {hm : 3 ≤ m}
    (C : UniformSupplyCyclePieces M u hm) {F : UniformSupplyLinearPorts v}
    {T : ∀ w, UniformSupplySiteTree M w} (R : UniformSupplyLinearPieces M F T)
    {a : Fin m} {b : Fin (n+1)} (hab : u a = v b)
    (hS : let z := cyclePrevious m (by omega) a
      (C.step z).forward = true ∧ (C.step z).edge.finish = u a)
    (hN : (C.step a).forward = true ∧ (C.step a).edge.val.2 = 1 ∧ (C.step a).edge.start = u a)
    (hC :
      let z := cyclePrevious m (by omega) a
      let inp := ((C.step z).edge,(C.step z).forward)
      let out := ((C.step a).edge,!(C.step a).forward)
      ∃ (hi : UniformSupplyPatchEdge.portSite inp = u a)
        (ho : UniformSupplyPatchEdge.portSite out = u a),
        endpointWalkTrace (C.localPath a) = sharedSiteTrace T (u a) inp out hi ho)
    (hEnd : (b = 0 ∧ F.startPort.1.val.2 = 1 ∧ F.startPort.2 = false) ∨
      (b = Fin.last n ∧ F.endPort.1.val.2 = 1 ∧ F.endPort.2 = false)) :
    ∃ d : ℕ, ∃ y : Vertex, ∃ P : SAW y d, isOpenWalk ω P ∧
      endpointWalkTrace P = endpointWalkTrace (C.localPath a) ∩ endpointWalkTrace (R.localPath b) := by
  let z := cyclePrevious m (by omega) a
  let S := (C.step z).edge
  let N := (C.step a).edge
  have hNp : UniformSupplyPatchEdge.portSite (N,false) = u a := hN.2.2
  have hSp : UniformSupplyPatchEdge.portSite (S,true) = u a := hS.2
  obtain ⟨hin,hout,hCT⟩ := hC
  have hCt : endpointWalkTrace (C.localPath a) =
      sharedSiteTrace T (u a) (S,true) (N,false) hSp hNp :=
    hCT.trans (sharedSiteTrace_congr T rfl (by simp [S,z,hS.1]) (by simp [N,hN.1]) _ _ _ _)
  have hRi : UniformSupplyPatchEdge.portSite (F.inPort b) = u a :=
    (F.inPort_site b).trans hab.symm
  have hRo : UniformSupplyPatchEdge.portSite (F.outPort b) = u a :=
    (F.outPort_site b).trans hab.symm
  have hRt : endpointWalkTrace (R.localPath b) =
      sharedSiteTrace T (u a) (F.inPort b) (F.outPort b) hRi hRo :=
    (R.local_trace b).trans (sharedSiteTrace_congr T hab.symm rfl rfl _ _ _ _)
  have sameNorth (e : UniformSupplyPatchEdge V × Bool)
      (hs : UniformSupplyPatchEdge.portSite e = u a)
      (hd : e.1.val.2 = 1) (hb : e.2 = false) :
      e = (N,false) := by
    apply Prod.ext _ hb
    apply Subtype.ext
    apply Prod.ext _ (hd.trans hN.2.1.symm)
    have hh : e.1.start = N.start := by
      rw [hN.2.2]
      rw [← hs]
      obtain ⟨f,z⟩ := e
      change z = false at hb
      subst z
      rfl
    exact congrArg Subtype.val hh
  have hCommon : endpointVertexPoint (M.port (N,false)) ∈
      sharedSiteTrace T (u a) (F.inPort b) (F.outPort b) hRi hRo := by
    rcases hEnd with ⟨hb,hd,hb'⟩ | ⟨hb,hd,hb'⟩
    · have hb0 : b.val = 0 := by rw [hb]; rfl
      have hp : F.inPort b = F.startPort := by simp [UniformSupplyLinearPorts.inPort,hb0]
      have he := sameNorth (F.inPort b) hRi (by rwa [hp]) (by rwa [hp])
      rw [← he]
      exact sharedSiteTrace_port _ _ _ _ _
    · have hbn : b.val = n := by rw [hb]; rfl
      have hp : F.outPort b = F.endPort := by simp [UniformSupplyLinearPorts.outPort,hbn]
      have he := sameNorth (F.outPort b) hRo (by rwa [hp]) (by rwa [hp])
      rw [← he, sharedSiteTrace_comm]
      exact sharedSiteTrace_port _ _ _ _ _
  have hNonempty : (sharedSiteTrace T (u a) (S,true) (N,false) hSp hNp ∩
      sharedSiteTrace T (u a) (F.inPort b) (F.outPort b) hRi hRo).Nonempty := by
    refine ⟨_,?_,hCommon⟩
    rw [sharedSiteTrace_comm]
    exact sharedSiteTrace_port _ _ _ _ _
  obtain ⟨p,q,hpq,P,hOpen,hTrace⟩ := (T (u a)).overlap_subwalk _ _ _ _ hNonempty
  exact ⟨q.val-p.val,_,P,hOpen,hTrace.trans (by rw [hCt,hRt]; rfl)⟩


/-- The entire boundary/rail contact for each actual coherent square and
actual lifted horizontal rail is one actual open walk in the local rail
piece at index 2i. For all intermediate rings the walk has positive length. -/
theorem uniformSupply_mesh_ring_rail_contact {ω x L m q H V}
    {M : UniformSupplyPortNetwork ω x L V} {T : ∀ w, UniformSupplySiteTree M w}
    (hL : 1 ≤ L) (i : Fin m) (j : Fin q)
    {u : Fin (8*uniformSupplyRingRadius L m q H i) → V}
    (hu : ∀ k, (u k).val = uniformSupplyCoarseRing _ k)
    {v : Fin (uniformSupplyOuter L m q H - uniformSupplyInner L q H + 1) → V}
    (hv : ∀ k, (v k).val = uniformSupplyCoarseRail _ _ (j.val:ℤ) k)
    {hn : 3 ≤ 8*uniformSupplyRingRadius L m q H i}
    (C : UniformSupplyCyclePieces M u hn)
    {F : UniformSupplyLinearPorts v} (R : UniformSupplyLinearPieces M F T)
    (hC : ∀ a,
      let z := cyclePrevious _ (by omega) a
      let inp := ((C.step z).edge,(C.step z).forward)
      let out := ((C.step a).edge,!(C.step a).forward)
      ∃ (hi : UniformSupplyPatchEdge.portSite inp = u a)
        (ho : UniformSupplyPatchEdge.portSite out = u a),
        endpointWalkTrace (C.localPath a) =
        uniformSupply_tree_trace (T (u a)).path ((T (u a)).portIndex inp hi)
          ((T (u a)).portIndex out ho))
    (hstep : ∀ k, (F.step k).edge.val.2 = 0 ∧ (F.step k).forward = false)
    (hS : F.startPort.1.val.2 = 1 ∧ F.startPort.2 = false)
    (hE : F.endPort.1.val.2 = 1 ∧ F.endPort.2 = false) :
    ∃ a b, b.val = 2*i.val ∧
      (((⋃ k, endpointWalkTrace (C.localPath k)) ∪ ⋃ k, endpointWalkTrace (C.corridorPath k)) ∩
        ((⋃ k, endpointWalkTrace (R.localPath k)) ∪ ⋃ k, endpointWalkTrace (R.corridorPath k)) =
         endpointWalkTrace (C.localPath a) ∩ endpointWalkTrace (R.localPath b)) ∧
      ∃ d : ℕ, (0 < i.val → i.val+1 < m → 0 < d) ∧
        ∃ y : Vertex, ∃ P : SAW y d, isOpenWalk ω P ∧
          endpointWalkTrace P = endpointWalkTrace (C.localPath a) ∩ endpointWalkTrace (R.localPath b) := by
  obtain ⟨a,b,hab,hb,huniq,hSin,dS,wS,hN,dN,wN⟩ :=
    uniformSupply_mesh_common_site i j hu hv (hn := hn) C.step
  refine ⟨a,b,hb,uniformSupply_ring_rail_contact_exact C R hL huniq,?_⟩
  let n := uniformSupplyOuter L m q H - uniformSupplyInner L q H
  have hlen : n = 2*(m-1) := by
    dsimp [n,uniformSupplyOuter]
    omega
  by_cases ha : i.val = 0
  · have hzero : b = 0 := Fin.ext (by simp [hb,ha])
    obtain ⟨d,y,P,ho,ht⟩ := uniformSupply_ring_rail_tee_contact C R hab
      ⟨hSin,wS⟩ ⟨hN,dN,wN⟩ (hC a) (Or.inl ⟨hzero,hS⟩)
    exact ⟨d,fun hp => (Nat.ne_of_gt hp ha).elim,y,P,ho,ht⟩
  by_cases hi : i.val+1 < m
  · have hb₀ : 0 < b.val := by omega
    have hb₁ : b.val < n := by omega
    obtain ⟨d,hd,y,P,ho,ht⟩ := uniformSupply_ring_rail_compass_contact C R hL hab huniq
      hstep hb₀ hb₁ (hC a) ⟨hSin,dS,wS⟩ ⟨hN,dN,wN⟩
    exact ⟨d,fun _ _ => hd,y,P,ho,ht⟩
  · have hlast : b = Fin.last n := Fin.ext (by have := i.isLt; change b.val = n; omega)
    obtain ⟨d,y,P,ho,ht⟩ := uniformSupply_ring_rail_tee_contact C R hab
      ⟨hSin,wS⟩ ⟨hN,dN,wN⟩ (hC a) (Or.inr ⟨hlast,hE⟩)
    exact ⟨d,fun _ hh => (hi hh).elim,y,P,ho,ht⟩

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_ring_rail_compass_contact
#print axioms Q23.Repair.uniformSupply_ring_rail_tee_contact
#print axioms Q23.Repair.uniformSupply_mesh_ring_rail_contact
