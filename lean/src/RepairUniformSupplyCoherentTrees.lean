import RepairUniformSupplySiteRoutes

open Set
namespace Q23.Repair

/-- A single chosen open spanning path per coarse site, shared by all
incident routes. Ring and rail subpaths may not choose their cuts separately. -/
structure UniformSupplySiteTree {ω x L V} (M : UniformSupplyPortNetwork ω x L V)
    (w : V) where
  root : Vertex
  length : ℕ
  path : SAW root length
  isOpen : isOpenWalk ω path
  vertices : range path.vertices = range (M.circle w).circle.vertex
  trace_boundary : endpointWalkTrace path ⊆ (M.circle w).circle.disk.boundary

theorem UniformSupplyPortNetwork.site_tree_exists {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) (hL : 8 ≤ L) (w : V) :
    Nonempty (UniformSupplySiteTree M w) := by
  obtain ⟨_,d,T,_,_,hTV,hTO,_,hTE⟩ := M.local_open_spanning_path hL w
  refine ⟨⟨_,d,T,hTO,hTV,uniformSupply_site_tree_trace_boundary T hTV.le ?_⟩⟩
  intro e he
  obtain ⟨j,_,hj⟩ := hTE e he
  exact ⟨j,hj⟩

noncomputable def UniformSupplyPortNetwork.siteTrees {ω x L V}
    (M : UniformSupplyPortNetwork ω x L V) (hL : 8 ≤ L) (w : V) :
    UniformSupplySiteTree M w := Classical.choice (M.site_tree_exists hL w)

theorem UniformSupplySiteTree.portIndex_exists {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {w : V}
    (T : UniformSupplySiteTree M w) (e : UniformSupplyPatchEdge V × Bool)
    (h : UniformSupplyPatchEdge.portSite e = w) :
    ∃ i, T.path.vertices i = M.port e := by
  change M.port e ∈ range T.path.vertices
  rw [T.vertices]
  have ht := M.site_port_on_boundary e
  rw [h] at ht
  exact (M.circle w).circle.lattice_boundary_vertex _ ht

noncomputable def UniformSupplySiteTree.portIndex {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {w : V}
    (T : UniformSupplySiteTree M w) (e : UniformSupplyPatchEdge V × Bool)
    (h : UniformSupplyPatchEdge.portSite e = w) : Fin (T.length+1) :=
  Classical.choose (T.portIndex_exists e h)

@[simp] theorem UniformSupplySiteTree.portIndex_spec {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {w : V}
    (T : UniformSupplySiteTree M w) (e : UniformSupplyPatchEdge V × Bool)
    (h : UniformSupplyPatchEdge.portSite e = w) :
    T.path.vertices (T.portIndex e h) = M.port e := Classical.choose_spec (T.portIndex_exists e h)

private theorem coherent_section_pathConnected {v : Vertex} {m : ℕ}
    (P : SAW v m) (a b : Fin (m+1)) (h : a.val ≤ b.val) :
    IsPathConnected (endpointWalkSection P a.val b.val) := by
  rw [← (uniformSupply_saw_interval_support P a b h).2.2.2]
  exact uniformSupply_trace_pathConnected _

private theorem coherent_tree_trace_joined {v : Vertex} {m : ℕ} (P : SAW v m)
    (i j : Fin (m+1)) :
    JoinedIn (uniformSupply_tree_trace P i j)
      (endpointVertexPoint (P.vertices i)) (endpointVertexPoint (P.vertices j)) := by
  by_cases h : i.val ≤ j.val
  · rw [uniformSupply_tree_trace,min_eq_left h,max_eq_right h]
    exact (coherent_section_pathConnected P i j h).joinedIn _ (Or.inl ⟨i,le_rfl,h,rfl⟩)
      _ (Or.inl ⟨j,h,le_rfl,rfl⟩)
  · have h' : j.val ≤ i.val := le_of_not_ge h
    rw [uniformSupply_tree_trace,min_eq_right h',max_eq_left h']
    exact (coherent_section_pathConnected P j i h').joinedIn _ (Or.inl ⟨i,h',le_rfl,rfl⟩)
      _ (Or.inl ⟨j,le_rfl,h',rfl⟩)

private theorem coherent_section_subset {v : Vertex} {m : ℕ} (P : SAW v m)
    {a b c d : ℕ} (hac : a ≤ c) (hdb : d ≤ b) :
    endpointWalkSection P c d ⊆ endpointWalkSection P a b := by
  intro p hp
  rcases hp with ⟨i,hi₁,hi₂,hi₃⟩ | ⟨i,hi₁,hi₂,hi₃⟩
  · exact Or.inl ⟨i,hac.trans hi₁,hi₂.trans hdb,hi₃⟩
  · exact Or.inr ⟨i,hac.trans hi₁,hi₂.trans_le hdb,hi₃⟩

private theorem coherent_tree_trace_subset {v : Vertex} {m : ℕ} (P : SAW v m)
    (i j : Fin (m+1)) :
    uniformSupply_tree_trace P i j ⊆ endpointWalkTrace P :=
  coherent_section_subset P (Nat.zero_le _) (max_le
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))

theorem UniformSupplySiteTree.compass_cross_of_chosen_tree {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {w : V}
    (T : UniformSupplySiteTree M w) (hL : 1 ≤ L)
    (eW eE eS eN : UniformSupplyPatchEdge V)
    (hW : eW.finish = w) (hE : eE.start = w)
    (hS : eS.finish = w) (hN : eN.start = w)
    (hWd : eW.val.2 = 0) (hEd : eE.val.2 = 0)
    (hSd : eS.val.2 = 1) (hNd : eN.val.2 = 1) :
    (uniformSupply_tree_trace T.path (T.portIndex (eW,true) hW) (T.portIndex (eE,false) hE) ∩
      uniformSupply_tree_trace T.path (T.portIndex (eS,true) hS) (T.portIndex (eN,false) hN)).Nonempty := by
  let C := (M.circle w).circle
  let P := T.path
  have hPB : endpointWalkTrace P ⊆ C.disk.boundary := T.trace_boundary
  have hL' := hL
  let z : Plane := endpointVertexPoint (uniformSupplySite L x w.val)
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL'
  have hD : C.disk.closedDisk ⊆ geometricBox z (3*(L:ℝ)) := by
    intro p hp
    have hz := uniformSupply_disk_subset_box C.disk _ _ (M.circle w).outer hp
    exact ⟨hz.1.trans (by linarith),hz.2.trans (by linarith)⟩
  let iW := T.portIndex (eW,true) hW
  let iE := T.portIndex (eE,false) hE
  let iS := T.portIndex (eS,true) hS
  let iN := T.portIndex (eN,false) hN
  have hiW : P.vertices iW = M.port (eW,true) := T.portIndex_spec _ _
  have hiE : P.vertices iE = M.port (eE,false) := T.portIndex_spec _ _
  have hiS : P.vertices iS = M.port (eS,true) := T.portIndex_spec _ _
  have hiN : P.vertices iN = M.port (eN,false) := T.portIndex_spec _ _
  obtain ⟨W⟩ := M.compass_tail_exists hL' (eW,true)
  obtain ⟨E⟩ := M.compass_tail_exists hL' (eE,false)
  obtain ⟨S⟩ := M.compass_tail_exists hL' (eS,true)
  obtain ⟨N⟩ := M.compass_tail_exists hL' (eN,false)
  have hb (e : UniformSupplyPatchEdge V × Bool)
      (U : UniformSupplyCompassTail M e) (he : UniformSupplyPatchEdge.portSite e = w) :
      U.trace ⊆ geometricBox z (3*(L:ℝ)) := by
    have hh := U.in_square
    rwa [he] at hh
  have hc (e : UniformSupplyPatchEdge V × Bool)
      (U : UniformSupplyCompassTail M e) (he : UniformSupplyPatchEdge.portSite e = w) :
      U.trace ∩ C.disk.closedDisk = {endpointVertexPoint (M.port e)} := by
    have hh := U.contact hL'
    rwa [he] at hh
  have hside (e : UniformSupplyPatchEdge V × Bool)
      (U : UniformSupplyCompassTail M e) (he : UniformSupplyPatchEdge.portSite e = w) :
      longCoordinate e.1.val.2 (endpointVertexPoint U.endVertex) =
        longCoordinate e.1.val.2 z + (if e.2 then -(3*(L:ℝ)) else 3*(L:ℝ)) := by
    have hh := U.end_on_side
    rwa [he] at hh
  have hsideW := hside (eW,true) W hW
  have hsideE := hside (eE,false) E hE
  have hsideS := hside (eS,true) S hS
  have hsideN := hside (eN,false) N hN
  simp [hWd,longCoordinate] at hsideW
  simp [hEd,longCoordinate] at hsideE
  simp [hSd,longCoordinate] at hsideS
  simp [hNd,longCoordinate] at hsideN
  have hne (e f : UniformSupplyPatchEdge V) (he : e.val.2 = 0) (hf : f.val.2 = 1) : e ≠ f := by
    intro hh
    have hh' := congrArg (fun e : UniformSupplyPatchEdge V => e.val.2.val) hh
    simp [he,hf] at hh'
  have htree (i j : Fin (T.length+1)) :
      uniformSupply_tree_trace P i j ⊆ C.disk.closedDisk := by
    intro p hp
    have h := hPB (coherent_tree_trace_subset P i j hp)
    rw [C.disk.boundary_eq_closed_sdiff_open] at h
    exact h.1
  have hh := coherent_tree_trace_joined P iW iE
  have hv := coherent_tree_trace_joined P iS iN
  rw [hiW,hiE] at hh
  rw [hiS,hiN] at hv
  change (uniformSupply_tree_trace P iW iE ∩ uniformSupply_tree_trace P iS iN).Nonempty
  exact uniformSupply_opposite_routes_meet (by positivity : 0 < 3*(L:ℝ)) C.disk hD
    W.trace E.trace S.trace N.trace _ _
    (W.trace_connected.joinedIn _ W.port_mem _ W.end_mem)
    (E.trace_connected.joinedIn _ E.port_mem _ E.end_mem)
    (S.trace_connected.joinedIn _ S.port_mem _ S.end_mem)
    (N.trace_connected.joinedIn _ N.port_mem _ N.end_mem) hh hv
    (hb (eW,true) W hW) (hb (eE,false) E hE) (hb (eS,true) S hS) (hb (eN,false) N hN)
    (htree _ _) (htree _ _)
    (hc (eW,true) W hW) (hc (eE,false) E hE) (hc (eS,true) S hS) (hc (eN,false) N hN)
    (W.disjoint hL' (hne eW eS hWd hSd) S) (W.disjoint hL' (hne eW eN hWd hNd) N)
    (E.disjoint hL' (hne eE eS hEd hSd) S) (E.disjoint hL' (hne eE eN hEd hNd) N)
    (by linarith only [hsideW]) (by linarith only [hsideE])
    (by linarith only [hsideS]) (by linarith only [hsideN])


/-- The two actual opposite port routes in this SAME chosen site tree have
exactly one positive-length shared physical SAW interval. -/
theorem UniformSupplySiteTree.compass_cross_exact {ω x L V}
    {M : UniformSupplyPortNetwork ω x L V} {w : V}
    (T : UniformSupplySiteTree M w) (hL' : 1 ≤ L)
    (eW eE eS eN : UniformSupplyPatchEdge V)
    (hW : eW.finish = w) (hE : eE.start = w)
    (hS : eS.finish = w) (hN : eN.start = w)
    (hWd : eW.val.2 = 0) (hEd : eE.val.2 = 0)
    (hSd : eS.val.2 = 1) (hNd : eN.val.2 = 1) :
    let iW := T.portIndex (eW,true) hW
    let iE := T.portIndex (eE,false) hE
    let iS := T.portIndex (eS,true) hS
    let iN := T.portIndex (eN,false) hN
    ∃ a b : Fin (T.length+1), a.val < b.val ∧
      ∃ Q : SAW (T.path.vertices a) (b.val-a.val),
        isOpenWalk ω Q ∧ endpointWalkTrace Q =
          uniformSupply_tree_trace T.path iW iE ∩ uniformSupply_tree_trace T.path iS iN := by
  intro iW iE iS iN
  let P := T.path
  let m := T.length
  have ho := T.isOpen
  have hw : P.vertices iW = M.port (eW,true) := T.portIndex_spec _ _
  have he : P.vertices iE = M.port (eE,false) := T.portIndex_spec _ _
  have hs : P.vertices iS = M.port (eS,true) := T.portIndex_spec _ _
  have hn : P.vertices iN = M.port (eN,false) := T.portIndex_spec _ _
  have hh : (uniformSupply_tree_trace P iW iE ∩ uniformSupply_tree_trace P iS iN).Nonempty :=
    T.compass_cross_of_chosen_tree hL' eW eE eS eN hW hE hS hN hWd hEd hSd hNd
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := uniformSupply_lattice_sections_overlap_index P _ _ _ _ hh
  have hneq (e f : UniformSupplyPatchEdge V) (a b : Bool)
      (h₀ : e.val.2 = 0) (h₁ : f.val.2 = 1) :
      M.port (e,a) ≠ M.port (f,b) := by
    intro h
    have heq := congrArg (fun e : UniformSupplyPatchEdge V × Bool => e.1.val.2.val)
      (M.ports_injective hL' h)
    simp [h₀,h₁] at heq
  have hnWS : iW.val ≠ iS.val := fun h => hneq eW eS true true hWd hSd
    (hw.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hs))
  have hnWN : iW.val ≠ iN.val := fun h => hneq eW eN true false hWd hNd
    (hw.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hn))
  have hnES : iE.val ≠ iS.val := fun h => hneq eE eS false true hEd hSd
    (he.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hs))
  have hnEN : iE.val ≠ iN.val := fun h => hneq eE eN false false hEd hNd
    (he.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hn))
  have hnWE : iW.val ≠ iE.val := by
    intro h
    have heq := M.ports_injective hL' (hw.symm.trans ((congrArg P.vertices (Fin.ext h)).trans he))
    exact (by decide : true ≠ false) (congrArg Prod.snd heq)
  have hnSN : iS.val ≠ iN.val := by
    intro h
    have heq := M.ports_injective hL' (hs.symm.trans ((congrArg P.vertices (Fin.ext h)).trans hn))
    exact (by decide : true ≠ false) (congrArg Prod.snd heq)
  let a := max (min iW.val iE.val) (min iS.val iN.val)
  let b := min (max iW.val iE.val) (max iS.val iN.val)
  have hab : a < b := by
    dsimp [a,b]
    omega
  let j : Fin (m+1) := ⟨b,by dsimp [b]; have := iW.isLt; have := iE.isLt; omega⟩
  let i : Fin (m+1) := ⟨a,by have := j.isLt; change b < m+1 at this; omega⟩
  let Q := uniformSupply_saw_interval P i j hab.le
  have hQ := uniformSupply_saw_interval_support P i j hab.le
  refine ⟨i,j,hab,Q,
    fun e he => ho e (hQ.2.2.1 he),?_⟩
  rw [hQ.2.2.2, uniformSupply_tree_trace,uniformSupply_tree_trace,
    uniformSupply_sections_inter_exact _ _ _ _ _ hab]

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyPortNetwork.site_tree_exists
#print axioms Q23.Repair.UniformSupplySiteTree.compass_cross_of_chosen_tree
#print axioms Q23.Repair.UniformSupplySiteTree.compass_cross_exact
