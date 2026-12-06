import RepairCombedProtectedJoinSpec
import RepairEndpointOO

open Set
namespace Q23.Repair

private theorem protected_trim_inside_open {G : FiniteMultigraph} {D : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus D a s) (b : ℕ) (hb : 2*b+2 ≤ a) :
    R.toWeakRailedAnnulus.trimOpen b hb ⊆ D.openRegion := by
  have h0 : 2*0+2 ≤ a := by omega
  refine (combing_trimOpen_mono R 0 b h0 hb (Nat.zero_le _)).trans ?_
  let J := R.toWeakRailedAnnulus
  let o := J.trimOuterIndex 0 h0
  let i := J.trimInnerIndex 0 h0
  have oe : (R.circle o).disk.openDisk = D.outer.openDisk := by
    rw [← (R.circle o).disk.interior_closedDisk_eq_openDisk,
      ← D.outer.interior_closedDisk_eq_openDisk,R.outer_boundary o rfl]
  have ie : (R.circle i).disk.closedDisk = D.inner.closedDisk :=
    R.inner_boundary i (by dsimp [i,J,WeakRailedAnnulus.trimInnerIndex]; omega)
  intro x hx
  change x ∈ (R.circle o).disk.openDisk ∧ x ∉ (R.circle i).disk.closedDisk at hx
  change x ∈ D.outer.openDisk ∧ x ∉ D.inner.closedDisk
  simpa [oe,ie] using hx

private theorem protected_open_inside_closed {G : FiniteMultigraph} (D : LocalAnnulusEmbedding G) :
    D.openRegion ⊆ D.closedRegion := by
  rintro x ⟨ho,hi⟩
  exact ⟨combing_openDisk_subset_closedDisk _ ho,
    fun h => hi (combing_openDisk_subset_closedDisk _ h)⟩

private theorem protected_walk_trace_parts {v : Vertex} {n : ℕ} (W : SAW v n)
    (z : Plane) :
    z ∈ endpointWalkTrace W ↔
      (∃ x ∈ range W.vertices, endpointVertexPoint x = z) ∨
      ∃ e ∈ walkEdges W, z ∈ endpointEdgeTrace e := by
  constructor
  · rintro (⟨k,_,_,rfl⟩ | ⟨k,_,_,hz⟩)
    · exact Or.inl ⟨_,⟨k,rfl⟩,rfl⟩
    · let e := edgeOfAdjacent (W.vertices k.castSucc) (W.vertices k.succ) (W.adjacent k)
      refine Or.inr ⟨e,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,?_⟩
      rw [endpoint_edge_trace_adjacent]
      exact hz
  · rintro (⟨x,⟨k,rfl⟩,rfl⟩|⟨e,he,he'⟩)
    · exact Or.inl ⟨k,Nat.zero_le _,Nat.le_of_lt_succ k.isLt,rfl⟩
    · exact endpoint_walk_edge_trace_subset W e he he'

/-- Recover the full point set in any requested trim. Vertex contacts
(including singleton contacts) are handled separately from complete
physical step segments. -/
theorem actual_combed_protected_join_trace
    {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}
    {C : CombedBandChoice ω A n v P e}
    (K : CombedProtectedGraph C) (D : CombedProtectedGeometry C K.G)
    (geom : CombedProtectedTraceGeometry K D) : CombedProtectedJoinTrace K D := by
  classical
  intro s W b hfit
  rw [← D.trim_eq]
  let U := D.rails.toWeakRailedAnnulus.trimOpen b hfit
  have in_open : U ⊆ D.ann.openRegion := protected_trim_inside_open D.rails b hfit
  have in_closed : U ⊆ C.B.annulus.closedRegion := by
    rw [← geom.region]
    exact in_open.trans (protected_open_inside_closed D.ann)
  have phys {x : K.G.Vertex} (hx : x ∈ K.encoding.physical) :
      D.ann.drawing.vertexPoint x = endpointVertexPoint (K.encoding.point x) :=
    (geom.realizes x).trans (K.physical_realizes x hx)
  ext z
  constructor
  · rintro ⟨hw,hz⟩
    refine ⟨?_,hz⟩
    rcases (protected_walk_trace_parts W.walk.2 z).mp hw with ⟨p,hp,he⟩ | ⟨g,hg,he⟩
    · rw [W.vertices] at hp
      obtain ⟨x,hx,rfl⟩ := hp
      by_cases hp : x ∈ K.encoding.physical
      · exact Or.inl ⟨x,hx,(phys hp).trans he⟩
      · have hpt : endpointVertexPoint (K.encoding.point x) ∈ C.B.annulus.closedRegion :=
          he.symm ▸ in_closed hz
        exact (K.terminal_owner_outside x hp hpt).elim
    · change g ∈ (↑(walkEdges W.walk.2) : Set Edge) at hg
      rw [W.edges] at hg
      obtain ⟨f,hf,hlabel⟩ := hg
      by_cases hloc : f ∈ D.ann.drawing.localEdges
      · obtain ⟨g',hg',htrace⟩ := geom.local_edge f hloc
        have eq := Option.some.inj (hg'.symm.trans hlabel)
        subst g'
        exact Or.inr (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,htrace.symm ▸ he⟩⟩)
      · exact (Set.disjoint_left.mp (geom.nonlocal_edge f hloc g hlabel) he (in_open hz)).elim
  · rintro ⟨hs,hz⟩
    refine ⟨(protected_walk_trace_parts W.walk.2 z).mpr ?_,hz⟩
    rcases hs with ⟨x,hx,he⟩|he
    · by_cases hp : x ∈ K.encoding.physical
      · exact Or.inl ⟨K.encoding.point x,W.vertices.symm ▸ ⟨x,hx,rfl⟩,(phys hp).symm.trans he⟩
      · exact (K.terminal_outside x hp ((geom.realizes x).symm ▸ (he.symm ▸ in_closed hz))).elim
    · obtain ⟨f,hf⟩ := mem_iUnion.mp he
      obtain ⟨hfS,hfI⟩ := mem_iUnion.mp hf
      obtain ⟨hloc,_⟩ := mem_iUnion.mp hfI
      obtain ⟨g,hlabel,hE⟩ := geom.local_edge f hloc
      have hc : g ∈ (↑(walkEdges W.walk.2) : Set Edge) := W.edges.symm ▸ ⟨f,hfS,hlabel⟩
      exact Or.inr ⟨g,hc,hE ▸ hfI⟩

end Q23.Repair
#print axioms Q23.Repair.actual_combed_protected_join_trace
