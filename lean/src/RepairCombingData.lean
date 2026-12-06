import RepairBandData

/-!
# Concrete interfaces for the five steps of the annular combing proof

The first direct child covers manuscript §3, steps 1–3.  Its output consists of
actual whole transverse subpaths of a cycle in the ORIGINAL graph.  The second
child performs the routing in step 4, and the third reduces the number of used
rails as in step 5.  None of the structures below contains a combing theorem,
a treewidth conclusion, or a supplied replacement cycle.
-/

namespace Q23.Repair

/-- The final clipping depth h(N) in manuscript (3.1). -/
def trimDepth (N : ℕ) : ℕ := 11 * tau N + 13

/-- The retained vertex set keeps both endpoints, including isolated endpoints.
For an empty river family it is exactly the original cycle's vertex set. -/
def riverRetainedVertices {G : FiniteMultigraph} (S : GraphCycle G) {r : ℕ}
    (river : Fin r → GraphPath G) : Set G.Vertex :=
  S.vertexSet \ ⋃ i, (river i).vertexSet \ {(river i).start, (river i).finish}

/-- Only the edges of the whole transverse paths are removed. -/
def riverRetainedEdges {G : FiniteMultigraph} (S : GraphCycle G) {r : ℕ}
    (river : Fin r → GraphPath G) : Set G.Edge :=
  S.edgeSet \ ⋃ i, (river i).edgeSet

/-- Manuscript §3, end of step 3 and the retained subgraph in step 4.

The work boundaries are C₂ and C_{a-1}: indices 1 and a-2, obtained by one
layer of clipping.  Paths are oriented from the outer work boundary to the
inner one.  They are subpaths of the actual input cycle and are cut BEFORE
any deeper clipping.  Different paths may share endpoints, but no internal
vertex of one path belongs to another path.  The last condition protects the
complete geometric retained subgraph, not just its edges.
-/
structure AnnularRiverCut {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (S : GraphCycle G)
    (b : ℕ) (hfit : 2 * b + 2 ≤ a) where
  work_fit : 2 * 1 + 2 ≤ a
  count : ℕ
  river : Fin count → GraphPath G
  river_nontrivial : ∀ i, 0 < (river i).length
  river_vertices_in_cycle : ∀ i, (river i).vertexSet ⊆ S.vertexSet
  river_edges_in_cycle : ∀ i, (river i).edgeSet ⊆ S.edgeSet
  river_edges_local : ∀ i, (river i).edgeSet ⊆ A.drawing.localEdges
  river_start_on_outer : ∀ i,
    (river i).start ∈
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 work_fit)).cycle.vertexSet
  river_finish_on_inner : ∀ i,
    (river i).finish ∈
      (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 work_fit)).cycle.vertexSet
  river_interior_in_work : ∀ i, A.drawing.pathInterior (river i) ⊆
    R.toWeakRailedAnnulus.trimOpen 1 work_fit
  rivers_meet_only_at_ends : ∀ i j, i ≠ j →
    Disjoint ((river i).vertexSet \ {(river i).start, (river i).finish})
      (river j).vertexSet
  retained_avoids_trim :
    Disjoint (A.drawing.graphImage (riverRetainedVertices S river)
      (riverRetainedEdges S river)) (R.toWeakRailedAnnulus.trimClosed b hfit)

/-- The WHOLE point-set intersection is the union of the selected rail traces.
The cardinality of `selected` is deliberately not part of this definition. -/
def StraightInBand {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (b : ℕ) (hfit : 2 * b + 2 ≤ a)
    (S : GraphCycle G) (selected : Finset (Fin s)) : Prop :=
  A.drawing.cycleImage S ∩ R.toWeakRailedAnnulus.trimOpen b hfit =
    (⋃ j ∈ selected, A.drawing.pathImage (R.rail j)) ∩
      R.toWeakRailedAnnulus.trimOpen b hfit

/-- One genuine local switch: an actual terminal cycle with at least three
used rails must be replaced by an actual cycle using exactly two fewer rails.
The clipping expense is exactly three layers on each side. -/
def ThreeRailSwitch {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (T : Set G.Vertex) : Prop :=
  ∀ (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a),
    ∀ S : GraphCycle G, TerminalCycle G T S →
      ∀ selected : Finset (Fin s), 3 ≤ selected.card →
        StraightInBand R b (by omega) S selected →
        ∃ S' : GraphCycle G, TerminalCycle G T S' ∧
          ∃ selected' : Finset (Fin s), selected'.card = selected.card - 2 ∧
            StraightInBand R (b + 3) (by omega) S' selected'

theorem combing_cut_fit (N a : ℕ) (ha : 22 * tau N + 36 ≤ a) :
    2 * (2 * tau N + 4) + 2 ≤ a := by omega

theorem combing_route_fit (N a : ℕ) (ha : 22 * tau N + 36 ≤ a) :
    2 * (8 * tau N + 10) + 2 ≤ a := by omega

theorem combing_final_fit (N a : ℕ) (ha : 22 * tau N + 36 ≤ a) :
    2 * trimDepth N + 2 ≤ a := by
  unfold trimDepth
  omega

theorem combing_final_circle_count (N a : ℕ) (ha : 22 * tau N + 36 ≤ a) :
    10 ≤ a - 2 * trimDepth N := by
  unfold trimDepth
  omega

/-- In particular, zero rivers do not erase isolated cycle contacts. -/
theorem riverRetainedVertices_zero {G : FiniteMultigraph} (S : GraphCycle G)
    (river : Fin 0 → GraphPath G) : riverRetainedVertices S river = S.vertexSet := by
  simp [riverRetainedVertices]

theorem riverRetainedEdges_zero {G : FiniteMultigraph} (S : GraphCycle G)
    (river : Fin 0 → GraphPath G) : riverRetainedEdges S river = S.edgeSet := by
  simp [riverRetainedEdges]

/-- This inclusion uses the actual disk parametrization, not Jordan separation. -/
theorem combing_openDisk_subset_closedDisk (D : JordanDisk) :
    D.openDisk ⊆ D.closedDisk := by
  rintro x ⟨p, _hp, rfl⟩
  exact ⟨p, rfl⟩

/-- Clipping more layers only shrinks the open band.  Both changes of boundary
are justified by the supplied circles' genuine nested Jordan disks. -/
theorem combing_trimOpen_mono {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (b c : ℕ)
    (hb : 2 * b + 2 ≤ a) (hc : 2 * c + 2 ≤ a) (hbc : b ≤ c) :
    R.toWeakRailedAnnulus.trimOpen c hc ⊆ R.toWeakRailedAnnulus.trimOpen b hb := by
  rcases lt_or_eq_of_le hbc with hlt | rfl
  · let ob := R.toWeakRailedAnnulus.trimOuterIndex b hb
    let oc := R.toWeakRailedAnnulus.trimOuterIndex c hc
    let ib := R.toWeakRailedAnnulus.trimInnerIndex b hb
    let ic := R.toWeakRailedAnnulus.trimInnerIndex c hc
    have hout : (R.circle oc).disk.closedDisk ⊆ (R.circle ob).disk.openDisk :=
      R.nested ob oc (by dsimp [ob, oc, WeakRailedAnnulus.trimOuterIndex]; omega)
    have hin : (R.circle ib).disk.closedDisk ⊆ (R.circle ic).disk.openDisk :=
      R.nested ic ib (by dsimp [ib, ic, WeakRailedAnnulus.trimInnerIndex]; omega)
    intro x hx
    change x ∈ (R.circle oc).disk.openDisk ∧ x ∉ (R.circle ic).disk.closedDisk at hx
    change x ∈ (R.circle ob).disk.openDisk ∧ x ∉ (R.circle ib).disk.closedDisk
    exact ⟨hout (combing_openDisk_subset_closedDisk _ hx.1),
      fun h => hx.2 (combing_openDisk_subset_closedDisk _ (hin h))⟩
  · exact Set.Subset.rfl

theorem combing_trimOpen_subset_trimClosed {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : RailedAnnulus A a s)
    (b : ℕ) (hb : 2 * b + 2 ≤ a) :
    R.toWeakRailedAnnulus.trimOpen b hb ⊆ R.toWeakRailedAnnulus.trimClosed b hb := by
  intro x hx
  exact ⟨combing_openDisk_subset_closedDisk _ hx.1,
    fun h => hx.2 (combing_openDisk_subset_closedDisk _ h)⟩

/-- The exact WHOLE-trace property is retained under further clipping. -/
theorem combing_straight_deeper {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (b c : ℕ)
    (hb : 2 * b + 2 ≤ a) (hc : 2 * c + 2 ≤ a) (hbc : b ≤ c)
    (S : GraphCycle G) (selected : Finset (Fin s))
    (hstraight : StraightInBand R b hb S selected) : StraightInBand R c hc S selected := by
  unfold StraightInBand at hstraight ⊢
  apply Set.Subset.antisymm
  · intro x hx
    have hxb : x ∈ A.drawing.cycleImage S ∩ R.toWeakRailedAnnulus.trimOpen b hb :=
      ⟨hx.1, combing_trimOpen_mono R b c hb hc hbc hx.2⟩
    rw [hstraight] at hxb
    exact ⟨hxb.1, hx.2⟩
  · intro x hx
    have hxb : x ∈ (⋃ j ∈ selected, A.drawing.pathImage (R.rail j)) ∩
        R.toWeakRailedAnnulus.trimOpen b hb :=
      ⟨hx.1, combing_trimOpen_mono R b c hb hc hbc hx.2⟩
    rw [← hstraight] at hxb
    exact ⟨hxb.1, hx.2⟩

end Q23.Repair

#print axioms Q23.Repair.AnnularRiverCut
#print axioms Q23.Repair.riverRetainedVertices_zero
#print axioms Q23.Repair.combing_final_circle_count
#print axioms Q23.Repair.combing_trimOpen_mono
#print axioms Q23.Repair.combing_straight_deeper
