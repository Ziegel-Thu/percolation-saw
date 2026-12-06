import RepairCombingFrameContractQuotient
import RepairCombingFrameContractGridProject
import RepairCombingFrameContractTerminals

namespace Q23.Repair.CombingSwitch

open Set

section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}

/-- The finite combinatorial task: contract twelve disjoint source subpaths,
retain remaining non-loop physical edge identities separately, and map the seventeen frame
paths to a genuine grid subdivision.  It needs no topology or post-switch
straightening theorem.  The contact paths may have length zero. -/
theorem contract_frame (F : Frame R b hroom S selected) (T : Set G.Vertex)
    (hS : TerminalCycle G T S) (hTframe : Disjoint T F.vertices) :
    Nonempty (ContractedFrame F T) :=
  contract_frame_of_stages F T hS hTframe (frame_contact_runs F)
    (frame_physical_quotient F) (frame_grid_image F)
    (fun Q I => frame_terminal_image F Q I T)

/-- Realizing a union of selected edge-routes is exactly realizing the union
of their actual vertex and edge supports; the vertex term is retained. -/
theorem edgeTrace_eq_graphImage {H : FiniteMultigraph} (M : PathExpansion G H)
    (d : LocalDrawing G) (E : Set H.Edge) :
    M.edgeTrace d E = d.graphImage
      (⋃ f ∈ E, (M.route f).vertexSet) (⋃ f ∈ E, (M.route f).edgeSet) := by
  ext z
  simp only [PathExpansion.edgeTrace, LocalDrawing.pathImage, LocalDrawing.graphImage,
    Set.mem_iUnion, Set.mem_union, Set.mem_image]
  aesop

/-- Transfer the ORIGINAL frame trace calculations along physical support
equalities.  All fields of the earlier normalization certificate are now
derived from separate geometric frame data and finite contraction data. -/
def ContractedFrame.toNormalization (F : Frame R b hroom S selected)
    {T : Set G.Vertex} (C : ContractedFrame F T) (traces : FrameTraces F) :
    Normalization R T b hroom S selected where
  graph := C.graph
  model := C.model
  source := C.source
  terminals := C.terminals
  source_terminal := C.source_terminal
  source_vertices := C.source_vertices
  source_edges := C.source_edges
  terminal_forward := C.terminal_forward
  terminal_backward := C.terminal_backward
  chosen := F.chosen
  chosen_mem := F.chosen_mem
  grid := C.grid
  grid_vertices := C.grid_vertices
  grid_edges := C.grid_edges
  grid_no_terminals := C.grid_no_terminals
  nontrivial_branch_contact := by
    intro x hx
    rcases C.branch_cases x with hzero | ⟨n, hn⟩
    · omega
    · exact ⟨n.1, n.2, by rw [hn, F.contact_image]⟩
  branches_localized := by
    intro x
    rcases C.branch_cases x with hzero | ⟨n, hn⟩
    · exact Or.inl hzero
    · exact Or.inr (by rw [hn]; exact F.contact_avoids_deep n)
  segment_trace := by
    intro seg
    rw [edgeTrace_eq_graphImage, C.segment_route_vertices, C.segment_route_edges]
    exact traces.segments seg
  exterior_trace := by
    rw [edgeTrace_eq_graphImage, C.exterior_route_vertices, C.exterior_route_edges]
    exact traces.exterior

end

/-- The next-layer normalization assembly from an original frame, its local
trace calculations, and the finite contraction of its disjoint contacts. -/
theorem annular_switch_normalize_from_frame
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (T : Set G.Vertex)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)
    (S : GraphCycle G) (hS : TerminalCycle G T S)
    (selected : Finset (Fin s)) (hthree : 3 ≤ selected.card)
    (hstraight : StraightInBand R b (by omega) S selected) :
    Nonempty (Normalization R T b hroom S selected) := by
  obtain ⟨F⟩ := annular_switch_frame R b hroom S selected hthree hstraight
  have traces := annular_switch_frame_traces F hstraight
  obtain ⟨C⟩ := contract_frame F T hS (F.terminals_disjoint T hTout)
  exact ⟨C.toNormalization F traces⟩

end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.contract_frame
#print axioms Q23.Repair.CombingSwitch.edgeTrace_eq_graphImage
#print axioms Q23.Repair.CombingSwitch.ContractedFrame.toNormalization
#print axioms Q23.Repair.CombingSwitch.annular_switch_normalize_from_frame
