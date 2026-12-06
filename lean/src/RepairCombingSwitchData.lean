import RepairCombingData
import RepairGridCore

/-!
The three used rails need not meet a circle at single vertices.  A normalization
must therefore supply an ACTUAL quotient graph, branch paths in the original
graph, and original paths representing the quotient edges.  No desired lifted
cycle or final combing statement is a field of these certificates.
-/

namespace Q23.Repair.CombingSwitch

structure PathExpansion (G H : FiniteMultigraph) where
  branchPath : H.Vertex → GraphPath G
  branch_disjoint : ∀ x y, x ≠ y →
    Disjoint (branchPath x).vertexSet (branchPath y).vertexSet
  route : H.Edge → GraphPath G
  route_positive : ∀ f, 0 < (route f).length
  route_incidence : ∀ f,
    ((route f).start ∈ (branchPath (H.src f)).vertexSet ∧
      (route f).finish ∈ (branchPath (H.dst f)).vertexSet) ∨
    ((route f).start ∈ (branchPath (H.dst f)).vertexSet ∧
      (route f).finish ∈ (branchPath (H.src f)).vertexSet)
  route_inner_avoids_branches : ∀ (f : H.Edge) (j : Fin ((route f).length + 1)),
    0 < j.val → j.val < (route f).length →
    ∀ x, (route f).vertex j ∉ (branchPath x).vertexSet
  route_inner_avoids_routes : ∀ f g, f ≠ g → ∀ j : Fin ((route f).length + 1),
    0 < j.val → j.val < (route f).length → (route f).vertex j ∉ (route g).vertexSet
  route_edge_disjoint : ∀ f g, f ≠ g → Disjoint (route f).edgeSet (route g).edgeSet
  branch_route_edge_disjoint : ∀ x f,
    Disjoint (branchPath x).edgeSet (route f).edgeSet

def PathExpansion.edgeTrace {G H : FiniteMultigraph} (M : PathExpansion G H)
    (d : LocalDrawing G) (edges : Set H.Edge) : Set Plane :=
  ⋃ f ∈ edges, d.pathImage (M.route f)

def PathExpansion.vertices {G H : FiniteMultigraph} (M : PathExpansion G H)
    (Q : GraphCycle H) : Set G.Vertex :=
  (⋃ x ∈ Q.vertexSet, (M.branchPath x).vertexSet) ∪
    ⋃ f ∈ Q.edgeSet, (M.route f).vertexSet

def PathExpansion.edges {G H : FiniteMultigraph} (M : PathExpansion G H)
    (Q : GraphCycle H) : Set G.Edge :=
  (⋃ x ∈ Q.vertexSet, (M.branchPath x).edgeSet) ∪
    ⋃ f ∈ Q.edgeSet, (M.route f).edgeSet

/-- The generic path-lifting output.  It concerns any simple quotient cycle,
not annuli or rail counts.  Only actually used branch paths may add edges. -/
structure LiftSupport {G H : FiniteMultigraph} (M : PathExpansion G H)
    (Q : GraphCycle H) (L : GraphCycle G) : Prop where
  route_vertices : ∀ f ∈ Q.edgeSet, (M.route f).vertexSet ⊆ L.vertexSet
  route_edges : ∀ f ∈ Q.edgeSet, (M.route f).edgeSet ⊆ L.edgeSet
  vertices_supported : L.vertexSet ⊆ M.vertices Q
  edges_supported : L.edgeSet ⊆ M.edges Q
  visits_branches : ∀ x ∈ Q.vertexSet,
    ((M.branchPath x).vertexSet ∩ L.vertexSet).Nonempty

/-- Rows two, three, third-last and second-last of the CURRENT clipped band.
Indices are zero-based in the original circle family. -/
def rowIndex (a b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a) : Fin 4 → Fin a :=
  ![⟨b + 1, by omega⟩, ⟨b + 2, by omega⟩,
    ⟨a - b - 3, by omega⟩, ⟨a - b - 2, by omega⟩]

def chosenSet {s : ℕ} (chosen : Fin 3 ↪ Fin s) : Finset (Fin s) :=
  Finset.univ.map chosen

/-- In the open strip between rows two and three, A and B use column one,
whereas C uses column three.  These are the actual routes in GridCore. -/
def survivingColumn : Fin 3 → Fin 3 := ![0, 0, 2]

def afterSwitch {s : ℕ} (selected : Finset (Fin s)) (chosen : Fin 3 ↪ Fin s)
    (choice : Fin 3) : Finset (Fin s) :=
  (selected \ chosenSet chosen) ∪ {chosen (survivingColumn choice)}

def middleTrace {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (chosen : Fin 3 ↪ Fin s)
    (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a) : Grid43Segment → Set Plane
  | .horizontal _ _ => ∅
  | .vertical r c => if r = 1 then
      A.drawing.pathImage (R.rail (chosen c)) ∩
        R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega)
    else ∅

/-- Concrete output of contracting the twelve whole circle–rail contacts.
The source-cycle equations relate the quotient to the specified original S.
The last two equations concern source paths/segments, not an output cycle.
-/
structure Normalization {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} (R : RailedAnnulus A a s) (T : Set G.Vertex)
    (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)
    (S : GraphCycle G) (selected : Finset (Fin s)) where
  graph : FiniteMultigraph
  model : PathExpansion G graph
  source : GraphCycle graph
  terminals : Set graph.Vertex
  source_terminal : TerminalCycle graph terminals source
  source_vertices : model.vertices source = S.vertexSet
  source_edges : model.edges source = S.edgeSet
  terminal_forward : ∀ t ∈ T, ∃ x ∈ terminals, (model.branchPath x).vertexSet = {t}
  terminal_backward : ∀ x ∈ terminals, ∃ t ∈ T, (model.branchPath x).vertexSet = {t}
  chosen : Fin 3 ↪ Fin s
  chosen_mem : ∀ i, chosen i ∈ selected
  grid : Grid43Subdivision graph
  grid_vertices : source.vertexSet ∩ grid.vertices = grid.columnVertices
  grid_edges : source.edgeSet ∩ grid.edges = grid.columnEdges
  grid_no_terminals : Disjoint terminals grid.vertices
  nontrivial_branch_contact : ∀ x, 0 < (model.branchPath x).length →
    ∃ (i : Fin 4) (j : Fin 3), A.drawing.pathImage (model.branchPath x) =
      A.drawing.cycleImage (R.circle (rowIndex a b hroom i)).cycle ∩
        A.drawing.pathImage (R.rail (chosen j))
  branches_localized : ∀ x, (model.branchPath x).length = 0 ∨
    Disjoint (A.drawing.pathImage (model.branchPath x))
      (R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega))
  segment_trace : ∀ seg,
    model.edgeTrace A.drawing (grid.segment seg).edgeSet ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
      middleTrace R chosen b hroom seg
  exterior_trace :
    model.edgeTrace A.drawing (source.edgeSet \ grid.edges) ∩
      R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega) =
      (⋃ j ∈ selected \ chosenSet chosen, A.drawing.pathImage (R.rail j)) ∩
        R.toWeakRailedAnnulus.trimOpen (b + 3) (by omega)

theorem chosenSet_card {s : ℕ} (chosen : Fin 3 ↪ Fin s) :
    (chosenSet chosen).card = 3 := by simp [chosenSet]

theorem chosenSet_subset {s : ℕ} (selected : Finset (Fin s)) (chosen : Fin 3 ↪ Fin s)
    (hchosen : ∀ i, chosen i ∈ selected) : chosenSet chosen ⊆ selected := by
  intro j hj
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_map.mp hj
  exact hchosen i

theorem afterSwitch_card {s : ℕ} (selected : Finset (Fin s)) (chosen : Fin 3 ↪ Fin s)
    (hchosen : ∀ i, chosen i ∈ selected) (choice : Fin 3) :
    (afterSwitch selected chosen choice).card = selected.card - 2 := by
  classical
  have hsub := chosenSet_subset selected chosen hchosen
  have hsurvive : chosen (survivingColumn choice) ∈ chosenSet chosen :=
    Finset.mem_map.mpr ⟨survivingColumn choice, Finset.mem_univ _, rfl⟩
  have hdis : Disjoint (selected \ chosenSet chosen) {chosen (survivingColumn choice)} := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    have heq : j = chosen (survivingColumn choice) := Finset.mem_singleton.mp hj'
    exact (Finset.mem_sdiff.mp hj).2 (by simpa only [heq] using hsurvive)
  have hcard := Finset.card_le_card hsub
  rw [chosenSet_card] at hcard
  unfold afterSwitch
  rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hsub,
    chosenSet_card, Finset.card_singleton]
  omega

end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.afterSwitch_card
