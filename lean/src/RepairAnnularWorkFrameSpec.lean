import RepairCombingSwitchFrameCore
import RepairAnnularGridContactCollapse

open Set
namespace Q23.Repair.CombingSwitch

section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s) (b : ℕ) (hroom : 2 * (b + 3) + 10 ≤ a)

noncomputable def workContact (chosen : Fin 3 ↪ Fin s) (n : Grid43Node) : GraphPath G :=
  (R.gridContact (rowIndex a b hroom n.1,chosen n.2)).arc.path

def frameInterior (P : GraphPath G) (v : G.Vertex) : Prop :=
  ∃ i : Fin (P.length+1), 0 < i.val ∧ i.val < P.length ∧ P.vertex i = v

structure WorkHorizontalGaps (selected : Finset (Fin s)) where
  chosen : Fin 3 ↪ Fin s
  used : ∀ c, chosen c ∈ selected
  path : Fin 4 → Fin 2 → GraphPath G
  positive : ∀ r c, 0 < (path r c).length
  start : ∀ r c, (path r c).start ∈
    (workContact R b hroom chosen (Grid43Segment.horizontal r c).first).vertexSet
  finish : ∀ r c, (path r c).finish ∈
    (workContact R b hroom chosen (Grid43Segment.horizontal r c).last).vertexSet
  vertices : ∀ r c, (path r c).vertexSet ⊆ (R.circle (rowIndex a b hroom r)).cycle.vertexSet
  edges : ∀ r c, (path r c).edgeSet ⊆ (R.circle (rowIndex a b hroom r)).cycle.edgeSet
  clear : ∀ r c v, frameInterior (path r c) v → ∀ t ∈ selected, v ∉ (R.rail t).vertexSet
  edge_clear : ∀ r c t, t ∈ selected → Disjoint (path r c).edgeSet (R.rail t).edgeSet
  other_v : ∀ r c u d, (r,c) ≠ (u,d) → ∀ v, frameInterior (path r c) v →
    v ∉ (path u d).vertexSet
  other_e : ∀ r c u d, (r,c) ≠ (u,d) → Disjoint (path r c).edgeSet (path u d).edgeSet

structure WorkVerticalGaps (chosen : Fin 3 ↪ Fin s) where
  path : Fin 3 → Fin 3 → GraphPath G
  positive : ∀ r c, 0 < (path r c).length
  start : ∀ r c, (path r c).start ∈
    (workContact R b hroom chosen (Grid43Segment.vertical r c).first).vertexSet
  finish : ∀ r c, (path r c).finish ∈
    (workContact R b hroom chosen (Grid43Segment.vertical r c).last).vertexSet
  vertices : ∀ r c, (path r c).vertexSet ⊆ (R.rail (chosen c)).vertexSet
  edges : ∀ r c, (path r c).edgeSet ⊆ (R.rail (chosen c)).edgeSet
  clear : ∀ r c v, frameInterior (path r c) v →
    ∀ u : Fin 4, v ∉ (R.circle (rowIndex a b hroom u)).cycle.vertexSet
  edge_clear : ∀ r c u : Fin 3, ∀ z : Fin 4,
    Disjoint (path r c).edgeSet (R.gridContact (rowIndex a b hroom z,chosen u)).arc.path.edgeSet
  other_v : ∀ r c u d, (r,c) ≠ (u,d) → ∀ v, frameInterior (path r c) v →
    v ∉ (path u d).vertexSet
  other_e : ∀ r c u d, (r,c) ≠ (u,d) → Disjoint (path r c).edgeSet (path u d).edgeSet

structure WorkSourceSupport {selected : Finset (Fin s)} (S : GraphCycle G)
    (H : WorkHorizontalGaps R b hroom selected)
    (V : WorkVerticalGaps R b hroom H.chosen) : Prop where
  contact_v : ∀ n, (workContact R b hroom H.chosen n).vertexSet ⊆ S.vertexSet
  contact_e : ∀ n, (workContact R b hroom H.chosen n).edgeSet ⊆ S.edgeSet
  horizontal_v : ∀ r c, S.vertexSet ∩ (H.path r c).vertexSet = {(H.path r c).start,(H.path r c).finish}
  horizontal_e : ∀ r c, S.edgeSet ∩ (H.path r c).edgeSet = ∅
  vertical_v : ∀ r c, (V.path r c).vertexSet ⊆ S.vertexSet
  vertical_e : ∀ r c, (V.path r c).edgeSet ⊆ S.edgeSet

theorem workContact_vertexSet (chosen : Fin 3 ↪ Fin s) (n : Grid43Node) :
    (workContact R b hroom chosen n).vertexSet =
      (R.circle (rowIndex a b hroom n.1)).cycle.vertexSet ∩ (R.rail (chosen n.2)).vertexSet := by
  exact (R.gridContact (rowIndex a b hroom n.1,chosen n.2)).vertices.trans (inter_comm _ _)

theorem workContact_edgeSet (chosen : Fin 3 ↪ Fin s) (n : Grid43Node) :
    (workContact R b hroom chosen n).edgeSet =
      (R.circle (rowIndex a b hroom n.1)).cycle.edgeSet ∩ (R.rail (chosen n.2)).edgeSet := by
  exact (R.gridContact (rowIndex a b hroom n.1,chosen n.2)).edges.trans (inter_comm _ _)

theorem workContact_pathImage (chosen : Fin 3 ↪ Fin s) (n : Grid43Node) :
    A.drawing.pathImage (workContact R b hroom chosen n) =
      A.drawing.cycleImage (R.circle (rowIndex a b hroom n.1)).cycle ∩ A.drawing.pathImage (R.rail (chosen n.2)) := by
  exact (R.gridContact (rowIndex a b hroom n.1,chosen n.2)).image_exact.trans (inter_comm _ _)

/-- No new geometric hypothesis: raw horizontal, vertical and exact
source support certificates assemble to every field of the old Frame. -/
theorem original_frame_from_exact_gaps {selected : Finset (Fin s)} {S : GraphCycle G}
    (H : WorkHorizontalGaps R b hroom selected)
    (V : WorkVerticalGaps R b hroom H.chosen)
    (X : WorkSourceSupport R b hroom S H V) :
    Nonempty (Frame R b hroom S selected) := by
  classical
  let p : Grid43Segment → GraphPath G
    | .horizontal r c => H.path r c
    | .vertical r c => V.path r c
  refine ⟨{
    chosen := H.chosen
    chosen_mem := H.used
    contact := workContact R b hroom H.chosen
    contact_image := workContact_pathImage R b hroom H.chosen
    contact_vertices := workContact_vertexSet R b hroom H.chosen
    contact_edges := workContact_edgeSet R b hroom H.chosen
    contact_source_vertices := X.contact_v
    contact_source_edges := X.contact_e
    segment := p
    segment_positive := ?_
    segment_start := ?_
    segment_finish := ?_
    segment_inner_avoids_contacts := ?_
    segment_inner_avoids_segments := ?_
    segment_edge_disjoint := ?_
    contact_segment_edge_disjoint := ?_
    segment_vertices_on_supply := ?_
    segment_edges_on_supply := ?_
    source_segment_vertices := ?_
    source_segment_edges := ?_ }⟩
  · rintro (⟨r,c⟩|⟨r,c⟩)
    · exact H.positive r c
    · exact V.positive r c
  · rintro (⟨r,c⟩|⟨r,c⟩)
    · exact H.start r c
    · exact V.start r c
  · rintro (⟨r,c⟩|⟨r,c⟩)
    · exact H.finish r c
    · exact V.finish r c
  · rintro (⟨r,c⟩|⟨r,c⟩) i hi hj n hn
    · exact H.clear r c _ ⟨i,hi,hj,rfl⟩ (H.chosen n.2) (H.used n.2)
        ((workContact_vertexSet R b hroom H.chosen n ▸ hn).2)
    · exact V.clear r c _ ⟨i,hi,hj,rfl⟩ n.1
        ((workContact_vertexSet R b hroom H.chosen n ▸ hn).1)
  · rintro (⟨r,c⟩|⟨r,c⟩) (⟨u,d⟩|⟨u,d⟩) hne i hi hj ht
    · exact H.other_v r c u d (fun h => hne (congrArg (fun z => Grid43Segment.horizontal z.1 z.2) h))
        _ ⟨i,hi,hj,rfl⟩ ht
    · exact H.clear r c _ ⟨i,hi,hj,rfl⟩ (H.chosen d) (H.used d) (V.vertices u d ht)
    · exact V.clear r c _ ⟨i,hi,hj,rfl⟩ u (H.vertices u d ht)
    · exact V.other_v r c u d (fun h => hne (congrArg (fun z => Grid43Segment.vertical z.1 z.2) h))
        _ ⟨i,hi,hj,rfl⟩ ht
  · rintro (⟨r,c⟩|⟨r,c⟩) (⟨u,d⟩|⟨u,d⟩) hne
    · exact H.other_e r c u d (fun h => hne (congrArg (fun z => Grid43Segment.horizontal z.1 z.2) h))
    · exact (H.edge_clear r c _ (H.used d)).mono_right (V.edges u d)
    · exact ((H.edge_clear u d _ (H.used c)).mono_right (V.edges r c)).symm
    · exact V.other_e r c u d (fun h => hne (congrArg (fun z => Grid43Segment.vertical z.1 z.2) h))
  · rintro n (⟨r,c⟩|⟨r,c⟩)
    · exact ((H.edge_clear r c _ (H.used n.2)).mono_right
        (workContact_edgeSet R b hroom H.chosen n ▸ inter_subset_right)).symm
    · exact (V.edge_clear r c n.2 n.1).symm
  · rintro (⟨r,c⟩|⟨r,c⟩)
    · exact H.vertices r c
    · exact V.vertices r c
  · rintro (⟨r,c⟩|⟨r,c⟩)
    · exact H.edges r c
    · exact V.edges r c
  · rintro (⟨r,c⟩|⟨r,c⟩)
    · exact X.horizontal_v r c
    · exact inter_eq_right.mpr (X.vertical_v r c)
  · rintro (⟨r,c⟩|⟨r,c⟩)
    · exact X.horizontal_e r c
    · exact inter_eq_right.mpr (X.vertical_e r c)

theorem original_frame_after_compiled_split
    (H : ∀ selected : Finset (Fin s), 3 ≤ selected.card →
      Nonempty (WorkHorizontalGaps R b hroom selected))
    (V : ∀ chosen : Fin 3 ↪ Fin s, Nonempty (WorkVerticalGaps R b hroom chosen))
    (X : ∀ (S : GraphCycle G) (selected : Finset (Fin s)),
      StraightInBand R b (by omega) S selected →
      ∀ (H : WorkHorizontalGaps R b hroom selected) (V : WorkVerticalGaps R b hroom H.chosen),
        WorkSourceSupport R b hroom S H V)
    (S : GraphCycle G) (selected : Finset (Fin s)) (hthree : 3 ≤ selected.card)
    (hstraight : StraightInBand R b (by omega) S selected) :
    Nonempty (Frame R b hroom S selected) := by
  obtain ⟨H⟩ := H selected hthree
  obtain ⟨V⟩ := V H.chosen
  exact original_frame_from_exact_gaps R b hroom H V (X S selected hstraight H V)

end
end Q23.Repair.CombingSwitch
#print axioms Q23.Repair.CombingSwitch.original_frame_after_compiled_split
