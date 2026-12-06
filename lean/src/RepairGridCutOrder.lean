import RepairGridCutData

namespace Q23.Repair

/-- Finite sorting leaf: all endpoints are on S, distinct by subdivision injectivity. -/
theorem grid43_cycle_endpoint_order {G : FiniteMultigraph} (S : GraphCycle G)
    (M : Grid43Subdivision G)
    (hVertices : S.vertexSet ∩ M.vertices = M.columnVertices) :
    Nonempty (GridSixOrder S M) := by
  classical
  have endpoint_mem (x : Grid43End) : M.endpoint x ∈ S.vertexSet := by
    have hcol : M.endpoint x ∈ M.columnVertices := by
      rcases x with ⟨c, b⟩
      cases b
      · refine ⟨0, c, ?_⟩
        change ∃ i, (M.segment (.vertical 0 c)).vertex i = M.endpoint (c, false)
        refine ⟨0, ?_⟩
        simpa [GraphPath.start, Grid43Segment.first, Grid43Subdivision.endpoint] using
          M.segment_start (.vertical 0 c)
      · refine ⟨2, c, ?_⟩
        change ∃ i, (M.segment (.vertical 2 c)).vertex i = M.endpoint (c, true)
        refine ⟨Fin.last _, ?_⟩
        simpa [GraphPath.finish, Grid43Segment.last, Grid43Subdivision.endpoint] using
          M.segment_finish (.vertical 2 c)
    exact (hVertices.symm ▸ hcol).1
  have endpoint_injective : Function.Injective M.endpoint := by
    intro ⟨c, b⟩ ⟨d, e⟩ h
    have hn : (if b then (3 : Fin 4) else 0, c) =
        (if e then (3 : Fin 4) else 0, d) := M.node_injective h
    cases b <;> cases e <;> simp_all
  have hex : ∀ x : Grid43End, ∃ i : Fin S.length, S.vertex i = M.endpoint x := by
    intro x
    exact endpoint_mem x
  choose idx hidx using hex
  have idx_injective : Function.Injective idx := by
    intro x y h
    apply endpoint_injective
    rw [← hidx x, ← hidx y, h]
  let markers : Finset (Fin S.length) := Finset.univ.image idx
  have markers_card : markers.card = 6 := by
    simp [markers, Finset.card_image_of_injective, idx_injective, Fintype.card_prod]
  let e : Grid43End ≃ markers := Equiv.ofBijective
    (fun x => ⟨idx x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩) (by
      constructor
      · intro x y h
        exact idx_injective (congrArg Subtype.val h)
      · intro y
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property
        exact ⟨x, Subtype.ext hx⟩)
  let sorted := markers.orderIsoOfFin markers_card
  refine ⟨⟨⟨fun i => sorted i, ?_⟩, sorted.toEquiv.trans e.symm, ?_⟩⟩
  · intro i j hij
    exact sorted.strictMono hij
  · intro i
    have hi : idx (e.symm (sorted i)) = (sorted i : Fin S.length) :=
      congrArg Subtype.val (e.apply_symm_apply (sorted i))
    change S.vertex (sorted i) = M.endpoint (e.symm (sorted i))
    rw [← hi]
    exact hidx _


end Q23.Repair
#print axioms Q23.Repair.grid43_cycle_endpoint_order
