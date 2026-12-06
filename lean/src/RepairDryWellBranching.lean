import RepairDryWellLaminar
import RepairGridReroute

namespace Q23.Repair
open Set

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}

/-- The two immediate witnesses from the four-by-three grid argument.
The witnesses can lie on different levels and need not be seven-layer
descendants. This leaves the final synchronized propagation as a separate proof. -/
def DryWellLateralWitnesses (W : DryWell D T w) (i inner : Fin W.legCount) : Prop :=
  ∃ u v : Fin W.legCount,
    (W.level u).val ≤ (W.level i).val + 6 ∧
    (W.level v).val ≤ (W.level i).val + 6 ∧
    W.ordinarySide u ⊆ W.ordinarySide i ∧ W.ordinarySide v ⊆ W.ordinarySide i ∧
    Disjoint (interior (W.ordinarySide u)) (interior (W.ordinarySide inner)) ∧
    Disjoint (interior (W.ordinarySide v)) (interior (W.ordinarySide inner)) ∧
    Disjoint (interior (W.ordinarySide u)) (interior (W.ordinarySide v))

/-- An actual side-specific subdivided grid. Its non-column vertices
have the positions certified by the ordered circle/arm geometry, but the
structure does not assert such a vertex exists. -/
structure DryWellSideGrid (W : DryWell D T w) (i j k : Fin W.legCount) where
  mesh : Grid43Subdivision G
  column_in_source : mesh.columnEdges ⊆ W.spanning.edgeSet
  row_outside_source : ∀ r c, Disjoint (mesh.segment (.horizontal r c)).edgeSet W.spanning.edgeSet
  grid_in_disk : ∀ v ∈ mesh.vertices, D.drawing.vertexPoint v ∈ D.disk.openDisk
  extra_contact :
    ∀ v ∈ mesh.vertices, v ∉ mesh.columnVertices →
      (∃ q : Fin w, q.val ≤ (W.level i).val + 6 ∧ v ∈ (W.cycles.circle q).cycle.vertexSet) ∧
      v ∉ (W.leg i).vertexSet ∧ v ∉ (W.leg j).vertexSet ∧ v ∉ (W.leg k).vertexSet ∧
      D.drawing.vertexPoint v ∈ W.ordinarySide i ∧
      D.drawing.vertexPoint v ∉ W.ordinarySide k

private theorem grid_forbidden_mem (M : Grid43Subdivision G) : M.forbidden ∈ M.vertices := by
  refine ⟨.vertical 1 1,?_⟩
  have h := M.segment_start (.vertical 1 1)
  change (M.segment (.vertical 1 1)).start = M.forbidden at h
  exact ⟨0,h⟩

theorem DryWellSideGrid.extra_vertex_exists (hgrid : GridReroutingStatement)
    {W : DryWell D T w} {i j k : Fin W.legCount} (F : DryWellSideGrid W i j k) :
    ∃ v ∈ F.mesh.vertices, v ∉ F.mesh.columnVertices := by
  classical
  by_contra! h
  have hv : W.spanning.vertexSet ∩ F.mesh.vertices = F.mesh.columnVertices := by
    rw [W.unique_spanning.2.1,Set.univ_inter]
    exact Set.Subset.antisymm h (by rintro _ ⟨r,c,h'⟩; exact ⟨.vertical r c,h'⟩)
  have he : W.spanning.edgeSet ∩ F.mesh.edges = F.mesh.columnEdges := by
    ext e
    constructor
    · rintro ⟨hS,⟨s,hs⟩⟩
      cases s with
      | vertical r c => exact ⟨r,c,hs⟩
      | horizontal r c => exact (Set.disjoint_left.mp (F.row_outside_source r c) hs hS).elim
    · rintro ⟨r,c,h'⟩
      exact ⟨F.column_in_source ⟨r,c,h'⟩,⟨.vertical r c,h'⟩⟩
  have hT : Disjoint T F.mesh.vertices := Set.disjoint_left.mpr (fun v ht hm =>
    W.terminals_outside v ht (by
      obtain ⟨p,_,hp⟩ := F.grid_in_disk _ hm
      exact ⟨p,hp⟩))
  obtain ⟨S',ht,_,hAvoid⟩ := hgrid T W.spanning F.mesh W.unique_spanning.1 hv he hT
  have heq := W.unique_spanning.2.2 S' ht
  have hverts : W.spanning.vertexSet ⊆ S'.vertexSet := by
    rw [← heq] at he
    intro v hv'
    obtain ⟨q,rfl⟩ := hv'
    have hqe : W.spanning.edge q ∈ S'.edgeSet := heq.symm ▸ ⟨q,rfl⟩
    obtain ⟨r,hr⟩ := hqe
    rcases W.spanning.incidence q with h|h <;> rcases S'.incidence r with h'|h'
    · exact ⟨r,h'.1.symm.trans ((congrArg G.src hr).trans h.1)⟩
    · exact ⟨_,h'.1.symm.trans ((congrArg G.src hr).trans h.1)⟩
    · exact ⟨_,h'.2.symm.trans ((congrArg G.dst hr).trans h.2)⟩
    · exact ⟨r,h'.2.symm.trans ((congrArg G.dst hr).trans h.2)⟩
  exact hAvoid (hverts (W.unique_spanning.2.1.symm ▸ Set.mem_univ _))

/-- A grid extra contact supplies a whole lateral leg, whose ordinary side
is inside the first leg and whose interior is disjoint from the third. -/
theorem DryWellSideGrid.lateral_of_extra
    {W : DryWell D T w} {i j k : Fin W.legCount} (F : DryWellSideGrid W i j k)
    (hij : (W.level j).val = (W.level i).val + 1)
    (hjk : (W.level k).val = (W.level j).val + 1)
    (hsubk : W.ordinarySide k ⊂ W.ordinarySide j)
    (v : G.Vertex) (hv : v ∈ F.mesh.vertices) (hvc : v ∉ F.mesh.columnVertices) :
    ∃ u : Fin W.legCount,
      v ∈ (W.leg u).vertexSet ∧
      (W.level u).val ≤ (W.level i).val + 6 ∧ W.ordinarySide u ⊂ W.ordinarySide i ∧
      Disjoint (interior (W.ordinarySide u)) (interior (W.ordinarySide k)) := by
  obtain ⟨⟨q,hq,hvC⟩,hvi,hvj,hvk,hin,hout⟩ := F.extra_contact v hv hvc
  obtain ⟨u,hu⟩ := W.circle_vertices_covered q v hvC
  have hui : i ≠ u := fun h => hvi (h ▸ hu)
  have huj : u ≠ j := fun h => hvj (h ▸ hu)
  have huk : u ≠ k := fun h => hvk (h ▸ hu)
  let x := D.drawing.vertexPoint v
  have hxo : x ∈ D.disk.openDisk := F.grid_in_disk _ hv
  have hxU : x ∈ D.drawing.pathImage (W.leg u) := Or.inl ⟨v,hu,rfl⟩
  have miss (s : Fin W.legCount) (hus : u ≠ s) : x ∉ D.drawing.pathImage (W.leg s) := by
    intro hx
    -- Both memberships are strict leg interiors since all leg endpoints are on the boundary.
    have hends (t : Fin W.legCount) :
        x ∉ ({D.drawing.vertexPoint (W.leg t).start,D.drawing.vertexPoint (W.leg t).finish} : Set Plane) := by
      intro h
      have hb : x ∈ D.disk.boundary := by
        rcases h with h|h
        · exact h.symm ▸ W.leg_start_on_boundary t
        · exact (Set.mem_singleton_iff.mp h).symm ▸ W.leg_finish_on_boundary t
      rw [D.disk.boundary_eq_closed_sdiff_open] at hb
      exact hb.2 hxo
    exact Set.disjoint_left.mp (W.legs_internally_disjoint u s hus)
      ⟨hxU,hends _⟩ ⟨hx,hends _⟩
  have hS := W.ordinary_side_nested_of_contact i u hui ⟨x,hxU,hin,miss i hui.symm⟩
  have huq : (W.level u).val ≤ q.val := by
    by_contra! h
    have hh : v ∈ pathCycleVertices (W.leg u) (W.cycles.circle q).cycle := ⟨hu,hvC⟩
    rw [W.no_inner_contact u q h] at hh
    exact hh
  refine ⟨u,hu,huq.trans hq,hS,?_⟩
  rcases W.ordinary_side_laminar_from_components u k huk with hd|hUK|hKU
  · exact hd
  · exact (W.not_nested_of_outside_contact k u huk.symm x hxU (miss k huk) hout hUK).elim
  · have hbounds := W.strict_level_from_nested_sides i u hS
    have hbounds' := W.strict_level_from_nested_sides u k hKU
    have huj' : (W.level u).val = (W.level j).val := by omega
    obtain ⟨p,hp⟩ := W.ordinary_side_from_crosscut k
    rcases W.ordinary_side_laminar_from_components u j huj with hDis|hUj|hJu
    · exact (Set.disjoint_left.mp hDis (interior_mono hKU.le hp) (interior_mono hsubk.le hp)).elim
    · have h := W.strict_level_from_nested_sides j u hUj
      omega
    · have h := W.strict_level_from_nested_sides u j hJu
      omega

/-- Two side grids plus the real independence certificate of their extra
contacts. Pairwise independence is at the witness level, not preassigned
seventh-level offspring. -/
structure DryWellTwoSideGrids (W : DryWell D T w) (i j k : Fin W.legCount) where
  left : DryWellSideGrid W i j k
  right : DryWellSideGrid W i j k
  independent :
    ∀ v ∈ left.mesh.vertices, ∀ v' ∈ right.mesh.vertices,
      v ∉ left.mesh.columnVertices → v' ∉ right.mesh.columnVertices →
      ∀ u u', v ∈ (W.leg u).vertexSet → v' ∈ (W.leg u').vertexSet →
        Disjoint (interior (W.ordinarySide u)) (interior (W.ordinarySide u'))

#print axioms DryWellSideGrid.extra_vertex_exists
#print axioms DryWellSideGrid.lateral_of_extra
/-- Finish the synchronized seventh level by propagating each geometric
witness and the central chain separately, using truly disjoint open sides
to obtain three distinct original legs. -/
theorem DryWell.finalize_seven_layer
    (W : DryWell D T w) (i k : Fin W.legCount)
    (hk : (W.level k).val = (W.level i).val + 2)
    (hsub : W.ordinarySide k ⊆ W.ordinarySide i)
    (hroom : (W.level i).val + 7 < w)
    (hw : DryWellLateralWitnesses W i k) :
    ∃ branch : Fin 3 → Fin W.legCount, Function.Injective branch ∧
      ∀ a : Fin 3, (W.level (branch a)).val = (W.level i).val + 7 ∧
        W.ordinarySide (branch a) ⊆ W.ordinarySide i := by
  obtain ⟨u,v,hu,hv,huS,hvS,huk,hvk,huv⟩ := hw
  let n := (W.level i).val + 7
  have hnu : (W.level u).val + (n-(W.level u).val) < w := by dsimp [n]; omega
  have hnv : (W.level v).val + (n-(W.level v).val) < w := by dsimp [n]; omega
  have hnk : (W.level k).val + (n-(W.level k).val) < w := by dsimp [n]; omega
  obtain ⟨u',hu',hU⟩ := W.successor_at_level u (n-(W.level u).val) hnu
  obtain ⟨v',hv',hV⟩ := W.successor_at_level v (n-(W.level v).val) hnv
  obtain ⟨k',hk',hK⟩ := W.successor_at_level k (n-(W.level k).val) hnk
  have hUne : u' ≠ v' := by
    intro h
    subst v'
    obtain ⟨p,hp⟩ := W.ordinary_side_from_crosscut u'
    exact Set.disjoint_left.mp huv (interior_mono hU hp) (interior_mono hV hp)
  have hKne : u' ≠ k' := by
    intro h
    subst k'
    obtain ⟨p,hp⟩ := W.ordinary_side_from_crosscut u'
    exact Set.disjoint_left.mp huk (interior_mono hU hp) (interior_mono hK hp)
  have hVne : v' ≠ k' := by
    intro h
    subst k'
    obtain ⟨p,hp⟩ := W.ordinary_side_from_crosscut v'
    exact Set.disjoint_left.mp hvk (interior_mono hV hp) (interior_mono hK hp)
  let br : Fin 3 → Fin W.legCount := ![u',v',k']
  refine ⟨br,?_,?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [br,hUne,hKne,hVne,Ne.symm hUne,Ne.symm hKne,Ne.symm hVne] at hab ⊢
  · intro a
    fin_cases a
    · exact ⟨by change (W.level u').val = n; omega,hU.trans huS⟩
    · exact ⟨by change (W.level v').val = n; omega,hV.trans hvS⟩
    · exact ⟨by change (W.level k').val = n; omega,hK.trans hsub⟩

theorem DryWell.seven_layer_from_lateral
    (W : DryWell D T w)
    (hgrid : ∀ (i j k : Fin W.legCount),
      (W.level j).val = (W.level i).val + 1 →
      (W.level k).val = (W.level j).val + 1 →
      W.ordinarySide j ⊂ W.ordinarySide i →
      W.ordinarySide k ⊂ W.ordinarySide j →
      (W.level i).val + 7 < w →
      DryWellLateralWitnesses W i k) :
    ∀ i : Fin W.legCount, (W.level i).val + 7 < w →
      ∃ branch : Fin 3 → Fin W.legCount, Function.Injective branch ∧
        ∀ a : Fin 3, (W.level (branch a)).val = (W.level i).val + 7 ∧
          W.ordinarySide (branch a) ⊆ W.ordinarySide i := by
  intro i hi
  obtain ⟨j,hj,hjS⟩ := W.strict_successor i (by omega)
  obtain ⟨k,hk,hkS⟩ := W.strict_successor j (by omega)
  exact W.finalize_seven_layer i k (by omega) (hkS.le.trans hjS.le) hi
    (hgrid i j k hj hk hjS hkS hi)

#print axioms DryWell.finalize_seven_layer
#print axioms DryWell.seven_layer_from_lateral
end Q23.Repair
