import RepairDryWellGridAssembly
import RepairDryWellStripRank

open Set
namespace Q23.Repair

/-- Actual row and column paths for a single side, with each column's row
contacts controlled by full graph supports. Nothing here assumes a grid
subdivision already exists. -/
structure DryWellVerticalGridData {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j k : Fin W.legCount) (left : Bool) where
  level : Fin 4 → Fin w
  level_injective : Function.Injective level
  level_le : ∀ r, (level r).val ≤ (W.level i).val + 6
  row : ∀ r, DryWellRowHalf W i j k (level r) left
  node : Grid43Node → G.Vertex
  node_injective : Function.Injective node
  first_start : ∀ r, (row r).first.start = node (r,0)
  first_finish : ∀ r, (row r).first.finish = node (r,1)
  second_finish : ∀ r, (row r).second.finish = node (r,2)
  node_on_circle : ∀ r c, node (r,c) ∈ (W.cycles.circle (level r)).cycle.vertexSet
  column : Fin 3 → Fin 3 → GraphPath G
  column_pos : ∀ r c, 0 < (column r c).length
  column_start : ∀ r c, (column r c).start = node (r.castSucc,c)
  column_finish : ∀ r c, (column r c).finish = node (r.succ,c)
  column_edges_source : ∀ r c, (column r c).edgeSet ⊆ W.spanning.edgeSet
  column_inside : ∀ r c v, v ∈ (column r c).vertexSet → D.drawing.vertexPoint v ∈ D.disk.openDisk
  column_row_contact : ∀ r c q v, v ∈ (column r c).vertexSet →
    v ∈ (W.cycles.circle (level q)).cycle.vertexSet →
    v = node (r.castSucc,c) ∨ v = node (r.succ,c)
  column_column_contact : ∀ r c r' c', (r,c) ≠ (r',c') → ∀ v,
    v ∈ (column r c).vertexSet → v ∈ (column r' c').vertexSet →
    ∃ n, node n = v ∧ (n = (r.castSucc,c) ∨ n = (r.succ,c)) ∧
      (n = (r'.castSucc,c') ∨ n = (r'.succ,c'))
  column_edge_disjoint : ∀ r c r' c', (r,c) ≠ (r',c') →
    Disjoint (column r c).edgeSet (column r' c').edgeSet

namespace DryWellVerticalGridData

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} {W : DryWell D T w} {i j k : Fin W.legCount} {left : Bool}
    (F : DryWellVerticalGridData W i j k left)

private theorem dryWell_edge_src_mem {G : FiniteMultigraph} (J : GraphCycle G)
    (e : G.Edge) (he : e ∈ J.edgeSet) : G.src e ∈ J.vertexSet := by
  obtain ⟨k,rfl⟩ := he
  rcases J.incidence k with h | h
  · exact ⟨k,h.1.symm⟩
  · exact ⟨_,h.1.symm⟩

private theorem rows_vertex_disjoint (r q : Fin 4) (hne : r ≠ q) :
    Disjoint (W.cycles.circle (F.level r)).cycle.vertexSet
      (W.cycles.circle (F.level q)).cycle.vertexSet :=
  W.cycles.vertices_disjoint _ _ (fun h => hne (F.level_injective h))

private def horizontal (r : Fin 4) (c : Fin 2) : GraphPath G :=
  if c = 0 then (F.row r).first else (F.row r).second

private theorem horizontal_start (r : Fin 4) (c : Fin 2) :
    (F.horizontal r c).start = F.node (r,c.castSucc) := by
  fin_cases c
  · exact F.first_start r
  · exact (F.row r).joint.symm.trans (F.first_finish r)

private theorem horizontal_finish (r : Fin 4) (c : Fin 2) :
    (F.horizontal r c).finish = F.node (r,c.succ) := by
  fin_cases c
  · exact F.first_finish r
  · exact F.second_finish r

private theorem horizontal_edges (r : Fin 4) (c : Fin 2) :
    (F.horizontal r c).edgeSet ⊆ (W.cycles.circle (F.level r)).cycle.edgeSet := by
  fin_cases c
  · exact (F.row r).first_circle
  · exact (F.row r).second_circle

private theorem horizontal_vertices (r : Fin 4) (c : Fin 2) :
    (F.horizontal r c).vertexSet ⊆ (W.cycles.circle (F.level r)).cycle.vertexSet := by
  intro v hv
  by_cases he : v ∈ ({(F.row r).first.start,(F.row r).first.finish,(F.row r).second.finish} : Set G.Vertex)
  · rw [F.first_start,F.first_finish,F.second_finish] at he
    rcases he with he | he | he
    · exact he.symm ▸ F.node_on_circle r 0
    · exact he.symm ▸ F.node_on_circle r 1
    · exact (Set.mem_singleton_iff.mp he).symm ▸ F.node_on_circle r 2
  · apply ((F.row r).extra v ?_ he).1
    fin_cases c
    · exact Or.inl hv
    · exact Or.inr hv

private theorem horizontal_nodes (r : Fin 4) (c : Fin 2) (n : Grid43Node)
    (h : F.node n ∈ (F.horizontal r c).vertexSet) : n = (r,c.castSucc) ∨ n = (r,c.succ) := by
  obtain ⟨q,s⟩ := n
  have hqr : q = r := by
    by_contra hne
    exact Set.disjoint_left.mp (F.rows_vertex_disjoint q r hne) (F.node_on_circle q s)
      (F.horizontal_vertices r c h)
  subst q
  -- The third named vertex cannot lie in the other half, since the two
  -- halves meet only at their joint.
  fin_cases c <;> fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have hin : F.node (r,2) ∈ (F.row r).second.vertexSet := ⟨Fin.last _,F.second_finish r⟩
    have hs := (F.row r).meet_only_joint ⟨h,hin⟩
    have he : F.node (r,2) = F.node (r,1) := (Set.mem_singleton_iff.mp hs).trans (F.first_finish r)
    exact (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.snd (F.node_injective he))
  · exfalso
    have hin : F.node (r,0) ∈ (F.row r).first.vertexSet := ⟨0,F.first_start r⟩
    have hs := (F.row r).meet_only_joint ⟨hin,h⟩
    have he : F.node (r,0) = F.node (r,1) := (Set.mem_singleton_iff.mp hs).trans (F.first_finish r)
    exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd (F.node_injective he))
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem vertical_nodes (r c : Fin 3) (n : Grid43Node)
    (h : F.node n ∈ (F.column r c).vertexSet) :
    n = (r.castSucc,c) ∨ n = (r.succ,c) :=
  (F.column_row_contact r c n.1 _ h (F.node_on_circle n.1 n.2)).imp
    (fun h => F.node_injective h) (fun h => F.node_injective h)

def mesh : Grid43Subdivision G where
  node := F.node
  node_injective := F.node_injective
  segment
    | .horizontal r c => F.horizontal r c
    | .vertical r c => F.column r c
  segment_positive s := by
    cases s with
    | horizontal r c =>
      fin_cases c
      · exact (F.row r).first_pos
      · exact (F.row r).second_pos
    | vertical r c => exact F.column_pos r c
  segment_start s := by
    cases s with
    | horizontal r c => exact F.horizontal_start r c
    | vertical r c => exact F.column_start r c
  segment_finish s := by
    cases s with
    | horizontal r c => exact F.horizontal_finish r c
    | vertical r c => exact F.column_finish r c
  no_extra_branch s n h := by
    cases s with
    | horizontal r c => exact F.horizontal_nodes r c n h
    | vertical r c => exact F.vertical_nodes r c n h
  vertex_intersection s t hne v hs ht := by
    cases s with
    | horizontal r c =>
      cases t with
      | horizontal q z =>
        by_cases he : r = q
        · subst q
          have hcz : c ≠ z := fun h => by subst z; exact hne rfl
          fin_cases c <;> fin_cases z
          · contradiction
          · have hv := (F.row r).meet_only_joint ⟨hs,ht⟩
            exact ⟨(r,1),(F.first_finish r).symm.trans (Set.mem_singleton_iff.mp hv).symm,
              Or.inr rfl,Or.inl rfl⟩
          · have hv := (F.row r).meet_only_joint ⟨ht,hs⟩
            exact ⟨(r,1),(F.first_finish r).symm.trans (Set.mem_singleton_iff.mp hv).symm,
              Or.inl rfl,Or.inr rfl⟩
          · contradiction
        · exact (Set.disjoint_left.mp (F.rows_vertex_disjoint r q he)
            (F.horizontal_vertices r c hs) (F.horizontal_vertices q z ht)).elim
      | vertical q z =>
        rcases F.column_row_contact q z r v ht (F.horizontal_vertices r c hs) with h | h
        · exact ⟨(q.castSucc,z),h.symm,F.horizontal_nodes r c _ (h ▸ hs),Or.inl rfl⟩
        · exact ⟨(q.succ,z),h.symm,F.horizontal_nodes r c _ (h ▸ hs),Or.inr rfl⟩
    | vertical r c =>
      cases t with
      | horizontal q z =>
        rcases F.column_row_contact r c q v hs (F.horizontal_vertices q z ht) with h | h
        · exact ⟨(r.castSucc,c),h.symm,Or.inl rfl,F.horizontal_nodes q z _ (h ▸ ht)⟩
        · exact ⟨(r.succ,c),h.symm,Or.inr rfl,F.horizontal_nodes q z _ (h ▸ ht)⟩
      | vertical q z =>
        exact F.column_column_contact r c q z (fun h => hne (congrArg (fun p : Fin 3 × Fin 3 => Grid43Segment.vertical p.1 p.2) h)) v hs ht
  edge_disjoint s t hne := by
    cases s with
    | horizontal r c =>
      cases t with
      | horizontal q z =>
        by_cases he : r = q
        · subst q
          have hcz : c ≠ z := fun h => by subst z; exact hne rfl
          fin_cases c <;> fin_cases z
          · contradiction
          · exact (F.row r).edges_disjoint
          · exact (F.row r).edges_disjoint.symm
          · contradiction
        · apply Set.disjoint_left.mpr
          intro e he₁ he₂
          exact Set.disjoint_left.mp (F.rows_vertex_disjoint r q he)
            (dryWell_edge_src_mem _ e (F.horizontal_edges r c he₁))
            (dryWell_edge_src_mem _ e (F.horizontal_edges q z he₂))
      | vertical q z =>
        exact (W.circle_edges_unused (F.level r)).mono (F.horizontal_edges r c)
          (F.column_edges_source q z)
    | vertical r c =>
      cases t with
      | horizontal q z =>
        exact ((W.circle_edges_unused (F.level q)).mono (F.horizontal_edges q z)
          (F.column_edges_source r c)).symm
      | vertical q z =>
        exact F.column_edge_disjoint r c q z (fun h => hne (congrArg (fun p : Fin 3 × Fin 3 => Grid43Segment.vertical p.1 p.2) h))

include F in
/-- The exact first/second-side rerouting certificate from geometrically
aligned rows and genuine vertical supports. -/
theorem sideGrid : Nonempty (DryWellSideGrid W i j k) := by
  apply W.sideGrid_of_actual_rows i j k left F.level F.mesh F.row
  · intro r; rfl
  · intro r; rfl
  · exact F.level_le
  · rintro e ⟨r,c,h⟩
    exact F.column_edges_source r c h
  · rintro v ⟨r,c,h⟩
    exact F.column_inside r c v h

end DryWellVerticalGridData

#print axioms DryWellVerticalGridData.mesh
#print axioms DryWellVerticalGridData.sideGrid

/-- Minimal row-to-arm matching input. Each distinct leg chooses one of its
two coherent arms. The complementary contact is globally on the other side
of the chosen arm; indices are monotone one way or the other. -/
structure DryWellGridArmSeed {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j k : Fin W.legCount) (left : Bool) where
  level : Fin 4 → Fin w
  level_injective : Function.Injective level
  level_le : ∀ r, (level r).val ≤ (W.level i).val + 6
  row : ∀ r, DryWellRowHalf W i j k (level r) left
  leg : Fin 3 → Fin W.legCount
  leg_injective : Function.Injective leg
  idx : ∀ c : Fin 3, Fin 4 → Fin ((W.leg (leg c)).length+1)
  other : ∀ c : Fin 3, Fin 4 → Fin ((W.leg (leg c)).length+1)
  contact_exact : ∀ c r u, (W.leg (leg c)).vertex u ∈ (W.cycles.circle (level r)).cycle.vertexSet ↔
    u = idx c r ∨ u = other c r
  one_arm : ∀ c, (∀ r q, (idx c r).val < (other c q).val) ∨
    (∀ r q, (other c q).val < (idx c r).val)
  arm_order : ∀ c, StrictMono (idx c) ∨ StrictAnti (idx c)
  first_start : ∀ r, (row r).first.start = (W.leg (leg 0)).vertex (idx 0 r)
  first_finish : ∀ r, (row r).first.finish = (W.leg (leg 1)).vertex (idx 1 r)
  second_finish : ∀ r, (row r).second.finish = (W.leg (leg 2)).vertex (idx 2 r)

namespace DryWellGridArmSeed

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex}
  {w : ℕ} {W : DryWell D T w} {i j k : Fin W.legCount} {left : Bool}
  (F : DryWellGridArmSeed W i j k left)

def node (r : Fin 4) (c : Fin 3) : G.Vertex := (W.leg (F.leg c)).vertex (F.idx c r)

private theorem node_circle (r : Fin 4) (c : Fin 3) :
    F.node r c ∈ (W.cycles.circle (F.level r)).cycle.vertexSet :=
  (F.contact_exact c r _).mpr (Or.inl rfl)

private theorem node_inside (r : Fin 4) (c : Fin 3) :
    D.drawing.vertexPoint (F.node r c) ∈ D.disk.openDisk := by
  have h := ((W.cycles.circle (F.level r)).mem_boundary_iff_vertex _).mpr (F.node_circle r c)
  rw [(W.cycles.circle (F.level r)).disk.boundary_eq_closed_sdiff_open] at h
  exact W.cycles_strictly_inside (F.level r) h.1

private theorem vertex_inside_between_nodes (r : Fin 3) (c : Fin 3)
    (p : Fin ((W.leg (F.leg c)).length+1))
    (hp₁ : min (F.idx c r.castSucc).val (F.idx c r.succ).val ≤ p.val)
    (hp₂ : p.val ≤ max (F.idx c r.castSucc).val (F.idx c r.succ).val) :
    D.drawing.vertexPoint ((W.leg (F.leg c)).vertex p) ∈ D.disk.openDisk := by
  let Q := W.leg (F.leg c)
  have need (s : Fin ((W.leg (F.leg c)).length+1))
      (hs : D.drawing.vertexPoint (Q.vertex s) ∈ D.disk.openDisk) :
      0 < s.val ∧ s.val < Q.length := by
    have ne₀ : s ≠ 0 := by
      rintro rfl
      have h := W.leg_start_on_boundary (F.leg c)
      rw [D.disk.boundary_eq_closed_sdiff_open] at h
      exact h.2 hs
    have ne₁ : s ≠ Fin.last Q.length := by
      rintro rfl
      have h := W.leg_finish_on_boundary (F.leg c)
      rw [D.disk.boundary_eq_closed_sdiff_open] at h
      exact h.2 hs
    exact ⟨Nat.pos_of_ne_zero (fun hh => ne₀ (Fin.ext hh)),
      lt_of_le_of_ne (Nat.le_of_lt_succ s.isLt) (fun h => ne₁ (Fin.ext h))⟩
  have h₁ := need _ (F.node_inside r.castSucc c)
  have h₂ := need _ (F.node_inside r.succ c)
  apply W.leg_interior_inside (F.leg c)
  refine ⟨Or.inl ⟨_,⟨p,rfl⟩,rfl⟩,?_⟩
  rintro (h | h)
  · have he := Q.vertex_injective (D.drawing.vertex_injective (show _ = _ from h))
    have hh := congrArg Fin.val he
    change p.val = 0 at hh
    omega
  · have he := Q.vertex_injective (D.drawing.vertex_injective (Set.mem_singleton_iff.mp h))
    have hh := congrArg Fin.val he
    change p.val = Q.length at hh
    omega

private theorem distinct_legs_no_common_interior (c e : Fin 3) (hne : c ≠ e) (z : G.Vertex)
    (hzi : D.drawing.vertexPoint z ∈ D.disk.openDisk)
    (hc : z ∈ (W.leg (F.leg c)).vertexSet) (he : z ∈ (W.leg (F.leg e)).vertexSet) : False := by
  have hleg (l : Fin W.legCount) (hl : z ∈ (W.leg l).vertexSet) :
      D.drawing.vertexPoint z ∈ D.drawing.pathInterior (W.leg l) := by
    refine ⟨Or.inl ⟨z,hl,rfl⟩,?_⟩
    rintro (h | h)
    · have hh := W.leg_start_on_boundary l
      rw [D.disk.boundary_eq_closed_sdiff_open] at hh
      exact hh.2 ((show D.drawing.vertexPoint z = _ from h) ▸ hzi)
    · have hh := W.leg_finish_on_boundary l
      rw [D.disk.boundary_eq_closed_sdiff_open] at hh
      exact hh.2 ((Set.mem_singleton_iff.mp h) ▸ hzi)
  exact Set.disjoint_left.mp (W.legs_internally_disjoint _ _ (fun h => hne (F.leg_injective h)))
    (hleg _ hc) (hleg _ he)

private theorem node_inj : Function.Injective (fun n : Grid43Node => F.node n.1 n.2) := by
  rintro ⟨r,c⟩ ⟨q,e⟩ h
  change F.node r c = F.node q e at h
  have hr : r = q := by
    by_contra hne
    exact Set.disjoint_left.mp
      (W.cycles.vertices_disjoint _ _ (fun hb => hne (F.level_injective hb)))
      (F.node_circle r c) (h.symm ▸ F.node_circle q e)
  subst q
  have hc : c = e := by
    by_contra hne
    exact F.distinct_legs_no_common_interior c e hne (F.node r c) (F.node_inside r c)
      ⟨_,rfl⟩ (h.symm ▸ ⟨_,rfl⟩)
  subst e
  rfl

private theorem good_interval (r c : Fin 3) :
    ∃ P : GraphPath G, 0 < P.length ∧
      P.start = F.node r.castSucc c ∧ P.finish = F.node r.succ c ∧
      P.vertexSet = {v | ∃ u : Fin ((W.leg (F.leg c)).length+1),
        min (F.idx c r.castSucc).val (F.idx c r.succ).val ≤ u.val ∧
        u.val ≤ max (F.idx c r.castSucc).val (F.idx c r.succ).val ∧
        (W.leg (F.leg c)).vertex u = v} ∧
      P.edgeSet = {e | ∃ u : Fin (W.leg (F.leg c)).length,
        min (F.idx c r.castSucc).val (F.idx c r.succ).val ≤ u.val ∧
        u.val < max (F.idx c r.castSucc).val (F.idx c r.succ).val ∧
        (W.leg (F.leg c)).edge u = e} := by
  let Q := W.leg (F.leg c)
  have hr : r.castSucc < r.succ := by change r.val < r.val+1; omega
  rcases F.arm_order c with h | h
  · have hh : (F.idx c r.castSucc).val < (F.idx c r.succ).val := h hr
    obtain ⟨P,hp,hs,ht,hv,he⟩ := Q.interval_exact (F.idx c r.castSucc) (F.idx c r.succ) hh.le
    refine ⟨P,?_,hs,ht,?_,?_⟩
    · rw [hp]; exact Nat.sub_pos_of_lt hh
    · simpa only [Q,min_eq_left hh.le,max_eq_right hh.le] using hv
    · simpa only [Q,min_eq_left hh.le,max_eq_right hh.le] using he
  · have hh : (F.idx c r.succ).val < (F.idx c r.castSucc).val := h hr
    obtain ⟨P,hp,hs,ht,hv,he⟩ := Q.interval_exact (F.idx c r.succ) (F.idx c r.castSucc) hh.le
    obtain ⟨R,hl,hRs,hRt,hRv,hRe⟩ := graphPath_reverse_exists P
    refine ⟨R,?_,hRs.trans ht,hRt.trans hs,?_,?_⟩
    · rw [hl,hp]; exact Nat.sub_pos_of_lt hh
    · simpa only [Q,hRv,min_eq_right hh.le,max_eq_left hh.le] using hv
    · simpa only [Q,hRe,min_eq_right hh.le,max_eq_left hh.le] using he

private theorem selected_row_index (r c : Fin 3) (q : Fin 4)
    (hl : min (F.idx c r.castSucc).val (F.idx c r.succ).val ≤ (F.idx c q).val)
    (hu : (F.idx c q).val ≤ max (F.idx c r.castSucc).val (F.idx c r.succ).val) :
    q = r.castSucc ∨ q = r.succ := by
  have hr : r.castSucc < r.succ := by change r.val < r.val+1; omega
  have go (h₁ : r.castSucc ≤ q) (h₂ : q ≤ r.succ) : q = r.castSucc ∨ q = r.succ := by
    change r.val ≤ q.val at h₁
    change q.val ≤ r.val+1 at h₂
    by_cases h : q.val = r.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change q.val = r.val + 1; omega))
  rcases F.arm_order c with h | h
  · have hh : (F.idx c r.castSucc).val ≤ (F.idx c r.succ).val := (h hr).le
    rw [min_eq_left hh] at hl
    rw [max_eq_right hh] at hu
    exact go (h.le_iff_le.mp hl) (h.le_iff_le.mp hu)
  · have hh : (F.idx c r.succ).val ≤ (F.idx c r.castSucc).val := (h hr).le
    rw [min_eq_right hh] at hl
    rw [max_eq_left hh] at hu
    exact go (h.le_iff_ge.mp hu) (h.le_iff_ge.mp hl)

private theorem same_arm_strips (r q c : Fin 3) (h : r < q) :
    max (F.idx c r.castSucc).val (F.idx c r.succ).val ≤
      min (F.idx c q.castSucc).val (F.idx c q.succ).val ∨
    max (F.idx c q.castSucc).val (F.idx c q.succ).val ≤
      min (F.idx c r.castSucc).val (F.idx c r.succ).val := by
  have hrq : r.succ ≤ q.castSucc := by
    change r.val + 1 ≤ q.val
    have hh : r.val < q.val := h
    omega
  have hr : r.castSucc < r.succ := by change r.val < r.val+1; omega
  have hq : q.castSucc < q.succ := by change q.val < q.val+1; omega
  rcases F.arm_order c with hm | hm
  · have ha : (F.idx c r.castSucc).val ≤ (F.idx c r.succ).val := (hm hr).le
    have hb : (F.idx c q.castSucc).val ≤ (F.idx c q.succ).val := (hm hq).le
    exact Or.inl (by rw [max_eq_right ha,min_eq_left hb]; exact hm.monotone hrq)
  · have ha : (F.idx c r.succ).val ≤ (F.idx c r.castSucc).val := (hm hr).le
    have hb : (F.idx c q.succ).val ≤ (F.idx c q.castSucc).val := (hm hq).le
    exact Or.inr (by rw [max_eq_left hb,min_eq_right ha]; exact hm.antitone hrq)

private theorem edge_index_injective (P : GraphPath G) : Function.Injective P.edge := by
  intro a b h
  have ha := P.incidence a
  have hb := P.incidence b
  rw [← h] at hb
  rcases ha with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;> rcases hb with ⟨b₁,b₂⟩|⟨b₁,b₂⟩
  · exact Fin.ext (congrArg (fun t : Fin (P.length+1) => t.val) (P.vertex_injective (a₁.symm.trans b₁)))
  · have h₁ := congrArg Fin.val (P.vertex_injective (a₁.symm.trans b₁))
    have h₂ := congrArg Fin.val (P.vertex_injective (a₂.symm.trans b₂))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have h₁ := congrArg Fin.val (P.vertex_injective (a₁.symm.trans b₁))
    have h₂ := congrArg Fin.val (P.vertex_injective (a₂.symm.trans b₂))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · exact Fin.ext (congrArg (fun t : Fin (P.length+1) => t.val) (P.vertex_injective (a₂.symm.trans b₂)))

private theorem leg_edge_src_mem (P : GraphPath G) (e : G.Edge) (he : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases P.incidence i with h | h
  · exact ⟨i.castSucc,h.1.symm⟩
  · exact ⟨i.succ,h.1.symm⟩

include F in
/-- Once the actual row halves choose one coherent arm of each leg, all
vertical columns and their exact interactions follow automatically. -/
theorem to_vertical_data_labelled :
    ∃ A : DryWellVerticalGridData W i j k left,
      ∀ r, (A.row r).first = (F.row r).first ∧ (A.row r).second = (F.row r).second := by
  classical
  choose P hP hStart hFinish hV hE using F.good_interval
  let X (r c : Fin 3) := W.leg (F.leg c)
  have hvSup (r c : Fin 3) : (P r c).vertexSet ⊆ (X r c).vertexSet := by
    intro v hv
    rw [hV] at hv
    obtain ⟨u,_,_,hu⟩ := hv
    exact ⟨u,hu⟩
  have heSup (r c : Fin 3) : (P r c).edgeSet ⊆ (X r c).edgeSet := by
    intro e he
    rw [hE] at he
    obtain ⟨u,_,_,hu⟩ := he
    exact ⟨u,hu⟩
  have hInside (r c : Fin 3) (v : G.Vertex) (hv : v ∈ (P r c).vertexSet) :
      D.drawing.vertexPoint v ∈ D.disk.openDisk := by
    rw [hV] at hv
    obtain ⟨u,hu₁,hu₂,rfl⟩ := hv
    exact F.vertex_inside_between_nodes r c u hu₁ hu₂
  have hContact (r c : Fin 3) (q : Fin 4) (v : G.Vertex) (hv : v ∈ (P r c).vertexSet)
      (hc : v ∈ (W.cycles.circle (F.level q)).cycle.vertexSet) :
      v = F.node r.castSucc c ∨ v = F.node r.succ c := by
    rw [hV] at hv
    obtain ⟨u,hu₁,hu₂,rfl⟩ := hv
    rcases (F.contact_exact c q u).mp hc with h | h
    · subst u
      rcases F.selected_row_index r c q hu₁ hu₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · subst u
      exfalso
      rcases F.one_arm c with h | h
      · have hl := h r.castSucc q
        have hu := h r.succ q
        omega
      · have hl := h r.castSucc q
        have hu := h r.succ q
        omega
  have hs (r q c : Fin 3) (hrq : r < q) (v : G.Vertex)
      (h₁ : v ∈ (P r c).vertexSet) (h₂ : v ∈ (P q c).vertexSet) :
      v = F.node r.succ c ∧ v = F.node q.castSucc c := by
    rw [hV] at h₁ h₂
    obtain ⟨u,hu1,hu2,hu⟩ := h₁
    obtain ⟨z,hz1,hz2,hz⟩ := h₂
    obtain rfl := (X r c).vertex_injective (hu.trans hz.symm)
    have hr : r.castSucc < r.succ := by change r.val < r.val+1; omega
    have hq : q.castSucc < q.succ := by change q.val < q.val+1; omega
    have hrq' : r.succ ≤ q.castSucc := by
      have h : r.val < q.val := hrq
      change r.val+1 ≤ q.val
      omega
    rcases F.arm_order c with hm | hm
    · have ha : (F.idx c r.castSucc).val ≤ (F.idx c r.succ).val := (hm hr).le
      have hb : (F.idx c q.castSucc).val ≤ (F.idx c q.succ).val := (hm hq).le
      have hc : (F.idx c r.succ).val ≤ (F.idx c q.castSucc).val := hm.monotone hrq'
      rw [max_eq_right ha] at hu2
      rw [min_eq_left hb] at hz1
      have he : u = F.idx c r.succ := Fin.ext (by omega)
      have hf : u = F.idx c q.castSucc := Fin.ext (by omega)
      exact ⟨hu.symm.trans (congrArg (X r c).vertex he), hu.symm.trans (congrArg (X r c).vertex hf)⟩
    · have ha : (F.idx c r.succ).val ≤ (F.idx c r.castSucc).val := (hm hr).le
      have hb : (F.idx c q.succ).val ≤ (F.idx c q.castSucc).val := (hm hq).le
      have hc : (F.idx c q.castSucc).val ≤ (F.idx c r.succ).val := hm.antitone hrq'
      rw [min_eq_right ha] at hu1
      rw [max_eq_left hb] at hz2
      have he : u = F.idx c r.succ := Fin.ext (by omega)
      have hf : u = F.idx c q.castSucc := Fin.ext (by omega)
      exact ⟨hu.symm.trans (congrArg (X r c).vertex he), hu.symm.trans (congrArg (X r c).vertex hf)⟩
  refine ⟨{
    level := F.level, level_injective := F.level_injective, level_le := F.level_le, row := F.row
    node := fun n => F.node n.1 n.2, node_injective := F.node_inj
    first_start := F.first_start, first_finish := F.first_finish, second_finish := F.second_finish
    node_on_circle := F.node_circle
    column := P, column_pos := hP, column_start := hStart, column_finish := hFinish
    column_edges_source := fun r c => (heSup r c).trans (W.leg_edges_in_spanning (F.leg c))
    column_inside := hInside, column_row_contact := hContact
    column_column_contact := ?_, column_edge_disjoint := ?_ }, fun _ => ⟨rfl,rfl⟩⟩
  · intro r c q e hne v hr hq
    by_cases h : c = e
    · subst e
      have hn : r ≠ q := fun h => hne (Prod.ext h rfl)
      rcases lt_or_gt_of_ne hn with h | h
      · obtain ⟨h₁,h₂⟩ := hs r q c h v hr hq
        have he : (r.succ,c) = (q.castSucc,c) := F.node_inj (h₁.symm.trans h₂)
        exact ⟨(r.succ,c),h₁.symm,Or.inr rfl,Or.inl he⟩
      · obtain ⟨h₁,h₂⟩ := hs q r c h v hq hr
        have he : (q.succ,c) = (r.castSucc,c) := F.node_inj (h₁.symm.trans h₂)
        exact ⟨(q.succ,c),h₁.symm,Or.inl he,Or.inr rfl⟩
    · exact (F.distinct_legs_no_common_interior c e h v (hInside r c v hr)
        (hvSup r c hr) (hvSup q e hq)).elim
  · intro r c q e hne
    apply Set.disjoint_left.mpr
    intro f hr hq
    by_cases h : c = e
    · subst e
      rw [hE] at hr hq
      obtain ⟨u,hu1,hu2,hu⟩ := hr
      obtain ⟨z,hz1,hz2,hz⟩ := hq
      obtain rfl := edge_index_injective (X r c) (hu.trans hz.symm)
      have hn : r ≠ q := fun h => hne (Prod.ext h rfl)
      rcases lt_or_gt_of_ne hn with h | h
      · rcases F.same_arm_strips r q c h with hh | hh <;> omega
      · rcases F.same_arm_strips q r c h with hh | hh <;> omega
    · have hv₁ := leg_edge_src_mem (P r c) f hr
      have hv₂ := leg_edge_src_mem (P q e) f hq
      exact F.distinct_legs_no_common_interior c e h (G.src f) (hInside r c _ hv₁)
        (hvSup r c hv₁) (hvSup q e hv₂)

include F in
theorem to_vertical_data : Nonempty (DryWellVerticalGridData W i j k left) := by
  obtain ⟨A,_⟩ := F.to_vertical_data_labelled
  exact ⟨A⟩

include F in
theorem sideGrid_labelled :
    ∃ A : DryWellSideGrid W i j k,
      ∀ r, A.mesh.segment (.horizontal r 0) = (F.row r).first ∧
        A.mesh.segment (.horizontal r 1) = (F.row r).second := by
  obtain ⟨A,ha⟩ := F.to_vertical_data_labelled
  have hcol : A.mesh.columnEdges ⊆ W.spanning.edgeSet := by
    rintro e ⟨r,c,he⟩
    exact A.column_edges_source r c he
  have hin : ∀ v ∈ A.mesh.columnVertices, D.drawing.vertexPoint v ∈ D.disk.openDisk := by
    rintro v ⟨r,c,hv⟩
    exact A.column_inside r c v hv
  obtain ⟨S,hS⟩ := W.sideGrid_of_actual_rows_labelled i j k left A.level A.mesh A.row
    (fun _ => rfl) (fun _ => rfl) A.level_le hcol hin
  refine ⟨S,fun r => ?_⟩
  rw [hS]
  exact ha r

include F in
theorem sideGrid : Nonempty (DryWellSideGrid W i j k) := by
  obtain ⟨G⟩ := F.to_vertical_data
  exact G.sideGrid

end DryWellGridArmSeed
#print axioms DryWellGridArmSeed.to_vertical_data_labelled
#print axioms DryWellGridArmSeed.sideGrid_labelled
#print axioms DryWellGridArmSeed.to_vertical_data
#print axioms DryWellGridArmSeed.sideGrid
end Q23.Repair
