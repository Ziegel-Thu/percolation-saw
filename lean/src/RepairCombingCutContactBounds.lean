import RepairCombingCutDecomposition
import RepairRailCircleSides
import RepairGridCutSubcycle

open Set
namespace Q23.Repair

/-- A physically drawn excursion that starts and ends outside the extracted
circle, but visits its strict interior, encounters the circle on each side
of that visit. This uses only local edges of the excursion; the remainder
of its source cycle may pass through either exterior component abstractly. -/
theorem EmbeddedJordanCycle.two_contacts_of_local_excursion
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (P : GraphPath G) (hlocal : P.edgeSet ⊆ d.localEdges)
    (k : Fin (P.length+1)) (hk : d.vertexPoint (P.vertex k) ∈ J.disk.openDisk)
    (hstart : d.vertexPoint P.start ∉ J.disk.closedDisk)
    (hfinish : d.vertexPoint P.finish ∉ J.disk.closedDisk) :
    ∃ i j : Fin (P.length+1), i.val < k.val ∧ k.val < j.val ∧
      P.vertex i ∈ J.cycle.vertexSet ∧ P.vertex j ∈ J.cycle.vertexSet := by
  have hn : P.vertex k ∉ J.cycle.vertexSet := by
    intro h
    have hb := (J.mem_boundary_iff_vertex _).mpr h
    rw [J.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hk
  have hleft : ∃ i : Fin (P.length+1), i.val < k.val ∧ P.vertex i ∈ J.cycle.vertexSet := by
    by_contra! h
    have ha (i : Fin (P.length+1)) (_ : (0 : Fin (P.length+1)).val ≤ i.val)
        (hi : i.val ≤ k.val) : P.vertex i ∉ J.cycle.vertexSet := by
      rcases lt_or_eq_of_le hi with hi | hi
      · exact h i hi
      · exact (Fin.ext hi).symm ▸ hn
    have hstat := J.circle_inside_iff_path_interval P 0 k ha
      (fun i _ _ => hlocal ⟨i,rfl⟩) k (Nat.zero_le _) le_rfl
    exact hstart (combing_openDisk_subset_closedDisk _ (hstat.mpr hk))
  have hright : ∃ j : Fin (P.length+1), k.val < j.val ∧ P.vertex j ∈ J.cycle.vertexSet := by
    by_contra! h
    have ha (j : Fin (P.length+1)) (hj : k.val ≤ j.val)
        (_ : j.val ≤ (Fin.last P.length).val) : P.vertex j ∉ J.cycle.vertexSet := by
      rcases lt_or_eq_of_le hj with hj | hj
      · exact h j hj
      · exact (Fin.ext hj) ▸ hn
    have hk' : k.val ≤ (Fin.last P.length).val := by have := k.isLt; exact Nat.le_of_lt_succ this
    have hstat := J.circle_inside_iff_path_interval P k (Fin.last P.length) ha
      (fun i _ _ => hlocal ⟨i,rfl⟩) (Fin.last P.length) hk' le_rfl
    exact hfinish (combing_openDisk_subset_closedDisk _ (hstat.mp hk))
  obtain ⟨i,hi,hiC⟩ := hleft
  obtain ⟨j,hj,hjC⟩ := hright
  exact ⟨i,j,hi,hj,hiC,hjC⟩

/-- An original subpath contained in a simple source cycle uses *both* source
edge incidences at every internal vertex. This includes the two-edge
parallel-edge case, without confusing the two physical edge IDs. -/
theorem GraphPath.consumes_cycle_incidence_at_inner_vertex
    {G : FiniteMultigraph} (P : GraphPath G) (S : GraphCycle G)
    (hV : P.vertexSet ⊆ S.vertexSet) (hE : P.edgeSet ⊆ S.edgeSet)
    {v : G.Vertex} (hv : v ∈ P.vertexSet \ {P.start,P.finish})
    (e : G.Edge) (he : e ∈ S.edgeSet) (hi : G.IncidentAt e v) : e ∈ P.edgeSet := by
  obtain ⟨j,hj⟩ := hv.1
  have hj0 : j.val ≠ 0 := by
    intro hh
    exact hv.2 (Or.inl (hj.symm.trans (congrArg P.vertex (Fin.ext hh))))
  have hjl : j.val ≠ P.length := by
    intro hh
    exact hv.2 (Or.inr (hj.symm.trans (congrArg P.vertex (Fin.ext hh))))
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
  have hjlt : j.val < P.length := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjl
  let p : Fin P.length := ⟨j.val-1,by omega⟩
  let q : Fin P.length := ⟨j.val,hjlt⟩
  have hp : p.succ = j := Fin.ext (by change j.val-1+1=j.val; omega)
  have hq : q.castSucc = j := Fin.ext rfl
  have hincp : G.IncidentAt (P.edge p) v := by
    have hh := P.incidence p
    rw [hp,hj] at hh
    exact hh.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  have hincq : G.IncidentAt (P.edge q) v := by
    have hh := P.incidence q
    rw [hq,hj] at hh
    exact hh.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hne : P.edge p ≠ P.edge q := by
    intro h
    have ha := P.incidence p
    have hb := P.incidence q
    rw [hp] at ha
    rw [hq,← h] at hb
    have hIR : j ≠ q.succ := by
      intro hh
      have hh' := congrArg Fin.val hh
      change j.val = j.val+1 at hh'
      omega
    have hLR : p.castSucc ≠ q.succ := by
      intro hh
      have hh' := congrArg Fin.val hh
      change j.val-1 = j.val+1 at hh'
      omega
    rcases ha with ⟨ha₁,ha₂⟩ | ⟨ha₁,ha₂⟩ <;>
      rcases hb with ⟨hb₁,hb₂⟩ | ⟨hb₁,hb₂⟩
    · exact hIR (P.vertex_injective (ha₂.symm.trans hb₂))
    · exact hLR (P.vertex_injective (ha₁.symm.trans hb₁))
    · exact hLR (P.vertex_injective (ha₂.symm.trans hb₂))
    · exact hIR (P.vertex_injective (ha₁.symm.trans hb₁))
  obtain ⟨i,rfl⟩ := hV hv.1
  have h₁ := graphCycle_incident_edge_is_prev_or_next S i (P.edge p) (hE ⟨p,rfl⟩) hincp
  have h₂ := graphCycle_incident_edge_is_prev_or_next S i (P.edge q) (hE ⟨q,rfl⟩) hincq
  have h₃ := graphCycle_incident_edge_is_prev_or_next S i e he hi
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (hne (h₁.trans h₂.symm)).elim
  · exact h₃.elim (fun h => ⟨p,h₁.trans h.symm⟩) (fun h => ⟨q,h₂.trans h.symm⟩)
  · exact h₃.elim (fun h => ⟨q,h₂.trans h.symm⟩) (fun h => ⟨p,h₁.trans h.symm⟩)
  · exact (hne (h₁.trans h₂.symm)).elim

#print axioms EmbeddedJordanCycle.two_contacts_of_local_excursion
#print axioms GraphPath.consumes_cycle_incidence_at_inner_vertex

private theorem combingCut_cycle_ends' {G : FiniteMultigraph} (c : GraphCycle G)
    (e : G.Edge) (he : e ∈ c.edgeSet) : G.src e ∈ c.vertexSet ∧ G.dst e ∈ c.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases c.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩

/-- In the no-contact branch, an original terminal cycle cannot enter the
open work annulus. Edges not locally drawn are allowed outside it. -/
theorem annular_cycle_avoids_work_of_no_boundary_contact
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a)
    (S : GraphCycle G) (t : G.Vertex) (ht : t ∈ S.vertexSet)
    (htout : A.drawing.vertexPoint t ∉ A.closedRegion)
    (hO : Disjoint S.vertexSet
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hI : Disjoint S.vertexSet
      (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).cycle.vertexSet) :
    Disjoint (A.drawing.cycleImage S) (R.toWeakRailedAnnulus.trimOpen 1 hw) := by
  let i := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let j := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
  let I := R.circle j
  let O := R.circle i
  let W := R.toWeakRailedAnnulus.trimOpen 1 hw
  let first : Fin a := ⟨0,by omega⟩
  let last : Fin a := ⟨a-1,by omega⟩
  have hfo : first.val < i.val := by dsimp [first,i,WeakRailedAnnulus.trimOuterIndex]; omega
  have hjl : j.val < last.val := by dsimp [last,j,WeakRailedAnnulus.trimInnerIndex]; omega
  have hout : O.disk.openDisk ⊆ A.outer.openDisk := by
    apply JordanDisk.openDisk_subset_of_closedDisk_subset
    change (R.circle i).disk.closedDisk ⊆ A.outer.closedDisk
    rw [← R.outer_boundary first rfl]
    exact (R.nested first i hfo).trans (combing_openDisk_subset_closedDisk _)
  have hin : A.inner.closedDisk ⊆ I.disk.closedDisk := by
    change A.inner.closedDisk ⊆ (R.circle j).disk.closedDisk
    rw [← R.inner_boundary last (by dsimp [last]; omega)]
    exact (R.nested j last hjl).trans (combing_openDisk_subset_closedDisk _)
  have hWA : W ⊆ A.openRegion :=
    fun _ hz => ⟨hout hz.1,fun hh => hz.2 (hin hh)⟩
  have hWcl : W ⊆ A.closedRegion := fun x h =>
    ⟨combing_openDisk_subset_closedDisk _ (hWA h).1,
      fun hh => (hWA h).2 (combing_openDisk_subset_closedDisk _ hh)⟩
  have hall (e : G.Edge) (he : e ∈ S.edgeSet) (hl : e ∈ A.drawing.localEdges)
      (z : Plane) (hz : z ∈ range (A.drawing.edgeArc e hl)) (h : z ∈ W) :
      range (A.drawing.edgeArc e hl) ⊆ W := by
    have ⟨hs,ht'⟩ := combingCut_cycle_ends' S e he
    have hinc : G.Incident e (G.src e) (G.dst e) := Or.inl ⟨rfl,rfl⟩
    have ho := O.edgeArc_subset_one_side e hl (G.src e) (G.dst e) hinc
      (fun hx => Set.disjoint_left.mp hO hs hx) (fun hx => Set.disjoint_left.mp hO ht' hx)
    have hj := I.edgeArc_subset_one_side e hl (G.src e) (G.dst e) hinc
      (fun hx => Set.disjoint_left.mp hI hs hx) (fun hx => Set.disjoint_left.mp hI ht' hx)
    have hO' := ho.resolve_right (fun h' => h' hz (combing_openDisk_subset_closedDisk _ h.1))
    have hI' := hj.resolve_left (fun h' => h.2 (combing_openDisk_subset_closedDisk _ (h' hz)))
    exact fun _ hx => ⟨hO' hx,hI' hx⟩
  have hvno (v : G.Vertex) (hv : v ∈ S.vertexSet) : A.drawing.vertexPoint v ∉ W := by
    intro hvW
    by_cases he : v = t
    · exact htout (hWcl (he ▸ hvW))
    obtain ⟨u,rfl⟩ := hv
    obtain ⟨x,hx⟩ := ht
    have hux : u ≠ x := fun h => he ((congrArg S.vertex h).trans hx)
    obtain ⟨P,_,_,hPs,hPf,_,hPe⟩ := graphCycle_forward_arc S u x hux
    have hP (k : Fin (P.length+1)) : A.drawing.vertexPoint (P.vertex k) ∈ W := by
      induction k using Fin.induction with
      | zero =>
        change A.drawing.vertexPoint P.start ∈ W
        rwa [hPs]
      | succ k ih =>
        have hi := P.incidence k
        have hi' : G.IncidentAt (P.edge k) (P.vertex k.castSucc) :=
          hi.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
        have hl := A.interior_complete _ (hWA ih) _ hi'
        obtain ⟨hstart,hfinish⟩ := A.drawing.incident_ends_in_edge_range hl hi
        have hE : P.edge k ∈ S.edgeSet := by
          have hh : P.edge k ∈ P.edgeSet := ⟨k,rfl⟩
          rw [hPe] at hh
          obtain ⟨l,he',_⟩ := hh
          exact ⟨l,he'.symm⟩
        exact hall _ hE hl _ hstart ih hfinish
    have hh := hP (Fin.last P.length)
    change A.drawing.vertexPoint P.finish ∈ W at hh
    rw [hPf,hx] at hh
    exact htout (hWcl hh)
  apply Set.disjoint_left.mpr
  intro z hz hW
  rcases hz with ⟨v,hv,rfl⟩ | h
  · exact hvno v hv hW
  · obtain ⟨e,h⟩ := mem_iUnion.mp h
    obtain ⟨he,h⟩ := mem_iUnion.mp h
    obtain ⟨hl,hin'⟩ := mem_iUnion.mp h
    apply hvno (G.src e) (combingCut_cycle_ends' S e he).1
    exact hall e he hl z hin' hW ⟨intervalZero,A.drawing.arc_start e hl⟩

/-- The zero-contact branch of Step 1 returns a genuine zero-river cut, with
the whole original cycle retained. The clipped CLOSED band is tested. -/
theorem annular_zero_river_cut_of_no_work_boundary_contact
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    (R : RailedAnnulus A a s) (hw : 4 ≤ a)
    (S : GraphCycle G) (T : Set G.Vertex) (hT : T.Nonempty)
    (hS : TerminalCycle G T S)
    (hTout : ∀ t ∈ T, A.drawing.vertexPoint t ∉ A.closedRegion)
    (hO : Disjoint S.vertexSet
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)).cycle.vertexSet)
    (hI : Disjoint S.vertexSet
      (R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)).cycle.vertexSet)
    (b : ℕ) (hb : 1 < b) (hfit : 2*b+2 ≤ a) :
    ∃ cut : AnnularRiverCut R S b hfit, cut.count = 0 ∧
      T ⊆ riverRetainedVertices S cut.river := by
  obtain ⟨t,ht⟩ := hT
  have hdis := annular_cycle_avoids_work_of_no_boundary_contact R hw S t (hS ht) (hTout t ht) hO hI
  have htrim : R.toWeakRailedAnnulus.trimClosed b hfit ⊆
      R.toWeakRailedAnnulus.trimOpen 1 hw := by
    let i := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
    let j := R.toWeakRailedAnnulus.trimInnerIndex 1 hw
    let i' := R.toWeakRailedAnnulus.trimOuterIndex b hfit
    let j' := R.toWeakRailedAnnulus.trimInnerIndex b hfit
    have h₁ : i.val < i'.val := by dsimp [i,i',WeakRailedAnnulus.trimOuterIndex]; omega
    have h₂ : j'.val < j.val := by dsimp [j,j',WeakRailedAnnulus.trimInnerIndex]; omega
    exact fun _ hx => ⟨R.nested i i' h₁ hx.1,fun h => hx.2 (R.nested j' j h₂ h)⟩
  let river : Fin 0 → GraphPath G := fun i => Fin.elim0 i
  let P : AnnularOriginalRivers R S := {
    work_fit := hw
    count := 0
    river := river
    positive := fun i => Fin.elim0 i
    vertices_in_source := fun i => Fin.elim0 i
    edges_in_source := fun i => Fin.elim0 i
    local_edges := fun i => Fin.elim0 i
    outer_end := fun i => Fin.elim0 i
    inner_end := fun i => Fin.elim0 i
    interior := fun i => Fin.elim0 i
    disjoint := fun i => Fin.elim0 i
    incident_consumed := fun i => Fin.elim0 i }
  have hcover : A.drawing.cycleImage S ∩ R.toWeakRailedAnnulus.trimClosed b hfit ⊆
      ⋃ i, A.drawing.pathInterior (P.river i) := fun _ h =>
    (Set.disjoint_left.mp hdis h.1 (htrim h.2)).elim
  exact P.assemble hfit T hS hTout hcover

#print axioms annular_cycle_avoids_work_of_no_boundary_contact
#print axioms annular_zero_river_cut_of_no_work_boundary_contact
end Q23.Repair
