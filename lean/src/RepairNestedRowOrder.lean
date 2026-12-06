import RepairPathIndexOrder
import RepairDryWellWitnessRows

open Set
namespace Q23.Repair

/-- Literal endpoints and membership along the larger graph path,
with whichever orientation the smaller graph path actually takes. -/
theorem GraphPath.support_closed_interval {G : FiniteMultigraph}
    (p q : GraphPath G) (hv : q.vertexSet ⊆ p.vertexSet) (he : q.edgeSet ⊆ p.edgeSet) :
    ∃ a b : Fin (p.length+1), a.val ≤ b.val ∧ b.val - a.val = q.length ∧
      ((p.vertex a = q.start ∧ p.vertex b = q.finish) ∨
        (p.vertex a = q.finish ∧ p.vertex b = q.start)) ∧
      ∀ t : Fin (p.length+1), p.vertex t ∈ q.vertexSet ↔ a.val ≤ t.val ∧ t.val ≤ b.val := by
  obtain ⟨j,hj,hor⟩ := p.support_interval_order q hv he
  let s := j 0
  let t := j (Fin.last q.length)
  rcases hor with h|h
  · have ht : t.val = s.val + q.length := h (Fin.last q.length)
    refine ⟨s,t,by omega,by omega,Or.inl ⟨hj _,hj _⟩,?_⟩
    intro u
    constructor
    · rintro ⟨v,hv⟩
      have hEq := p.vertex_injective ((hj v).trans hv)
      have hv' : (j v).val = s.val + v.val := h v
      rw [hEq] at hv'
      have := v.isLt
      omega
    · rintro ⟨hlo,hhi⟩
      let v : Fin (q.length+1) := ⟨u.val-s.val,by omega⟩
      have heq : j v = u := Fin.ext (by
        have h' := h v
        change (j v).val = s.val+(u.val-s.val) at h'
        omega)
      exact ⟨v,(hj v).symm.trans (congrArg p.vertex heq)⟩
  · have ht : t.val + q.length = s.val := h (Fin.last q.length)
    refine ⟨t,s,by omega,by omega,Or.inr ⟨hj _,hj _⟩,?_⟩
    intro u
    constructor
    · rintro ⟨v,hv⟩
      have hEq := p.vertex_injective ((hj v).trans hv)
      have hv' : (j v).val + v.val = s.val := h v
      rw [hEq] at hv'
      have := v.isLt
      omega
    · rintro ⟨hlo,hhi⟩
      let v : Fin (q.length+1) := ⟨s.val-u.val,by omega⟩
      have heq : j v = u := Fin.ext (by
        have h' := h v
        change (j v).val+(s.val-u.val) = s.val at h'
        omega)
      exact ⟨v,(hj v).symm.trans (congrArg p.vertex heq)⟩

/-- Distinct legs have disjoint contacts on every strictly internal actual
circle: ambient-boundary endpoint sharing is irrelevant. -/
theorem DryWell.legs_no_common_circle_vertex {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) {i j : Fin W.legCount} (hij : i ≠ j) {k : Fin w} {v : G.Vertex}
    (hv : v ∈ (W.cycles.circle k).cycle.vertexSet)
    (hi : v ∈ (W.leg i).vertexSet) (hj : v ∈ (W.leg j).vertexSet) : False := by
  have hvB := ((W.cycles.circle k).mem_boundary_iff_vertex v).mpr hv
  rw [(W.cycles.circle k).disk.boundary_eq_closed_sdiff_open] at hvB
  have hin := W.cycles_strictly_inside k hvB.1
  have hbo : D.drawing.vertexPoint v ∉ D.disk.boundary := by
    rw [D.disk.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 hin
  have go (l : Fin W.legCount) (h : v ∈ (W.leg l).vertexSet) :
      D.drawing.vertexPoint v ∈ D.drawing.pathInterior (W.leg l) := by
    refine ⟨Or.inl ⟨v,h,rfl⟩,?_⟩
    rintro (he|he)
    · exact hbo ((show D.drawing.vertexPoint v = _ from he).symm ▸ W.leg_start_on_boundary l)
    · exact hbo ((mem_singleton_iff.mp he).symm ▸ W.leg_finish_on_boundary l)
  exact disjoint_left.mp (W.legs_internally_disjoint i j hij) (go i hi) (go j hj)

/-- Exactly the six ordered original contacts on one common circle.
The rows are those already proved to be the actual ordinary-side arcs. -/
theorem DryWell.nested_three_row_contact_order {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i j k : Fin W.legCount) (o : Fin w)
    (hi : (W.level i).val < o.val) (hj : (W.level j).val < o.val) (hk : (W.level k).val < o.val)
    (hij : i ≠ j) (hjk : j ≠ k)
    (hSj : W.ordinarySide j ⊆ W.ordinarySide i)
    (hSk : W.ordinarySide k ⊆ W.ordinarySide j) :
    ∃ p : GraphPath G, p.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet ∧
      D.drawing.pathImage p = (W.cycles.circle o).disk.boundary ∩ W.ordinarySide i ∧
      ∃ a b c d : Fin (p.length+1),
        0 < a.val ∧ a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧ d.val < p.length ∧
        pathCycleVertices (W.leg i) (W.cycles.circle o).cycle = {p.start,p.finish} ∧
        pathCycleVertices (W.leg j) (W.cycles.circle o).cycle = {p.vertex a,p.vertex d} ∧
        pathCycleVertices (W.leg k) (W.cycles.circle o).cycle = {p.vertex b,p.vertex c} ∧
        (∀ t : Fin (p.length+1),
          D.drawing.vertexPoint (p.vertex t) ∈ W.ordinarySide j ↔ a.val ≤ t.val ∧ t.val ≤ d.val) ∧
        (∀ t : Fin (p.length+1),
          D.drawing.vertexPoint (p.vertex t) ∈ W.ordinarySide k ↔ b.val ≤ t.val ∧ t.val ≤ c.val) := by
  obtain ⟨i₁,i₂,_,hiV,p,_,hp,_,hpi,hpE,_,_,hpI⟩ := W.circle_row_of_above_level i o hi
  obtain ⟨j₁,j₂,_,hjV,q,_,hq,_,hqj,hqE,_,_,hqI⟩ := W.circle_row_of_above_level j o hj
  obtain ⟨k₁,k₂,_,hkV,r,_,hr,_,hrk,hrE,_,_,hrI⟩ := W.circle_row_of_above_level k o hk
  have hpi' : pathCycleVertices (W.leg i) (W.cycles.circle o).cycle = {p.start,p.finish} := by
    rw [hiV]
    rcases hpi with h|h <;> simp [h.1,h.2.1,Set.pair_comm]
  have hqj' : pathCycleVertices (W.leg j) (W.cycles.circle o).cycle = {q.start,q.finish} := by
    rw [hjV]
    rcases hqj with h|h <;> simp [h.1,h.2.1,Set.pair_comm]
  have hrk' : pathCycleVertices (W.leg k) (W.cycles.circle o).cycle = {r.start,r.finish} := by
    rw [hkV]
    rcases hrk with h|h <;> simp [h.1,h.2.1,Set.pair_comm]
  have hqI' : D.drawing.pathImage q ⊆ D.drawing.pathImage p := by
    rw [← hpI,← hqI]
    exact inter_subset_inter_right _ hSj
  have hrI' : D.drawing.pathImage r ⊆ D.drawing.pathImage q := by
    rw [← hqI,← hrI]
    exact inter_subset_inter_right _ hSk
  have hc (l s : GraphPath G) (h : l.edgeSet ∪ s.edgeSet = (W.cycles.circle o).cycle.edgeSet) :
      l.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet := h ▸ subset_union_left
  have hqSupp := D.drawing.path_support_subset_of_image_subset q p
    ((hc _ _ hqE).trans (W.cycles.circle o).edges_local) hqI'
  have hrSupp := D.drawing.path_support_subset_of_image_subset r q
    ((hc _ _ hrE).trans (W.cycles.circle o).edges_local) hrI'
  obtain ⟨a,d,had,hdiff,ho,ht⟩ := p.support_closed_interval q hqSupp.1 hqSupp.2
  obtain ⟨b,c,hbc,hcdiff,hop,htr⟩ := p.support_closed_interval r
    (hrSupp.1.trans hqSupp.1) (hrSupp.2.trans hqSupp.2)
  have hJ : pathCycleVertices (W.leg j) (W.cycles.circle o).cycle = {p.vertex a,p.vertex d} := by
    rw [hqj']
    rcases ho with h|h <;> simp [h.1,h.2,Set.pair_comm]
  have hK : pathCycleVertices (W.leg k) (W.cycles.circle o).cycle = {p.vertex b,p.vertex c} := by
    rw [hrk']
    rcases hop with h|h <;> simp [h.1,h.2,Set.pair_comm]
  have atJ₀ : p.vertex a ∈ pathCycleVertices (W.leg j) (W.cycles.circle o).cycle :=
    hJ.symm ▸ Or.inl rfl
  have atJ₁ : p.vertex d ∈ pathCycleVertices (W.leg j) (W.cycles.circle o).cycle :=
    hJ.symm ▸ Or.inr rfl
  have atK₀ : p.vertex b ∈ pathCycleVertices (W.leg k) (W.cycles.circle o).cycle :=
    hK.symm ▸ Or.inl rfl
  have atK₁ : p.vertex c ∈ pathCycleVertices (W.leg k) (W.cycles.circle o).cycle :=
    hK.symm ▸ Or.inr rfl
  have hbr : p.vertex b ∈ r.vertexSet := by
    rcases hop with h|h
    · rw [h.1]; exact ⟨0,rfl⟩
    · rw [h.1]; exact ⟨Fin.last r.length,rfl⟩
  have hcr : p.vertex c ∈ r.vertexSet := by
    rcases hop with h|h
    · rw [h.2]; exact ⟨Fin.last r.length,rfl⟩
    · rw [h.2]; exact ⟨0,rfl⟩
  have ab : a.val ≤ b.val := ((ht b).mp (hrSupp.1 hbr)).1
  have cd : c.val ≤ d.val := ((ht c).mp (hrSupp.1 hcr)).2
  have adb₀ : a.val ≠ b.val := by
    intro h
    have he : a = b := Fin.ext h
    exact W.legs_no_common_circle_vertex hjk atJ₀.2 atJ₀.1 (he.symm ▸ atK₀.1)
  have adc₁ : c.val ≠ d.val := by
    intro h
    have he : c = d := Fin.ext h
    exact W.legs_no_common_circle_vertex hjk atJ₁.2 atJ₁.1 (he ▸ atK₁.1)
  have ha0 : a.val ≠ 0 := by
    intro h
    have he : a = 0 := Fin.ext h
    have hI : p.start ∈ pathCycleVertices (W.leg i) (W.cycles.circle o).cycle :=
      hpi'.symm ▸ Or.inl rfl
    exact W.legs_no_common_circle_vertex hij hI.2 hI.1 (show p.vertex 0 ∈ (W.leg j).vertexSet from he ▸ atJ₀.1)
  have hdLast : d.val ≠ p.length := by
    intro h
    have he : d = Fin.last p.length := Fin.ext h
    have hI : p.finish ∈ pathCycleVertices (W.leg i) (W.cycles.circle o).cycle :=
      hpi'.symm ▸ Or.inr rfl
    exact W.legs_no_common_circle_vertex hij hI.2 hI.1 (show p.vertex (Fin.last p.length) ∈ (W.leg j).vertexSet from he ▸ atJ₁.1)
  refine ⟨p,hc _ _ hpE,hpI.symm,a,b,c,d,by omega,by omega,by omega,by omega,?_,hpi',hJ,hK,?_,?_⟩
  · have := d.isLt; omega
  · intro t
    have hpt : D.drawing.vertexPoint (p.vertex t) ∈ D.drawing.pathImage p :=
      (D.drawing.vertex_mem_pathImage_iff p _).mpr ⟨t,rfl⟩
    have hb := (show D.drawing.vertexPoint (p.vertex t) ∈
      (W.cycles.circle o).disk.boundary ∩ W.ordinarySide i from hpI.symm ▸ hpt).1
    rw [← ht t,← D.drawing.vertex_mem_pathImage_iff q _,← hqI]
    exact ⟨fun h => ⟨hb,h⟩,And.right⟩
  · intro t
    have hpt : D.drawing.vertexPoint (p.vertex t) ∈ D.drawing.pathImage p :=
      (D.drawing.vertex_mem_pathImage_iff p _).mpr ⟨t,rfl⟩
    have hb := (show D.drawing.vertexPoint (p.vertex t) ∈
      (W.cycles.circle o).disk.boundary ∩ W.ordinarySide i from hpI.symm ▸ hpt).1
    rw [← htr t,← D.drawing.vertex_mem_pathImage_iff r _,← hrI]
    exact ⟨fun h => ⟨hb,h⟩,And.right⟩

#print axioms GraphPath.support_closed_interval
#print axioms DryWell.legs_no_common_circle_vertex
#print axioms DryWell.nested_three_row_contact_order
end Q23.Repair
