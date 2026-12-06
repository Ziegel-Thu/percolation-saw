import RepairNormalizationBoundarySides

open Set
namespace Q23.Repair

private theorem cycleEnds_mem {G : FiniteMultigraph} (c : GraphCycle G)
    (e : G.Edge) (he : e ∈ c.edgeSet) : G.src e ∈ c.vertexSet ∧ G.dst e ∈ c.vertexSet := by
  obtain ⟨i,rfl⟩ := he
  rcases c.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨i,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  · exact ⟨⟨_,h₁.symm⟩,⟨i,h₂.symm⟩⟩

/-- A locally drawn edge with endpoints off the cycle has its whole arc off
the realized boundary. -/
theorem EmbeddedJordanCycle.disjoint_edgeArc_boundary
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (e : G.Edge) (hl : e ∈ d.localEdges) (u v : G.Vertex) (he : G.Incident e u v)
    (hu : u ∉ J.cycle.vertexSet) (hv : v ∉ J.cycle.vertexSet) :
    Disjoint (Set.range (d.edgeArc e hl)) J.disk.boundary := by
  have hb (w : G.Vertex) (hin : w = u ∨ w = v) :
      d.vertexPoint w ∉ J.disk.boundary := by
    rcases hin with rfl | rfl
    · exact fun h => hu ((J.mem_boundary_iff_vertex _).mp h)
    · exact fun h => hv ((J.mem_boundary_iff_vertex _).mp h)
  let V : Set G.Vertex := {w | w = u ∨ w = v}
  have hend : G.src e ∈ V ∧ G.dst e ∈ V := by
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> exact ⟨by change _ = u ∨ _ = v; simp [h₁], by change _ = u ∨ _ = v; simp [h₂]⟩
  have hdis : Disjoint ({e} : Set G.Edge) J.cycle.edgeSet := by
    apply Set.disjoint_left.mpr
    intro f hf hfJ
    have hfe : f = e := hf
    subst f
    exact hb _ hend.1
      ((J.mem_boundary_iff_vertex _).mpr (cycleEnds_mem J.cycle e hfJ).1)
  have hinter := drawing_graphImage_inter_of_edge_disjoint d V J.cycle.vertexSet
    {e} J.cycle.edgeSet hdis (by
      intro f hf
      have hfe : f = e := hf
      subst f
      exact hend) (cycleEnds_mem J.cycle)
  show Disjoint (Set.range (d.edgeArc e hl)) J.disk.boundary
  · apply Set.disjoint_left.mpr
    intro x hx hxb
    have hxG : x ∈ d.graphImage V {e} :=
      Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨rfl,Set.mem_iUnion.mpr ⟨hl,hx⟩⟩⟩)
    rw [← J.image_eq_boundary] at hxb
    have hxI : x ∈ d.graphImage V {e} ∩ d.cycleImage J.cycle := ⟨hxG,hxb⟩
    change x ∈ d.graphImage V {e} ∩ d.graphImage J.cycle.vertexSet J.cycle.edgeSet at hxI
    rw [hinter] at hxI
    obtain ⟨w, hw, _⟩ := hxI
    exact hb w hw.1
      ((J.mem_boundary_iff_vertex _).mpr hw.2)

private theorem edgeArc_contains_endpoints
    {G : FiniteMultigraph} {d : LocalDrawing G}
    (e : G.Edge) (hl : e ∈ d.localEdges) (u v : G.Vertex) (he : G.Incident e u v) :
    d.vertexPoint u ∈ Set.range (d.edgeArc e hl) ∧
      d.vertexPoint v ∈ Set.range (d.edgeArc e hl) := by
  rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨intervalZero,(d.arc_start e hl).trans (congrArg d.vertexPoint h₁)⟩,
      ⟨intervalOne,(d.arc_end e hl).trans (congrArg d.vertexPoint h₂)⟩⟩
  · exact ⟨⟨intervalOne,(d.arc_end e hl).trans (congrArg d.vertexPoint h₂)⟩,
      ⟨intervalZero,(d.arc_start e hl).trans (congrArg d.vertexPoint h₁)⟩⟩

/-- The entire arc lies on a single side of the circle. -/
theorem EmbeddedJordanCycle.edgeArc_subset_one_side
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (e : G.Edge) (hl : e ∈ d.localEdges) (u v : G.Vertex) (he : G.Incident e u v)
    (hu : u ∉ J.cycle.vertexSet) (hv : v ∉ J.cycle.vertexSet) :
    Set.range (d.edgeArc e hl) ⊆ J.disk.openDisk ∨
      Set.range (d.edgeArc e hl) ⊆ J.disk.closedDiskᶜ := by
  classical
  have havoid := J.disjoint_edgeArc_boundary e hl u v he hu hv
  by_cases hout : ∃ p ∈ Set.range (d.edgeArc e hl), p ∉ J.disk.closedDisk
  · exact Or.inr (J.disk.connected_avoids_boundary_outside _
      (isPreconnected_range (d.arc_continuous e hl)) havoid hout)
  · left
    intro p hp
    by_contra hop
    apply Set.disjoint_left.mp havoid hp
    rw [J.disk.boundary_eq_closed_sdiff_open]
    exact ⟨by by_contra hcl; exact hout ⟨p,hp,hcl⟩, hop⟩

theorem EmbeddedJordanCycle.circle_inside_iff_across_localEdge
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (e : G.Edge) (hl : e ∈ d.localEdges) (u v : G.Vertex) (he : G.Incident e u v)
    (hu : u ∉ J.cycle.vertexSet) (hv : v ∉ J.cycle.vertexSet) :
    d.vertexPoint u ∈ J.disk.openDisk ↔ d.vertexPoint v ∈ J.disk.openDisk := by
  obtain ⟨hu',hv'⟩ := edgeArc_contains_endpoints e hl u v he
  have hnot (p : Plane) (hp : p ∉ J.disk.closedDisk) : p ∉ J.disk.openDisk := by
    rintro ⟨z,_,rfl⟩
    exact hp ⟨z,rfl⟩
  rcases J.edgeArc_subset_one_side e hl u v he hu hv with h | h
  · exact ⟨fun _ => h hv', fun _ => h hu'⟩
  · exact ⟨fun hpu => (hnot _ (h hu') hpu).elim,
           fun hpv => (hnot _ (h hv') hpv).elim⟩

/-- Any two vertices of the indicated closed index interval have the same
interior status, assuming only local edges in that interval. -/
theorem EmbeddedJordanCycle.circle_inside_iff_path_interval
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (P : GraphPath G) (a b : Fin (P.length + 1))
    (hP : ∀ k : Fin (P.length + 1), a.val ≤ k.val → k.val ≤ b.val →
      P.vertex k ∉ J.cycle.vertexSet)
    (hl : ∀ k : Fin P.length, a.val ≤ k.val → k.val < b.val →
      P.edge k ∈ d.localEdges)
    (i : Fin (P.length + 1)) (hai : a.val ≤ i.val) (hib : i.val ≤ b.val) :
    d.vertexPoint (P.vertex a) ∈ J.disk.openDisk ↔
      d.vertexPoint (P.vertex i) ∈ J.disk.openDisk := by
  have H (n : ℕ) (hn₁ : a.val ≤ n) (hn₂ : n ≤ b.val) :
      d.vertexPoint (P.vertex a) ∈ J.disk.openDisk ↔
        d.vertexPoint (P.vertex ⟨n, by omega⟩) ∈ J.disk.openDisk := by
    induction n with
    | zero =>
      have h : a = ⟨0,by omega⟩ := Fin.ext (by change a.val = 0; omega)
      conv_lhs => rw [h]
    | succ n ih =>
      by_cases hn : a.val ≤ n
      · let k : Fin P.length := ⟨n,by omega⟩
        have hkr : k.val < b.val := by change n < b.val; omega
        have hk₁ : k.castSucc.val ≤ b.val := by change n ≤ b.val; omega
        have hk₂ : a.val ≤ k.succ.val := by change a.val ≤ n + 1; omega
        exact (ih hn (by omega)).trans (J.circle_inside_iff_across_localEdge
          _ (hl k hn hkr) _ _ (P.incidence k) (hP _ hn hk₁) (hP _ hk₂ hn₂))
      · have h : a = ⟨n + 1,by omega⟩ := Fin.ext (by change a.val = n + 1; omega)
        conv_lhs => rw [h]
  exact H i.val hai hib

/-- Every point of the drawn portion, including the vertex at the left
endpoint, belongs to the same open side of the Jordan curve. -/
theorem EmbeddedJordanCycle.path_interval_one_side
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (P : GraphPath G) (a b : Fin (P.length + 1))
    (hP : ∀ k : Fin (P.length + 1), a.val ≤ k.val → k.val ≤ b.val →
      P.vertex k ∉ J.cycle.vertexSet)
    (hl : ∀ k : Fin P.length, a.val ≤ k.val → k.val < b.val →
      P.edge k ∈ d.localEdges) :
    let liesIn (S : Set Plane) :=
      (∀ i : Fin (P.length + 1), a.val ≤ i.val → i.val ≤ b.val →
        d.vertexPoint (P.vertex i) ∈ S) ∧
      (∀ (k : Fin P.length) (hak : a.val ≤ k.val) (hkb : k.val < b.val),
        Set.range (d.edgeArc (P.edge k) (hl k hak hkb)) ⊆ S)
    liesIn J.disk.openDisk ∨ liesIn J.disk.closedDiskᶜ := by
  classical
  dsimp only
  have hstatus := J.circle_inside_iff_path_interval P a b hP hl
  have hnot (p : Plane) (hp : p ∉ J.disk.closedDisk) : p ∉ J.disk.openDisk := by
    rintro ⟨z,_,rfl⟩
    exact hp ⟨z,rfl⟩
  have hsides (k : Fin P.length) (hak : a.val ≤ k.val) (hkb : k.val < b.val) :=
    J.edgeArc_subset_one_side _ (hl k hak hkb) _ _ (P.incidence k)
      (hP k.castSucc hak (by change k.val ≤ b.val; omega))
      (hP k.succ (by change a.val ≤ k.val + 1; omega) (by change k.val + 1 ≤ b.val; omega))
  by_cases ha : d.vertexPoint (P.vertex a) ∈ J.disk.openDisk
  · left
    have hv i hai hib := (hstatus i hai hib).mp ha
    refine ⟨hv,?_⟩
    intro k hak hkb
    rcases hsides k hak hkb with h | h
    · exact h
    · have hu := (edgeArc_contains_endpoints _ (hl k hak hkb) _ _ (P.incidence k)).1
      exact (hnot _ (h hu) (hv k.castSucc hak (by change k.val ≤ b.val; omega))).elim
  · right
    have hv (i : Fin (P.length + 1)) (hai : a.val ≤ i.val) (hib : i.val ≤ b.val) :
        d.vertexPoint (P.vertex i) ∉ J.disk.closedDisk := by
      intro hi
      apply hP i hai hib
      apply (J.mem_boundary_iff_vertex _).mp
      rw [J.disk.boundary_eq_closed_sdiff_open]
      exact ⟨hi,fun hp => ha ((hstatus i hai hib).mpr hp)⟩
    refine ⟨hv,?_⟩
    intro k hak hkb
    rcases hsides k hak hkb with h | h
    · have hu := (edgeArc_contains_endpoints _ (hl k hak hkb) _ _ (P.incidence k)).1
      exact (hnot _ (hv k.castSucc hak (by change k.val ≤ b.val; omega)) (h hu)).elim
    · exact h

#print axioms EmbeddedJordanCycle.path_interval_one_side
#print axioms EmbeddedJordanCycle.disjoint_edgeArc_boundary
#print axioms EmbeddedJordanCycle.edgeArc_subset_one_side
#print axioms EmbeddedJordanCycle.circle_inside_iff_across_localEdge
#print axioms EmbeddedJordanCycle.circle_inside_iff_path_interval
end Q23.Repair
