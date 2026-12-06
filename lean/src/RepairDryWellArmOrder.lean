import RepairDryWellArc
import RepairRailCircleSides

namespace Q23.Repair
open Set

private theorem in_closed (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rintro x ⟨u,_,rfl⟩
  exact ⟨u,rfl⟩

private theorem not_boundary_of_open (D : JordanDisk) {x : Plane} (hx : x ∈ D.openDisk) :
    x ∉ D.boundary := by
  rw [D.boundary_eq_closed_sdiff_open]
  exact fun h => h.2 hx

private theorem not_boundary_of_exterior (D : JordanDisk) {x : Plane} (hx : x ∉ D.closedDisk) :
    x ∉ D.boundary := by
  rw [D.boundary_eq_closed_sdiff_open]
  exact fun h => hx h.1

/-- A continuous path from strict exterior to strict interior (in either
direction) meets the boundary strictly between the given parameters. -/
theorem JordanDisk.path_boundary_between (D : JordanDisk) {x y : Plane}
    (f : Path x y) (a b : UnitInterval) (hab : a ≤ b)
    (h : (f a ∉ D.closedDisk ∧ f b ∈ D.openDisk) ∨
      (f a ∈ D.openDisk ∧ f b ∉ D.closedDisk)) :
    ∃ t : UnitInterval, a < t ∧ t < b ∧ f t ∈ D.boundary := by
  let S := f '' Icc a b
  have hS : IsPreconnected S := isPreconnected_Icc.image _ f.continuous.continuousOn
  have ha : f a ∈ S := ⟨a,⟨le_rfl,hab⟩,rfl⟩
  have hb : f b ∈ S := ⟨b,⟨hab,le_rfl⟩,rfl⟩
  have hh : (S ∩ D.boundary).Nonempty := by
    by_contra! h'
    have hdis := Set.disjoint_iff_inter_eq_empty.mpr h'
    rcases h with ⟨hao,hbi⟩|⟨hai,hbo⟩
    · exact D.connected_avoids_boundary_outside S hS hdis ⟨_,ha,hao⟩ hb (in_closed D hbi)
    · exact D.connected_avoids_boundary_outside S hS hdis ⟨_,hb,hbo⟩ ha (in_closed D hai)
  obtain ⟨p,⟨t,⟨hta,htb⟩,rfl⟩,ht⟩ := hh
  refine ⟨t,lt_of_le_of_ne hta ?_,lt_of_le_of_ne htb ?_,ht⟩
  · intro he
    subst t
    rcases h with h|h
    · exact not_boundary_of_exterior D h.1 ht
    · exact not_boundary_of_open D h.1 ht
  · intro he
    subst t
    rcases h with h|h
    · exact not_boundary_of_open D h.2 ht
    · exact not_boundary_of_exterior D h.2 ht

/-- The two contact parameters and their monotonicity along the two arms of a
given proper leg, for all circles above its actual top. -/
theorem DryWell.arm_contact_parameters
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex}
    {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    ∃ f : Path (D.drawing.vertexPoint (W.leg i).start) (D.drawing.vertexPoint (W.leg i).finish),
      Function.Injective f ∧ Set.range f = D.drawing.pathImage (W.leg i) ∧
      ∃ t : UnitInterval,
        f t ∈ (W.cycles.circle (W.level i)).disk.boundary ∧
        ∃ l r : (k : Fin w) → (W.level i).val < k.val → UnitInterval,
          (∀ k hk, l k hk < t ∧ t < r k hk ∧
            ∀ s, f s ∈ (W.cycles.circle k).disk.boundary ↔ s = l k hk ∨ s = r k hk) ∧
          ∀ a b ha hb, a.val < b.val → l b hb < l a ha ∧ r a ha < r b hb := by
  classical
  let P := W.leg i
  obtain ⟨f,hf,himg⟩ := D.drawing.drawn_path_arc P (W.leg_nontrivial i) (W.leg_edges_local i)
  have htop : (pathCycleVertices P (W.cycles.circle (W.level i)).cycle).Nonempty := by
    obtain ⟨v,h⟩ := Set.ncard_eq_one.mp (W.top_contact i)
    exact ⟨v,by rw [h]; simp⟩
  obtain ⟨v,hvp,hvc⟩ := htop
  have hV : D.drawing.vertexPoint v ∈ Set.range f := himg.symm ▸ Or.inl ⟨v,hvp,rfl⟩
  obtain ⟨t,ht⟩ := hV
  have hTB : f t ∈ (W.cycles.circle (W.level i)).disk.boundary := by
    rw [← (W.cycles.circle (W.level i)).image_eq_boundary,ht]
    exact Or.inl ⟨v,hvc,rfl⟩
  have hexterior (k : Fin w) : f 0 ∉ (W.cycles.circle k).disk.closedDisk ∧
      f 1 ∉ (W.cycles.circle k).disk.closedDisk := by
    have out (x : Plane) (hx : x ∈ D.disk.boundary) : x ∉ (W.cycles.circle k).disk.closedDisk := by
      intro h
      rw [D.disk.boundary_eq_closed_sdiff_open] at hx
      exact hx.2 (W.cycles_strictly_inside k h)
    rw [f.source,f.target]
    exact ⟨out _ (W.leg_start_on_boundary i),out _ (W.leg_finish_on_boundary i)⟩
  have hTin (k : Fin w) (hk : (W.level i).val < k.val) : f t ∈ (W.cycles.circle k).disk.openDisk := by
    apply W.cycles.nesting _ _ hk
    rw [(W.cycles.circle (W.level i)).disk.boundary_eq_closed_sdiff_open] at hTB
    exact hTB.1
  have contacts (k : Fin w) (hk : (W.level i).val < k.val) :
      ∃ l r : UnitInterval, l < t ∧ t < r ∧
        ∀ s, f s ∈ (W.cycles.circle k).disk.boundary ↔ s = l ∨ s = r := by
    let C := W.cycles.circle k
    obtain ⟨l,_,hlt,hlB⟩ := C.disk.path_boundary_between f 0 t t.2.1
      (Or.inl ⟨(hexterior k).1,hTin k hk⟩)
    obtain ⟨r,htr,_,hrB⟩ := C.disk.path_boundary_between f t 1 t.2.2
      (Or.inr ⟨hTin k hk,(hexterior k).2⟩)
    have hc : (Set.range f ∩ C.disk.boundary).ncard = 2 := by
      have he : Disjoint P.edgeSet C.cycle.edgeSet :=
        (Disjoint.mono_right (W.leg_edges_in_spanning i) (W.circle_edges_unused k)).symm
      rw [himg,← C.image_eq_boundary,drawing_path_cycle_inter_of_edge_disjoint _ P C.cycle he,
        Set.ncard_image_of_injective _ D.drawing.vertex_injective]
      exact W.outer_contacts i k hk
    obtain ⟨a,b,hab,hs⟩ := Set.ncard_eq_two.mp hc
    have hl : f l ∈ ({a,b} : Set Plane) := hs ▸ ⟨⟨l,rfl⟩,hlB⟩
    have hr : f r ∈ ({a,b} : Set Plane) := hs ▸ ⟨⟨r,rfl⟩,hrB⟩
    have hne : f l ≠ f r := fun h => (ne_of_lt (hlt.trans htr)) (hf h)
    refine ⟨l,r,hlt,htr,?_⟩
    intro s
    constructor
    · intro h
      have h' : f s ∈ ({a,b} : Set Plane) := hs ▸ ⟨⟨s,rfl⟩,h⟩
      simp only [mem_insert_iff,mem_singleton_iff] at hl hr h'
      rcases hl with hL|hL <;> rcases hr with hR|hR
      · exact (hne (hL.trans hR.symm)).elim
      · exact h'.imp (fun h => hf (h.trans hL.symm)) (fun h => hf (h.trans hR.symm))
      · exact h'.symm.imp (fun h => hf (h.trans hL.symm)) (fun h => hf (h.trans hR.symm))
      · exact (hne (hL.trans hR.symm)).elim
    · rintro (rfl|rfl) <;> assumption
  choose l r hc using contacts
  refine ⟨f,hf,himg,t,hTB,l,r,hc,?_⟩
  intro a b ha hb hab
  have outside {u : UnitInterval} (hu : f u ∈ (W.cycles.circle b).disk.boundary) :
      f u ∉ (W.cycles.circle a).disk.closedDisk := by
    intro h
    rw [(W.cycles.circle b).disk.boundary_eq_closed_sdiff_open] at hu
    exact hu.2 (W.cycles.nesting a b hab h)
  have hlout := outside ((hc b hb).2.2 _ |>.mpr (Or.inl rfl))
  have hrout := outside ((hc b hb).2.2 _ |>.mpr (Or.inr rfl))
  obtain ⟨s,hbs,hst,hsa⟩ := (W.cycles.circle a).disk.path_boundary_between f (l b hb) t
    (hc b hb).1.le (Or.inl ⟨hlout,hTin a ha⟩)
  obtain ⟨u,htu,hub,hua⟩ := (W.cycles.circle a).disk.path_boundary_between f t (r b hb)
    (hc b hb).2.1.le (Or.inr ⟨hTin a ha,hrout⟩)
  have hs : s = l a ha := ((hc a ha).2.2 s |>.mp hsa).resolve_right (fun h =>
    lt_irrefl t (h ▸ hst |> (hc a ha).2.1.trans))
  have hu : u = r a ha := ((hc a ha).2.2 u |>.mp hua).resolve_left (fun h =>
    lt_irrefl t (htu.trans (h.symm ▸ (hc a ha).1)))
  exact ⟨hs ▸ hbs,hu ▸ hub⟩

#print axioms JordanDisk.path_boundary_between
#print axioms DryWell.arm_contact_parameters

/-- If local path index endpoints lie on opposite strict sides, some
strictly intervening physical vertex lies on the embedded circle. -/
theorem EmbeddedJordanCycle.path_vertex_between_sides
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (P : GraphPath G) (hl : P.edgeSet ⊆ d.localEdges)
    (a b : Fin (P.length+1)) (hab : a.val ≤ b.val)
    (h : (d.vertexPoint (P.vertex a) ∉ J.disk.closedDisk ∧
      d.vertexPoint (P.vertex b) ∈ J.disk.openDisk) ∨
      (d.vertexPoint (P.vertex a) ∈ J.disk.openDisk ∧
      d.vertexPoint (P.vertex b) ∉ J.disk.closedDisk)) :
    ∃ t : Fin (P.length+1), a.val < t.val ∧ t.val < b.val ∧ P.vertex t ∈ J.cycle.vertexSet := by
  classical
  by_contra! hn
  have hP (t : Fin (P.length+1)) (hat : a.val ≤ t.val) (htb : t.val ≤ b.val) :
      P.vertex t ∉ J.cycle.vertexSet := by
    by_cases ht : t = a
    · subst t
      intro h'
      have hb := (J.mem_boundary_iff_vertex _).mpr h'
      rcases h with ⟨ho,_⟩|⟨hi,_⟩
      · exact not_boundary_of_exterior J.disk ho hb
      · exact not_boundary_of_open J.disk hi hb
    by_cases ht' : t = b
    · subst t
      intro h'
      have hb := (J.mem_boundary_iff_vertex _).mpr h'
      rcases h with ⟨_,hi⟩|⟨_,ho⟩
      · exact not_boundary_of_open J.disk hi hb
      · exact not_boundary_of_exterior J.disk ho hb
    · exact hn t (lt_of_le_of_ne hat (fun h => ht (Fin.ext h.symm)))
        (lt_of_le_of_ne htb (fun h => ht' (Fin.ext h)))
  have hh := J.circle_inside_iff_path_interval P a b hP
    (fun j _ _ => hl ⟨j,rfl⟩) b hab le_rfl
  rcases h with ⟨ho,hi⟩|⟨hi,ho⟩
  · exact ho (in_closed J.disk (hh.mpr hi))
  · exact ho (in_closed J.disk (hh.mp hi))

/-- Exact ordering stated in physical GraphPath indices, so the two arms can
subsequently be sliced into actual original paths rather than image-only arcs. -/
theorem DryWell.arm_contact_indices
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex}
    {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    let P := W.leg i
    ∃ t : Fin (P.length+1), P.vertex t ∈ (W.cycles.circle (W.level i)).cycle.vertexSet ∧
      ∃ l r : (k : Fin w) → (W.level i).val < k.val → Fin (P.length+1),
        (∀ k hk, (l k hk).val < t.val ∧ t.val < (r k hk).val ∧
          ∀ s, P.vertex s ∈ (W.cycles.circle k).cycle.vertexSet ↔ s = l k hk ∨ s = r k hk) ∧
        ∀ a b ha hb, a.val < b.val → (l b hb).val < (l a ha).val ∧ (r a ha).val < (r b hb).val := by
  classical
  dsimp only
  let P := W.leg i
  let k0 := W.level i
  have htop : (pathCycleVertices P (W.cycles.circle k0).cycle).Nonempty := by
    obtain ⟨v,h⟩ := Set.ncard_eq_one.mp (W.top_contact i)
    exact ⟨v,by rw [h]; simp⟩
  obtain ⟨v,⟨t,rfl⟩,hvc⟩ := htop
  have hTB : D.drawing.vertexPoint (P.vertex t) ∈ (W.cycles.circle k0).disk.boundary :=
    ((W.cycles.circle k0).mem_boundary_iff_vertex _).mpr hvc
  have hout (k : Fin w) :
      D.drawing.vertexPoint (P.vertex 0) ∉ (W.cycles.circle k).disk.closedDisk ∧
      D.drawing.vertexPoint (P.vertex (Fin.last P.length)) ∉ (W.cycles.circle k).disk.closedDisk := by
    have h (x : Plane) (hx : x ∈ D.disk.boundary) :
        x ∉ (W.cycles.circle k).disk.closedDisk := by
      intro h
      exact not_boundary_of_open D.disk (W.cycles_strictly_inside _ h) hx
    exact ⟨h _ (W.leg_start_on_boundary i),h _ (W.leg_finish_on_boundary i)⟩
  have hin (k : Fin w) (hk : k0.val < k.val) :
      D.drawing.vertexPoint (P.vertex t) ∈ (W.cycles.circle k).disk.openDisk := by
    rw [(W.cycles.circle k0).disk.boundary_eq_closed_sdiff_open] at hTB
    exact W.cycles.nesting _ _ hk hTB.1
  have contacts (k : Fin w) (hk : k0.val < k.val) :
      ∃ l r : Fin (P.length+1), l.val < t.val ∧ t.val < r.val ∧
        ∀ s, P.vertex s ∈ (W.cycles.circle k).cycle.vertexSet ↔ s = l ∨ s = r := by
    let C := W.cycles.circle k
    obtain ⟨l,_,hlt,hlc⟩ := C.path_vertex_between_sides P (W.leg_edges_local i) 0 t
      (Nat.zero_le _) (Or.inl ⟨(hout k).1,hin k hk⟩)
    obtain ⟨r,htr,_,hrc⟩ := C.path_vertex_between_sides P (W.leg_edges_local i) t (Fin.last P.length)
      (Nat.le_of_lt_succ t.isLt) (Or.inr ⟨hin k hk,(hout k).2⟩)
    have hc := W.outer_contacts i k hk
    obtain ⟨a,b,hab,hS⟩ := Set.ncard_eq_two.mp hc
    have hl : P.vertex l ∈ ({a,b} : Set G.Vertex) := hS ▸ ⟨⟨l,rfl⟩,hlc⟩
    have hr : P.vertex r ∈ ({a,b} : Set G.Vertex) := hS ▸ ⟨⟨r,rfl⟩,hrc⟩
    have hne : P.vertex l ≠ P.vertex r := fun h =>
      (Nat.ne_of_lt (hlt.trans htr)) (congrArg Fin.val (P.vertex_injective h))
    refine ⟨l,r,hlt,htr,?_⟩
    intro s
    constructor
    · intro h
      have h' : P.vertex s ∈ ({a,b} : Set G.Vertex) := hS ▸ ⟨⟨s,rfl⟩,h⟩
      simp only [mem_insert_iff,mem_singleton_iff] at hl hr h'
      rcases hl with hL|hL <;> rcases hr with hR|hR
      · exact (hne (hL.trans hR.symm)).elim
      · exact h'.imp (fun h => P.vertex_injective (h.trans hL.symm))
          (fun h => P.vertex_injective (h.trans hR.symm))
      · exact h'.symm.imp (fun h => P.vertex_injective (h.trans hL.symm))
          (fun h => P.vertex_injective (h.trans hR.symm))
      · exact (hne (hL.trans hR.symm)).elim
    · rintro (rfl|rfl) <;> assumption
  choose l r hc using contacts
  refine ⟨t,hvc,l,r,hc,?_⟩
  intro a b ha hb hab
  have outside {u : Fin (P.length+1)} (hu : P.vertex u ∈ (W.cycles.circle b).cycle.vertexSet) :
      D.drawing.vertexPoint (P.vertex u) ∉ (W.cycles.circle a).disk.closedDisk := by
    intro h
    have hb' := ((W.cycles.circle b).mem_boundary_iff_vertex _).mpr hu
    exact not_boundary_of_open _ (W.cycles.nesting a b hab h) hb'
  have hlout := outside ((hc b hb).2.2 _ |>.mpr (Or.inl rfl))
  have hrout := outside ((hc b hb).2.2 _ |>.mpr (Or.inr rfl))
  obtain ⟨s,hbs,hst,hsa⟩ := (W.cycles.circle a).path_vertex_between_sides P (W.leg_edges_local i)
    (l b hb) t (hc b hb).1.le (Or.inl ⟨hlout,hin a ha⟩)
  obtain ⟨u,htu,hub,hua⟩ := (W.cycles.circle a).path_vertex_between_sides P (W.leg_edges_local i)
    t (r b hb) (hc b hb).2.1.le (Or.inr ⟨hin a ha,hrout⟩)
  have hs : s = l a ha := ((hc a ha).2.2 s |>.mp hsa).resolve_right (fun h => by
    rw [h] at hst
    exact (Nat.not_lt_of_ge (hc a ha).2.1.le) hst)
  have hu : u = r a ha := ((hc a ha).2.2 u |>.mp hua).resolve_left (fun h => by
    rw [h] at htu
    exact (Nat.not_lt_of_ge (hc a ha).1.le) htu)
  exact ⟨hs ▸ hbs,hu ▸ hub⟩

#print axioms EmbeddedJordanCycle.path_vertex_between_sides
#print axioms DryWell.arm_contact_indices

/-- Actual subpath complementary to the existing inverse interval lemma:
construct a simple path between prescribed ordered indices, with exact
original support including every edge and both endpoints. -/
theorem GraphPath.interval_aligned {G : FiniteMultigraph} (P : GraphPath G)
    (a b : Fin (P.length+1)) (hab : a.val ≤ b.val) :
    ∃ Q : GraphPath G, Q.length = b.val-a.val ∧
      Q.start = P.vertex a ∧ Q.finish = P.vertex b ∧
      Q.vertexSet = {v | ∃ i : Fin (P.length+1), a.val ≤ i.val ∧ i.val ≤ b.val ∧ P.vertex i = v} ∧
      Q.edgeSet = {e | ∃ i : Fin P.length, a.val ≤ i.val ∧ i.val < b.val ∧ P.edge i = e} ∧
      (∀ k : Fin (Q.length+1), ∃ t : Fin (P.length+1),
        t.val = a.val + k.val ∧ Q.vertex k = P.vertex t) := by
  let n := b.val-a.val
  let vi : Fin (n+1) → Fin (P.length+1) := fun i =>
    ⟨a.val+i.val,by have := i.isLt; have := b.isLt; dsimp [n] at *; omega⟩
  let ei : Fin n → Fin P.length := fun i =>
    ⟨a.val+i.val,by have := i.isLt; have := b.isLt; dsimp [n] at *; omega⟩
  have hvi : Function.Injective vi := by
    intro i j h
    exact Fin.ext (by
      have hh := congrArg (fun t : Fin (P.length+1) => t.val) h
      dsimp [vi] at hh
      omega)
  have hinc (i : Fin n) :
      G.Incident (P.edge (ei i)) (P.vertex (vi i.castSucc)) (P.vertex (vi i.succ)) := by
    have h₀ : vi i.castSucc = (ei i).castSucc := Fin.ext rfl
    have h₁ : vi i.succ = (ei i).succ := Fin.ext (by simp [vi,ei]; omega)
    rw [h₀,h₁]
    exact P.incidence (ei i)
  let Q : GraphPath G := ⟨n,P.vertex ∘ vi,P.edge ∘ ei,P.vertex_injective.comp hvi,hinc⟩
  refine ⟨Q,rfl,?_,?_,?_,?_,fun k => ⟨vi k,rfl,rfl⟩⟩
  · change P.vertex (vi 0) = P.vertex a
    congr 1
  · change P.vertex (vi (Fin.last n)) = P.vertex b
    congr 1
    exact Fin.ext (by simp [vi,n]; omega)
  · ext v
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨vi i, ?_,?_,rfl⟩
      · change a.val ≤ a.val+i.val
        omega
      · change a.val+i.val ≤ b.val
        have h := i.isLt
        change i.val < n+1 at h; dsimp [n] at h
        omega
    · rintro ⟨i,hai,hib,rfl⟩
      let k : Fin (n+1) := ⟨i.val-a.val,by dsimp [n]; omega⟩
      have h : vi k = i := Fin.ext (by simp [vi,k]; omega)
      exact ⟨k,congrArg P.vertex h⟩
  · ext e
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨ei i, ?_,?_,rfl⟩
      · change a.val ≤ a.val+i.val
        omega
      · change a.val+i.val < b.val
        have h := i.isLt
        change i.val < n at h; dsimp [n] at h
        omega
    · rintro ⟨i,hai,hib,rfl⟩
      let k : Fin n := ⟨i.val-a.val,by dsimp [n]; omega⟩
      have h : ei k = i := Fin.ext (by simp [ei,k]; omega)
      exact ⟨k,congrArg P.edge h⟩

theorem GraphPath.interval_exact {G : FiniteMultigraph} (P : GraphPath G)
    (a b : Fin (P.length+1)) (hab : a.val ≤ b.val) :
    ∃ Q : GraphPath G, Q.length = b.val-a.val ∧
      Q.start = P.vertex a ∧ Q.finish = P.vertex b ∧
      Q.vertexSet = {v | ∃ i : Fin (P.length+1), a.val ≤ i.val ∧ i.val ≤ b.val ∧ P.vertex i = v} ∧
      Q.edgeSet = {e | ∃ i : Fin P.length, a.val ≤ i.val ∧ i.val < b.val ∧ P.edge i = e} := by
  obtain ⟨Q,hL,hS,hF,hV,hE,_⟩ := P.interval_aligned a b hab
  exact ⟨Q,hL,hS,hF,hV,hE⟩

#print axioms GraphPath.interval_exact
end Q23.Repair
