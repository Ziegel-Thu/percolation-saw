import RepairCombingFrameContractRuns

open Set
namespace Q23.Repair.CombingSwitch

variable {G : FiniteMultigraph}

private def framePointPath (v : G.Vertex) : GraphPath G where
  length := 0
  vertex _ := v
  edge := Fin.elim0
  vertex_injective := by
    intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  incidence := fun i => i.elim0

private theorem framePointPath_vertices (v : G.Vertex) : (framePointPath v).vertexSet = {v} := by
  ext w
  constructor
  · rintro ⟨i,h⟩
    exact Set.mem_singleton_iff.mpr h.symm
  · intro h
    exact ⟨⟨0, Nat.zero_lt_one⟩, (Set.mem_singleton_iff.mp h).symm⟩

private def frameEdgePath (e : G.Edge) (hn : G.src e ≠ G.dst e) : GraphPath G where
  length := 1
  vertex i := if i.val = 0 then G.src e else G.dst e
  edge _ := e
  vertex_injective := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    by_cases h₀ : i.val = 0 <;> by_cases h₁ : j.val = 0 <;>
      simp only [h₀,h₁,if_true,if_false] at he
    · apply Fin.ext; omega
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · apply Fin.ext; omega
  incidence := by
    intro i
    exact Or.inl ⟨by simp,by simp⟩

private theorem frameEdgePath_vertices (e : G.Edge) (hn : G.src e ≠ G.dst e) :
    (frameEdgePath e hn).vertexSet = {G.src e, G.dst e} := by
  ext v
  have hmem : v ∈ ({(show G.Vertex from G.src e), (show G.Vertex from G.dst e)} : Set G.Vertex) ↔
      v = G.src e ∨ v = G.dst e :=
    Set.mem_insert_iff.trans (or_congr Iff.rfl Set.mem_singleton_iff)
  apply Iff.trans _ hmem.symm
  constructor
  · rintro ⟨i,rfl⟩
    change (if i.val = 0 then G.src e else G.dst e) = G.src e ∨
      (if i.val = 0 then G.src e else G.dst e) = G.dst e
    split <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩,rfl⟩
    · exact ⟨⟨1, Nat.lt_succ_self 1⟩,rfl⟩

private theorem frameEdgePath_edges (e : G.Edge) (hn : G.src e ≠ G.dst e) :
    (frameEdgePath e hn).edgeSet = {e} := by
  ext f
  constructor
  · rintro ⟨i,h⟩
    exact Set.mem_singleton_iff.mpr h.symm
  · intro h
    exact ⟨⟨0, Nat.zero_lt_one⟩, (Set.mem_singleton_iff.mp h).symm⟩

private theorem frame_cycle_edge_support (C : GraphCycle G) {e : G.Edge} (he : e ∈ C.edgeSet) :
    G.src e ∈ C.vertexSet ∧ G.dst e ∈ C.vertexSet ∧ G.src e ≠ G.dst e := by
  obtain ⟨i,rfl⟩ := he
  let j := cycleNext C.length (by have := C.length_ge_two; omega) i
  have hij : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    change i.val = (i.val+1) % C.length at hh
    have hi := i.isLt
    have h₂ := C.length_ge_two
    by_cases hlt : i.val + 1 < C.length
    · rw [Nat.mod_eq_of_lt hlt] at hh
      omega
    · have he : i.val + 1 = C.length := by omega
      rw [he, Nat.mod_self] at hh
      omega
  rcases C.incidence i with h | h
  · exact ⟨⟨i,h.1.symm⟩,⟨j,h.2.symm⟩,
      fun h' => hij (C.vertex_injective (h.1.symm.trans (h'.trans h.2)))⟩
  · exact ⟨⟨j,h.1.symm⟩,⟨i,h.2.symm⟩,
      fun h' => hij (C.vertex_injective (h.2.symm.trans (h'.symm.trans h.1)))⟩

variable {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}

/-- Contract exactly the source contact runs.  All other surviving edges are
single-edge routes labelled by their original identities. -/
theorem frame_physical_quotient (F : Frame R b hroom S selected)
    (L : FrameContactRuns F) : Nonempty (FramePhysicalQuotient F) := by
  classical
  let B := L.runs
  let Z := contactEdges F
  let Valid := {e : G.Edge // e ∉ Z ∧ G.src e ≠ G.dst e}
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  letI : Fintype Valid := Fintype.ofFinite _
  let E : Valid ≃ Fin (Fintype.card Valid) := Fintype.equivFin _
  let H : FiniteMultigraph := {
    vertexCount := B.augGraph.vertexCount
    edgeCount := Fintype.card Valid
    src f := B.augVertex (G.src (E.symm f).val)
    dst f := B.augVertex (G.dst (E.symm f).val) }
  let q : G.Vertex → H.Vertex := B.augVertex
  let lab : H.Edge ↪ G.Edge := ⟨fun f => (E.symm f).val,
    fun _ _ h => E.symm.injective (Subtype.ext h)⟩
  have hvalid (f : H.Edge) : lab f ∉ Z ∧ G.src (lab f) ≠ G.dst (lab f) := (E.symm f).property
  have hsurv (e : G.Edge) : e ∈ Set.range lab ↔ e ∉ Z ∧ G.src e ≠ G.dst e := by
    refine ⟨fun ⟨f,hf⟩ => hf ▸ hvalid f, fun h => ⟨E ⟨e,h⟩, ?_⟩⟩
    change (E.symm (E ⟨e,h⟩)).val = e
    simp
  let p : Fin B.count → GraphPath G := fun i =>
    if h : 0 < (B.branch i).length then F.contact (Classical.choose (L.positive_contact i h))
    else B.branch i
  have hpv (i : Fin B.count) : (p i).vertexSet = (B.branch i).vertexSet := by
    dsimp [p]
    split
    next h => exact (Classical.choose_spec (L.positive_contact i h)).1.symm
    · rfl
  have hpe (i : Fin B.count) : (p i).edgeSet = (B.branch i).edgeSet := by
    dsimp [p]
    split
    next h => exact (Classical.choose_spec (L.positive_contact i h)).2.symm
    · rfl
  let P : H.Vertex → GraphPath G := fun x =>
    match B.augEquiv.symm x with
    | .inl i => p i
    | .inr v => framePointPath v.val
  have hPinl (i : Fin B.count) : P (B.augEquiv (Sum.inl i)) = p i := by simp [P]
  have hPinr (v : {v : G.Vertex // v ∉ S.vertexSet}) :
      P (B.augEquiv (Sum.inr v)) = framePointPath v.val := by simp [P]
  have hfiber (x : H.Vertex) : q ⁻¹' {x} = (P x).vertexSet := by
    obtain ⟨w,rfl⟩ := B.augEquiv.surjective x
    cases w with
    | inl i =>
      rw [hPinl, hpv]
      ext v
      change B.augEquiv (B.augKey v) = B.augEquiv (Sum.inl i) ↔ _
      exact B.augEquiv.injective.eq_iff.trans B.augKey_eq_inl
    | inr v =>
      rw [hPinr, framePointPath_vertices]
      ext w
      change B.augEquiv (B.augKey w) = B.augEquiv (Sum.inr v) ↔ w = v.val
      exact B.augEquiv.injective.eq_iff.trans B.augKey_eq_inr
  have hedgeSub (x : H.Vertex) : (P x).edgeSet ⊆ S.edgeSet ∩ Z := by
    obtain ⟨w,rfl⟩ := B.augEquiv.surjective x
    cases w with
    | inl i => rw [hPinl, hpe]; exact B.edges_on_cycle i
    | inr v => rw [hPinr]; rintro _ ⟨i,_⟩; exact Fin.elim0 (show Fin 0 from i)
  let V : H.Edge → GraphPath G := fun e => frameEdgePath (lab e) (hvalid e).2
  let M : PathExpansion G H := {
    branchPath := P
    branch_disjoint := by
      intro x y hxy
      rw [← hfiber x, ← hfiber y]
      exact Set.disjoint_left.mpr (fun _ hx hy => hxy (hx.symm.trans hy))
    route := V
    route_positive := fun _ => Nat.zero_lt_one
    route_incidence := by
      intro e
      left
      rw [← hfiber, ← hfiber]
      exact ⟨rfl,rfl⟩
    route_inner_avoids_branches := by intro f j h0 h1; change j.val < 1 at h1; omega
    route_inner_avoids_routes := by intro f g hn j h0 h1; change j.val < 1 at h1; omega
    route_edge_disjoint := by
      intro e f hef
      change Disjoint (frameEdgePath (lab e) _).edgeSet (frameEdgePath (lab f) _).edgeSet
      rw [frameEdgePath_edges, frameEdgePath_edges]
      exact Set.disjoint_left.mpr (fun _ h₁ h₂ => hef (lab.injective (h₁.symm.trans h₂)))
    branch_route_edge_disjoint := by
      intro x e
      change Disjoint (P x).edgeSet (frameEdgePath (lab e) _).edgeSet
      rw [frameEdgePath_edges]
      exact Set.disjoint_left.mpr (fun _ h₁ h₂ => (hvalid e).1 (h₂ ▸ (hedgeSub x h₁).2)) }
  let C := B.augSource L.order
  have hc (i : Fin C.length) : C.edge i ∈ S.edgeSet \ Z := by
    have hcEq : (show Set G.Edge from C.edgeSet) = S.edgeSet \ Z := B.augSource_edges L.order
    have hm : (show G.Edge from C.edge i) ∈ (show Set G.Edge from C.edgeSet) := ⟨i,rfl⟩
    exact hcEq ▸ hm
  let liftEdge : Fin C.length → H.Edge := fun i =>
    E ⟨C.edge i, (hc i).2, (frame_cycle_edge_support S (hc i).1).2.2⟩
  have hlift (i : Fin C.length) : lab (liftEdge i) = C.edge i := by
    change (E.symm (E _)).val = _
    simp
  let N : GraphCycle H := {
    length := C.length
    length_ge_two := C.length_ge_two
    vertex := C.vertex
    edge := liftEdge
    vertex_injective := C.vertex_injective
    edge_injective := by
      intro i j h
      apply C.edge_injective
      exact (hlift i).symm.trans ((congrArg lab h).trans (hlift j))
    incidence := by
      intro i
      have raw := C.incidence i
      unfold FiniteMultigraph.Incident at raw ⊢
      change
        (q (G.src (lab (liftEdge i))) = C.vertex i ∧
          q (G.dst (lab (liftEdge i))) = C.vertex (cycleNext _ (by have := C.length_ge_two; omega) i)) ∨
        (q (G.src (lab (liftEdge i))) = C.vertex (cycleNext _ (by have := C.length_ge_two; omega) i) ∧
          q (G.dst (lab (liftEdge i))) = C.vertex i)
      rw [hlift]
      exact raw }
  have hNv (v : G.Vertex) : q v ∈ N.vertexSet ↔ v ∈ S.vertexSet :=
    B.augSource_vertex_iff L.order v
  have hNe (f : H.Edge) : f ∈ N.edgeSet ↔ lab f ∈ S.edgeSet := by
    constructor
    · rintro ⟨i,rfl⟩
      change lab (liftEdge i) ∈ S.edgeSet
      rw [hlift]
      exact (hc i).1
    · intro hf
      have hf' : lab f ∈ C.edgeSet := by
        rw [B.augSource_edges]
        exact ⟨hf, (hvalid f).1⟩
      obtain ⟨i, hi⟩ := hf'
      exact ⟨i, lab.injective ((hlift i).trans hi)⟩
  exact ⟨{
    graph := H
    model := M
    q := q
    edgeLabel := lab
    edge_survives := hsurv
    src_label := fun _ => rfl
    dst_label := fun _ => rfl
    fiber_exact := hfiber
    contact_quotient := by
      intro n
      obtain ⟨i, hv, _⟩ := L.contact_at n
      refine ⟨B.augEquiv (Sum.inl i), ?_⟩
      change (P (B.augEquiv (Sum.inl i))).vertexSet = _
      rwa [hPinl, hpv]
    branch_cases := by
      intro x
      obtain ⟨w,rfl⟩ := B.augEquiv.surjective x
      change (P (B.augEquiv w)).length = 0 ∨ ∃ n, P (B.augEquiv w) = F.contact n
      cases w with
      | inl i =>
        rw [hPinl]
        dsimp [p]
        split
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inl (by omega)
      | inr v => rw [hPinr]; exact Or.inl rfl
    route_vertices := fun e => frameEdgePath_vertices (lab e) (hvalid e).2
    route_edges := fun e => frameEdgePath_edges (lab e) (hvalid e).2
    source := N
    source_vertex_iff := hNv
    source_edge_iff := hNe
    source_vertices := by
      ext v
      change v ∈ (⋃ x ∈ N.vertexSet, (P x).vertexSet) ∪
        (⋃ f ∈ N.edgeSet, (V f).vertexSet) ↔ _
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨x,hx,hv⟩ | ⟨f,hf,hv⟩)
        · rw [← hfiber] at hv
          have hq : q v = x := hv
          exact (hNv v).mp (hq.symm ▸ hx)
        · dsimp [V] at hv
          rw [frameEdgePath_vertices] at hv
          have H := frame_cycle_edge_support S ((hNe f).mp hf)
          rcases Set.mem_insert_iff.mp hv with hv | hv
          · exact hv ▸ H.1
          · exact Set.mem_singleton_iff.mp hv ▸ H.2.1
      · intro hv
        exact Or.inl ⟨q v, (hNv v).mpr hv, by rw [← hfiber]; rfl⟩
    source_edges := by
      ext e
      change e ∈ (⋃ x ∈ N.vertexSet, (P x).edgeSet) ∪
        (⋃ f ∈ N.edgeSet, (V f).edgeSet) ↔ _
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨x,hx,he⟩ | ⟨f,hf,he⟩)
        · exact (hedgeSub x he).1
        · dsimp [V] at he
          rw [frameEdgePath_edges] at he
          exact Set.mem_singleton_iff.mp he ▸ (hNe f).mp hf
      · intro he
        by_cases hz : e ∈ Z
        · obtain ⟨i, hi⟩ := B.cover_edges e ⟨he,hz⟩
          have hv : (B.branch i).start ∈ (B.branch i).vertexSet := ⟨0,rfl⟩
          have hx : q (B.branch i).start = B.augEquiv (Sum.inl i) :=
            congrArg B.augEquiv (B.augKey_eq_inl.mpr hv)
          refine Or.inl ⟨B.augEquiv (Sum.inl i), ?_, ?_⟩
          · exact hx ▸ (hNv _).mpr (B.vertices_on_cycle i hv)
          · rwa [hPinl,hpe]
        · obtain ⟨f,hf⟩ := (hsurv e).mpr ⟨hz,(frame_cycle_edge_support S he).2.2⟩
          refine Or.inr ⟨f,(hNe f).mpr (hf.symm ▸ he),?_⟩
          dsimp [V]
          rw [frameEdgePath_edges, hf]
          rfl }⟩

end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.frame_physical_quotient
