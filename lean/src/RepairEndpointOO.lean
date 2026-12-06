import RepairEndpointReconnectionData
import RepairDiskTopology
import RepairCircleArc
import RepairCircleIntersection

namespace Q23.Repair

open Set

/-- Keeping the original walk is valid whenever none of its edges lies entirely
in the disk.  This is the support bookkeeping for the zero-crossing case; the
geometric assertion that no edge lies in the disk is separate. -/
theorem endpoint_keep_of_no_internal_edges (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (h : ∀ e ∈ walkEdges γ, ¬ endpointEdgeTrace e ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  refine ⟨n, γ, ?_, ?_, ?_⟩
  · intro e _; rfl
  · intro e he hinside; exact False.elim (h e he hinside)
  · intro e he; rcases he with ⟨he, hn⟩ | ⟨he, hn⟩ <;> exact (hn he).elim

/-- Concatenation of two actual lattice SAWs meeting only at their common
endpoint.  The conclusion records the exact vertex and edge supports. -/
theorem endpoint_saw_concat {s t : Vertex} {m k : ℕ} (p : SAW s m)
    (q : SAW t k) (hj : p.vertices (Fin.last m) = t)
    (hi : Set.range p.vertices ∩ Set.range q.vertices = {p.vertices (Fin.last m)}) :
    ∃ r : SAW s (m + k),
      r.vertices (Fin.last (m + k)) = q.vertices (Fin.last k) ∧
      Set.range r.vertices = Set.range p.vertices ∪ Set.range q.vertices ∧
      walkEdges r = walkEdges p ∪ walkEdges q := by
  let v : Fin (m + k + 1) → Vertex :=
    Fin.append (m := m) (n := k + 1)
      (fun i : Fin m => p.vertices i.castSucc) q.vertices
  have vl (i : Fin (m + 1)) :
      v (i.castLE (by omega)) = p.vertices i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change v (Fin.natAdd m (0 : Fin (k + 1))) = p.vertices (Fin.last m)
      simpa [v, hj] using q.start
    · change v (Fin.castAdd (k + 1) j) = p.vertices j.castSucc
      simp [v]
  have vr (i : Fin (k + 1)) : v (Fin.natAdd m i) = q.vertices i := by
    simp [v]
  have vinj : Function.Injective v := by
    apply (Fin.append_injective_iff (m := m) (n := k + 1)).mpr
    refine ⟨?_, q.injective, ?_⟩
    · intro a b h
      exact Fin.castSucc_injective _ (p.injective h)
    · intro i j h
      have hm : p.vertices i.castSucc ∈ Set.range p.vertices ∩ Set.range q.vertices :=
        ⟨⟨i.castSucc, rfl⟩, ⟨j, h.symm⟩⟩
      have he : p.vertices i.castSucc = p.vertices (Fin.last m) := by simpa [hi] using hm
      have hn := congrArg Fin.val (p.injective he)
      simp only [Fin.val_castSucc, Fin.val_last] at hn
      omega
  have vadj : ∀ i : Fin (m + k), latticeAdj (v i.castSucc) (v i.succ) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have h0 : (Fin.castAdd k j).castSucc = j.castSucc.castLE (by omega) := Fin.ext rfl
      have h1 : (Fin.castAdd k j).succ = j.succ.castLE (by omega) := Fin.ext rfl
      rw [h0, h1, vl, vl]
      exact p.adjacent j
    · intro j
      have h0 : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
      have h1 : (Fin.natAdd m j).succ = Fin.natAdd m j.succ := Fin.ext (by simp; omega)
      rw [h0, h1, vr, vr]
      exact q.adjacent j
  let r : SAW s (m + k) := ⟨v, by simpa using (vl 0).trans p.start, vadj, vinj⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · change v (Fin.last (m + k)) = q.vertices (Fin.last k)
    simpa using vr (Fin.last k)
  · change Set.range v = Set.range p.vertices ∪ Set.range q.vertices
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (m := m) (n := k + 1) ?_ ?_ i
      · intro j; exact Or.inl ⟨j.castSucc, by simp [v]⟩
      · intro j; exact Or.inr ⟨j, (vr j).symm⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i.castLE (by omega), (vl i).trans hi⟩
      · exact ⟨Fin.natAdd m i, (vr i).trans hi⟩
  · classical
    ext e
    simp only [walkEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, he⟩
      revert he
      refine Fin.addCases ?_ ?_ i
      · intro j he
        left
        refine ⟨j, ?_⟩
        apply Eq.trans _ he
        apply Subtype.ext
        simp only [edgeOfAdjacent]
        change s(p.vertices j.castSucc, p.vertices j.succ) =
          s(v (Fin.castAdd k j).castSucc, v (Fin.castAdd k j).succ)
        have h0 : (Fin.castAdd k j).castSucc = j.castSucc.castLE (by omega) := Fin.ext rfl
        have h1 : (Fin.castAdd k j).succ = j.succ.castLE (by omega) := Fin.ext rfl
        rw [h0, h1, vl, vl]
      · intro j he
        right
        refine ⟨j, ?_⟩
        apply Eq.trans _ he
        apply Subtype.ext
        simp only [edgeOfAdjacent]
        change s(q.vertices j.castSucc, q.vertices j.succ) =
          s(v (Fin.natAdd m j).castSucc, v (Fin.natAdd m j).succ)
        have h0 : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
        have h1 : (Fin.natAdd m j).succ = Fin.natAdd m j.succ := Fin.ext (by simp; omega)
        rw [h0, h1, vr, vr]
    · rintro (⟨j, he⟩ | ⟨j, he⟩)
      · refine ⟨Fin.castAdd k j, ?_⟩
        apply Eq.trans _ he
        apply Subtype.ext
        simp only [edgeOfAdjacent]
        change s(v (Fin.castAdd k j).castSucc, v (Fin.castAdd k j).succ) =
          s(p.vertices j.castSucc, p.vertices j.succ)
        have h0 : (Fin.castAdd k j).castSucc = j.castSucc.castLE (by omega) := Fin.ext rfl
        have h1 : (Fin.castAdd k j).succ = j.succ.castLE (by omega) := Fin.ext rfl
        rw [h0, h1, vl, vl]
      · refine ⟨Fin.natAdd m j, ?_⟩
        apply Eq.trans _ he
        apply Subtype.ext
        simp only [edgeOfAdjacent]
        change s(v (Fin.natAdd m j).castSucc, v (Fin.natAdd m j).succ) =
          s(q.vertices j.castSucc, q.vertices j.succ)
        have h0 : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
        have h1 : (Fin.natAdd m j).succ = Fin.natAdd m j.succ := Fin.ext (by simp; omega)
        rw [h0, h1, vr, vr]

/-- An actual suffix of a lattice SAW beginning at the vertex with index `a`. -/
def endpoint_saw_suffix {s : Vertex} {n : ℕ} (γ : SAW s n)
    (a : ℕ) (ha : a ≤ n) : SAW (γ.vertices ⟨a, by omega⟩) (n - a) where
  vertices i := γ.vertices ⟨a + i.val, by have := i.isLt; omega⟩
  start := by congr 1
  adjacent := by
    intro i
    have hadj := γ.adjacent ⟨a + i.val, by have := i.isLt; omega⟩
    exact hadj
  injective := by
    intro i j h
    have hv := congrArg Fin.val (γ.injective h)
    apply Fin.ext
    simp only at hv
    omega

/-- The edges of the suffix are exactly the original edges at indices `≥ a`. -/
theorem endpoint_saw_suffix_edges {s : Vertex} {n : ℕ} (γ : SAW s n)
    (a : ℕ) (ha : a ≤ n) (e : Edge) :
    e ∈ walkEdges (endpoint_saw_suffix γ a ha) ↔
      ∃ i : Fin n, a ≤ i.val ∧
        edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i) = e := by
  classical
  simp only [walkEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    let j : Fin n := ⟨a + i.val, by have := i.isLt; omega⟩
    refine ⟨j, by simp [j], ?_⟩
    apply Eq.trans _ hi
    apply Subtype.ext
    rfl
  · rintro ⟨i, hai, hi⟩
    let j : Fin (n - a) := ⟨i.val - a, by have := i.isLt; omega⟩
    refine ⟨j, ?_⟩
    apply Eq.trans _ hi
    apply Subtype.ext
    have hval : a + j.val = i.val := by simp only [j]; omega
    dsimp [endpoint_saw_suffix, edgeOfAdjacent]
    congr 2 <;> apply Fin.ext <;> simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ] <;> omega

/-- The edges of the prefix are exactly the original edges at indices `< a`. -/
theorem endpoint_saw_prefix_edges {s : Vertex} {n : ℕ} (γ : SAW s n)
    (a : ℕ) (ha : a ≤ n) (e : Edge) :
    e ∈ walkEdges (sawPrefix γ ha) ↔
      ∃ i : Fin n, i.val < a ∧
        edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i) = e := by
  classical
  simp only [walkEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.castLE ha, i.isLt, ?_⟩
    exact hi
  · rintro ⟨i, hai, hi⟩
    refine ⟨⟨i.val, hai⟩, ?_⟩
    exact hi

/-- Splice a simple connecting path between two actual indexed pieces of the
original walk.  The two intersection hypotheses are only vertex-disjointness
at the joins; the conclusion constructs the SAW and its exact edge set. -/
theorem endpoint_saw_splice {s : Vertex} {n : ℕ} (γ : SAW s n)
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) {m : ℕ}
    (ρ : SAW (γ.vertices ⟨a, by omega⟩) m)
    (hend : ρ.vertices (Fin.last m) = γ.vertices ⟨b, by omega⟩)
    (hjoin₁ : Set.range (sawPrefix γ ha).vertices ∩ Set.range ρ.vertices =
      {γ.vertices ⟨a, by omega⟩})
    (hjoin₂ : (Set.range (sawPrefix γ ha).vertices ∪ Set.range ρ.vertices) ∩
      Set.range (endpoint_saw_suffix γ b hb).vertices = {γ.vertices ⟨b, by omega⟩}) :
    ∃ η : SAW s (a + m + (n - b)),
      η.vertices (Fin.last (a + m + (n - b))) = γ.vertices (Fin.last n) ∧
      walkEdges η = walkEdges (sawPrefix γ ha) ∪ walkEdges ρ ∪
        walkEdges (endpoint_saw_suffix γ b hb) := by
  have hp : (sawPrefix γ ha).vertices (Fin.last a) = γ.vertices ⟨a, by omega⟩ := rfl
  have hjoin₁' : Set.range (sawPrefix γ ha).vertices ∩ Set.range ρ.vertices =
      {(sawPrefix γ ha).vertices (Fin.last a)} := by simpa only [hp] using hjoin₁
  obtain ⟨p, hp_last, hp_range, hp_edges⟩ :=
    endpoint_saw_concat (sawPrefix γ ha) ρ hp hjoin₁'
  have hjoin₂' : Set.range p.vertices ∩ Set.range (endpoint_saw_suffix γ b hb).vertices =
      {p.vertices (Fin.last (a + m))} := by
    simpa only [hp_range, hp_last, hend] using hjoin₂
  obtain ⟨η, hη_last, _, hη_edges⟩ := endpoint_saw_concat p
    (endpoint_saw_suffix γ b hb) (hp_last.trans hend) hjoin₂'
  refine ⟨η, ?_, ?_⟩
  · rw [hη_last]
    change γ.vertices ⟨b + (n - b), by omega⟩ = γ.vertices (Fin.last n)
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk, Fin.val_last]
    omega
  · rw [hη_edges, hp_edges]

/-- Strictly separated indexed tails of a self-avoiding walk have disjoint
vertex sets. -/
theorem endpoint_saw_tails_disjoint {s : Vertex} {n : ℕ} (γ : SAW s n)
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hab : a < b) :
    Disjoint (Set.range (sawPrefix γ ha).vertices)
      (Set.range (endpoint_saw_suffix γ b hb).vertices) := by
  apply Set.disjoint_left.mpr
  intro x hp hs
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hs
  have he : γ.vertices (i.castLE (by omega)) =
      γ.vertices ⟨b + j.val, by have := j.isLt; omega⟩ := by
    exact hi.trans hj.symm
  have hv := congrArg Fin.val (γ.injective he)
  simp only [Fin.val_castLE] at hv
  have := i.isLt
  omega

/-- Vertex separation for actual prefix--circle-arc--suffix splicing.  An arc
on the circle meets each exterior tail only at its boundary endpoint; distinct
indices in the original SAW make the two tails disjoint. -/
theorem endpoint_saw_arc_joins {s : Vertex} {n : ℕ} (γ : SAW s n)
    (C : EndpointLatticeCircle) (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (hab : a < b) {m : ℕ} (ρ : SAW (γ.vertices ⟨a, by omega⟩) m)
    (hend : ρ.vertices (Fin.last m) = γ.vertices ⟨b, by omega⟩)
    (harc : ∀ i, endpointVertexPoint (ρ.vertices i) ∈ C.disk.boundary)
    (hpre : ∀ i : Fin (a + 1),
      endpointVertexPoint ((sawPrefix γ ha).vertices i) ∈ C.disk.boundary → i = Fin.last a)
    (hpost : ∀ i : Fin (n - b + 1),
      endpointVertexPoint ((endpoint_saw_suffix γ b hb).vertices i) ∈ C.disk.boundary → i = 0) :
    (Set.range (sawPrefix γ ha).vertices ∩ Set.range ρ.vertices =
      {γ.vertices ⟨a, by omega⟩}) ∧
    ((Set.range (sawPrefix γ ha).vertices ∪ Set.range ρ.vertices) ∩
      Set.range (endpoint_saw_suffix γ b hb).vertices = {γ.vertices ⟨b, by omega⟩}) := by
  have hp : (sawPrefix γ ha).vertices (Fin.last a) = γ.vertices ⟨a, by omega⟩ := rfl
  have hs : (endpoint_saw_suffix γ b hb).vertices 0 = γ.vertices ⟨b, by omega⟩ :=
    (endpoint_saw_suffix γ b hb).start
  constructor
  · ext x
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hbnd : endpointVertexPoint ((sawPrefix γ ha).vertices i) ∈ C.disk.boundary := by
        rw [hi, ← hj]
        exact harc j
      have heq := hpre i hbnd
      simp only [Set.mem_singleton_iff]
      rw [← hi, heq, hp]
    · intro hx
      have hx' : x = γ.vertices ⟨a, by omega⟩ := by simpa using hx
      constructor
      · exact ⟨Fin.last a, hp.trans hx'.symm⟩
      · exact ⟨0, ρ.start.trans hx'.symm⟩
  · ext x
    constructor
    · rintro ⟨hfirst, hsuf⟩
      rcases hfirst with hpref | ⟨j, hj⟩
      · exact (Set.disjoint_left.mp (endpoint_saw_tails_disjoint γ a b ha hb hab) hpref hsuf).elim
      · obtain ⟨i, hi⟩ := hsuf
        have hbnd : endpointVertexPoint ((endpoint_saw_suffix γ b hb).vertices i) ∈
            C.disk.boundary := by
          rw [hi, ← hj]
          exact harc j
        have heq := hpost i hbnd
        simp only [Set.mem_singleton_iff]
        rw [← hi, heq, hs]
    · intro hx
      have hx' : x = γ.vertices ⟨b, by omega⟩ := by simpa using hx
      constructor
      · right; exact ⟨Fin.last m, hend.trans hx'.symm⟩
      · exact ⟨0, hs.trans hx'.symm⟩

/-- The geometric trace of an adjacent lattice edge is exactly its closed
straight segment, independent of the orientation of the undirected edge. -/
theorem endpoint_edge_trace_adjacent (x y : Vertex) (h : latticeAdj x y) :
    endpointEdgeTrace (edgeOfAdjacent x y h) =
      segment ℝ (endpointVertexPoint x) (endpointVertexPoint y) := by
  ext p
  constructor
  · rintro ⟨u, v, huv, hp⟩
    change s(x, y) = s(u, v) at huv
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · simpa only [segment_symm ℝ] using hp
  · intro hp
    exact ⟨x, y, rfl, hp⟩

/-- Every complete edge trace of a walk is part of its polygonal trace. -/
theorem endpoint_walk_edge_trace_subset {s : Vertex} {n : ℕ} (γ : SAW s n)
    (e : Edge) (he : e ∈ walkEdges γ) : endpointEdgeTrace e ⊆ endpointWalkTrace γ := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  rw [endpoint_edge_trace_adjacent]
  intro p hp
  right
  exact ⟨i, Nat.zero_le _, i.isLt, hp⟩

/-- If the entire polygonal trace lies strictly outside, the unmodified SAW is
already a valid reconnection, including the whole-edge support condition. -/
theorem endpoint_keep_of_trace_outside (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (htrace : endpointWalkTrace γ ⊆ C.disk.closedDiskᶜ) :
    EndpointReconnection ω γ C := by
  apply endpoint_keep_of_no_internal_edges
  intro e he hinside
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  let x := endpointVertexPoint (γ.vertices i.castSucc)
  have hp : x ∈ endpointEdgeTrace
      (edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i)) := by
    rw [endpoint_edge_trace_adjacent]
    exact left_mem_segment ℝ _ _
  have hout := htrace (endpoint_walk_edge_trace_subset γ _ (by
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, rfl⟩) hp)
  exact hout (hinside hp)

/-- The full polygonal trace is preconnected, including for a zero-step walk.
This is proved by adding the actual closed edge segments in index order. -/
theorem endpoint_walk_trace_preconnected {s : Vertex} {n : ℕ} (γ : SAW s n) :
    IsPreconnected (endpointWalkTrace γ) := by
  have H : ∀ b : ℕ, b ≤ n → IsPreconnected (endpointWalkSection γ 0 b) := by
    intro b hb
    induction b with
    | zero =>
      have hzero : endpointWalkSection γ 0 0 = {endpointVertexPoint (γ.vertices 0)} := by
        ext p
        constructor
        · intro hp
          rcases hp with ⟨i, _, hi, rfl⟩ | ⟨i, _, hi, _⟩
          · have h : i = 0 := Fin.ext (by change i.val = 0; omega)
            simp [h]
          · omega
        · intro hp
          have hp' : p = endpointVertexPoint (γ.vertices 0) := by simpa using hp
          left
          exact ⟨0, by simp, by simp, hp'⟩
      rw [hzero]
      exact isPreconnected_singleton
    | succ b ih =>
      have hbn : b < n := by omega
      let i : Fin n := ⟨b, hbn⟩
      have hstep : endpointWalkSection γ 0 (b + 1) = endpointWalkSection γ 0 b ∪
          segment ℝ (endpointVertexPoint (γ.vertices i.castSucc))
            (endpointVertexPoint (γ.vertices i.succ)) := by
        ext p
        constructor
        · intro hp
          rcases hp with ⟨j, hj0, hj, rfl⟩ | ⟨j, hj0, hj, hp⟩
          · by_cases h : j.val ≤ b
            · left; exact Or.inl ⟨j, hj0, h, rfl⟩
            · right
              have heq : j = i.succ := by apply Fin.ext; simp [i]; omega
              rw [heq]
              exact right_mem_segment ℝ _ _
          · by_cases h : j.val < b
            · left; exact Or.inr ⟨j, hj0, h, hp⟩
            · right
              have heq : j = i := by apply Fin.ext; simp [i]; omega
              simpa only [heq] using hp
        · rintro (hp | hp)
          · rcases hp with ⟨j, hj0, hj, hp⟩ | ⟨j, hj0, hj, hp⟩
            · exact Or.inl ⟨j, hj0, by omega, hp⟩
            · exact Or.inr ⟨j, hj0, by omega, hp⟩
          · right
            exact ⟨i, by simp, by simp [i], hp⟩
      rw [hstep]
      apply IsPreconnected.union (endpointVertexPoint (γ.vertices i.castSucc))
      · left
        exact ⟨i.castSucc, by simp, by simp [i], rfl⟩
      · exact left_mem_segment ℝ _ _
      · exact ih (by omega)
      · exact (convex_segment _ _).isPreconnected
  exact H n le_rfl

/-- The parameterized closed Jordan disk is compact and hence closed. -/
theorem endpoint_jordan_disk_closed (D : JordanDisk) : IsClosed D.closedDisk := by
  have hc : Continuous (fun p : Plane => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hclosed : IsClosed unitClosedDisk := isClosed_le hc continuous_const
  have hbox : IsCompact ((Icc (-1 : ℝ) 1).prod (Icc (-1 : ℝ) 1) : Set Plane) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : unitClosedDisk ⊆ (Icc (-1 : ℝ) 1).prod (Icc (-1 : ℝ) 1) := by
    rintro ⟨x, y⟩ hp
    change x ^ 2 + y ^ 2 ≤ 1 at hp
    change (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1)
    constructor <;> constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1),
      sq_nonneg (y - 1), sq_nonneg (y + 1)]
  haveI : CompactSpace unitClosedDisk :=
    isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)
  exact (isCompact_range D.continuous).isClosed

/-- The topological part of the zero-crossing argument: once the actual frontier
is known to be included in the parameterized circle, a preconnected set which
avoids that circle and starts outside cannot enter the closed disk. -/
theorem endpoint_outside_of_avoids_boundary (D : JordanDisk) (S : Set Plane)
    (hfront : frontier D.closedDisk ⊆ D.boundary)
    (hconn : IsPreconnected S) (havoid : Disjoint S D.boundary)
    (hstart : ∃ p ∈ S, p ∉ D.closedDisk) : S ⊆ D.closedDiskᶜ := by
  have hclosed := endpoint_jordan_disk_closed D
  have hcover : S ⊆ interior D.closedDisk ∪ D.closedDiskᶜ := by
    intro p hp
    by_cases h : p ∈ D.closedDisk
    · left
      by_contra hn
      have hf : p ∈ frontier D.closedDisk := ⟨subset_closure h, hn⟩
      exact (Set.disjoint_left.mp havoid hp) (hfront hf)
    · exact Or.inr h
  have hdisj : Disjoint (interior D.closedDisk) D.closedDiskᶜ := by
    apply Set.disjoint_left.mpr
    intro p hp hn
    exact hn (interior_subset hp)
  have hnonempty : (S ∩ D.closedDiskᶜ).Nonempty := by
    rcases hstart with ⟨p, hp, ho⟩
    exact ⟨p, hp, ho⟩
  exact IsPreconnected.subset_right_of_subset_union isOpen_interior hclosed.isOpen_compl
    hdisj hcover hnonempty hconn

/-- Zero contacts, conditional only on the standard Jordan frontier inclusion.
The retained path is literally the original SAW. -/
theorem endpoint_keep_of_no_boundary (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hfront : frontier C.disk.closedDisk ⊆ C.disk.boundary)
    (hno : Disjoint (endpointWalkTrace γ) C.disk.boundary)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk) : EndpointReconnection ω γ C := by
  apply endpoint_keep_of_trace_outside
  apply endpoint_outside_of_avoids_boundary C.disk _ hfront
    (endpoint_walk_trace_preconnected γ) hno
  refine ⟨endpointVertexPoint s, ?_, hs⟩
  left
  refine ⟨0, by simp, by simp, ?_⟩
  rw [γ.start]

/-- An undirected lattice edge always has a point in its complete trace. -/
theorem endpoint_edge_trace_nonempty (e : Edge) : (endpointEdgeTrace e).Nonempty := by
  obtain ⟨x, y, _, hxy⟩ := e.property
  refine ⟨endpointVertexPoint x, x, y, hxy, ?_⟩
  exact left_mem_segment ℝ _ _

/-- Exact whole-edge edit control already implies preservation of every
strictly external edge; no loop erasure or weakening of the support is used. -/
theorem endpoint_reconnection_of_changes (ω : Environment) {s : Vertex} {n m : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (η : SAW s m)
    (hchanges : endpointChangesWithin C.disk γ η)
    (hopen : ∀ e ∈ walkEdges η, endpointEdgeTrace e ⊆ C.disk.closedDisk → ω e = true) :
    EndpointReconnection ω γ C := by
  refine ⟨m, η, ?_, hopen, hchanges⟩
  intro e hout
  constructor
  · intro heη
    by_contra heγ
    have hi := hchanges e (Or.inr ⟨heη, heγ⟩)
    obtain ⟨p, hp⟩ := endpoint_edge_trace_nonempty e
    exact (hout hp) (hi hp)
  · intro heγ
    by_contra heη
    have hi := hchanges e (Or.inl ⟨heγ, heη⟩)
    obtain ⟨p, hp⟩ := endpoint_edge_trace_nonempty e
    exact (hout hp) (hi hp)

/-- Support and openness for the concrete prefix--arc--suffix construction.
The remaining hypotheses describe geometric facts about the selected indices
and actual connector: every retained original edge has an outside point, every
removed middle edge is contained in the disk, and the joining path is open and
contained in the disk.  No assumption here asserts an output reconnection. -/
theorem endpoint_splice_reconnect (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) {m : ℕ}
    (ρ : SAW (γ.vertices ⟨a, by omega⟩) m)
    (hend : ρ.vertices (Fin.last m) = γ.vertices ⟨b, by omega⟩)
    (hjoin₁ : Set.range (sawPrefix γ ha).vertices ∩ Set.range ρ.vertices =
      {γ.vertices ⟨a, by omega⟩})
    (hjoin₂ : (Set.range (sawPrefix γ ha).vertices ∪ Set.range ρ.vertices) ∩
      Set.range (endpoint_saw_suffix γ b hb).vertices = {γ.vertices ⟨b, by omega⟩})
    (houter : ∀ i : Fin n, i.val < a ∨ b ≤ i.val →
      ∃ p ∈ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)), p ∉ C.disk.closedDisk)
    (hinner : ∀ i : Fin n, a ≤ i.val → i.val < b →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk)
    (harc_disk : ∀ e ∈ walkEdges ρ, endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (harc_open : isOpenWalk ω ρ) : EndpointReconnection ω γ C := by
  classical
  obtain ⟨η, _, hη⟩ := endpoint_saw_splice γ a b ha hb ρ hend hjoin₁ hjoin₂
  apply endpoint_reconnection_of_changes ω γ C η
  · intro e hchange
    rcases hchange with ⟨heγ, heη⟩ | ⟨heη, heγ⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp heγ
      have hnotp : e ∉ walkEdges (sawPrefix γ ha) := by
        intro hp
        apply heη
        rw [hη]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hp)))
      have hnots : e ∉ walkEdges (endpoint_saw_suffix γ b hb) := by
        intro hs
        apply heη
        rw [hη]
        exact Finset.mem_union.mpr (Or.inr hs)
      have hia : a ≤ i.val := by
        by_contra h
        exact hnotp ((endpoint_saw_prefix_edges γ a ha e).mpr ⟨i, by omega, hi⟩)
      have hib : i.val < b := by
        by_contra h
        exact hnots ((endpoint_saw_suffix_edges γ b hb e).mpr ⟨i, by omega, hi⟩)
      rw [← hi]
      exact hinner i hia hib
    · rw [hη] at heη
      rcases Finset.mem_union.mp heη with hpρ | hs
      · rcases Finset.mem_union.mp hpρ with hp | hρ
        · obtain ⟨i, _, hi⟩ := (endpoint_saw_prefix_edges γ a ha e).mp hp
          exact (heγ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)).elim
        · exact harc_disk e hρ
      · obtain ⟨i, _, hi⟩ := (endpoint_saw_suffix_edges γ b hb e).mp hs
        exact (heγ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)).elim
  · intro e heη he_disk
    rw [hη] at heη
    rcases Finset.mem_union.mp heη with hpρ | hs
    · rcases Finset.mem_union.mp hpρ with hp | hρ
      · obtain ⟨i, hi_a, hi⟩ := (endpoint_saw_prefix_edges γ a ha e).mp hp
        obtain ⟨p, hp, hpout⟩ := houter i (Or.inl hi_a)
        exact (hpout (he_disk (hi ▸ hp))).elim
      · exact harc_open e hρ
    · obtain ⟨i, hi_b, hi⟩ := (endpoint_saw_suffix_edges γ b hb e).mp hs
      obtain ⟨p, hp, hpout⟩ := houter i (Or.inr hi_b)
      exact (hpout (he_disk (hi ▸ hp))).elim

/-- A lattice vertex lying on a contiguous walk section has an index in that
section.  This uses actual unit-edge geometry and self-avoidance, so an
unindexed geometric contact cannot be mistaken for a different walk vertex. -/
theorem endpoint_vertex_on_section_index {s : Vertex} {n : ℕ} (γ : SAW s n)
    (u v : ℕ) (i : Fin (n + 1))
    (hi : endpointVertexPoint (γ.vertices i) ∈ endpointWalkSection γ u v) :
    u ≤ i.val ∧ i.val ≤ v := by
  rcases hi with ⟨j, hj0, hj1, heq⟩ | ⟨j, hj0, hj1, hseg⟩
  · have hpoint : γ.vertices i = γ.vertices j := by
      apply Prod.ext
      · have h := congrArg Prod.fst heq
        change ((γ.vertices i).1 : ℝ) = ((γ.vertices j).1 : ℝ) at h
        exact_mod_cast h
      · have h := congrArg Prod.snd heq
        change ((γ.vertices i).2 : ℝ) = ((γ.vertices j).2 : ℝ) at h
        exact_mod_cast h
    have hij := γ.injective hpoint
    subst j
    exact ⟨hj0, hj1⟩
  · rcases lattice_vertex_on_segment_endpoint (γ.vertices i)
        (γ.vertices j.castSucc) (γ.vertices j.succ) (γ.adjacent j) hseg with heq | heq
    · have hij := congrArg Fin.val (γ.injective heq)
      simp only [Fin.val_castSucc] at hij
      omega
    · have hij := congrArg Fin.val (γ.injective heq)
      simp only [Fin.val_succ] at hij
      omega

/-- For actual walk vertices the geometric contact-union equation is exactly
an indexed union of the contact intervals. -/
theorem endpoint_boundary_vertex_iff_contact_range {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (contacts : Finset (ℕ × ℕ))
    (htrue : ∀ ab ∈ contacts, endpointTrueCrossing C.disk γ ab.1 ab.2)
    (hcover : endpointWalkTrace γ ∩ C.disk.boundary =
      {p | ∃ ab ∈ contacts, p ∈ endpointWalkSection γ ab.1 ab.2})
    (i : Fin (n + 1)) :
    endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary ↔
      ∃ ab ∈ contacts, ab.1 ≤ i.val ∧ i.val ≤ ab.2 := by
  constructor
  · intro hi
    have hit : endpointVertexPoint (γ.vertices i) ∈ endpointWalkTrace γ ∩ C.disk.boundary :=
      ⟨Or.inl ⟨i, Nat.zero_le _, by have := i.isLt; omega, rfl⟩, hi⟩
    rw [hcover] at hit
    obtain ⟨ab, hab, hsection⟩ := hit
    obtain ⟨hlo, hhi⟩ := endpoint_vertex_on_section_index γ ab.1 ab.2 i hsection
    exact ⟨ab, hab, hlo, hhi⟩
  · rintro ⟨ab, hab, hlo, hhi⟩
    have hcross := htrue ab hab
    apply hcross.2.2.2.1
    exact Or.inl ⟨i, hlo, hhi, rfl⟩

/-- A nonempty intersection covered by the true contact sections contains an
actual boundary vertex of the given walk; no lattice segment lemma is needed. -/
theorem endpoint_boundary_vertex_of_crossings {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hcontact : ¬ Disjoint (endpointWalkTrace γ) C.disk.boundary) :
    ∃ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary := by
  obtain ⟨contacts, _, htrue, _, hcover⟩ := hcontacts
  obtain ⟨p, hp⟩ := Set.not_disjoint_iff_nonempty_inter.mp hcontact
  rw [hcover] at hp
  obtain ⟨⟨a, b⟩, hab, _⟩ := hp
  have hcross := htrue (a, b) hab
  rcases hcross with ⟨_, hab', hb, hsection, _⟩
  let i : Fin (n + 1) := ⟨a, by omega⟩
  refine ⟨i, hsection ?_⟩
  left
  exact ⟨i, by simp [i], by simpa [i] using hab', rfl⟩

/-- Among the boundary vertices of a finite walk there are first and last
indices, and every other boundary vertex lies between them. -/
theorem endpoint_boundary_extremes {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hboundary : ∃ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary) :
    ∃ a b : Fin (n + 1), a ≤ b ∧
      endpointVertexPoint (γ.vertices a) ∈ C.disk.boundary ∧
      endpointVertexPoint (γ.vertices b) ∈ C.disk.boundary ∧
      ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary →
        a ≤ i ∧ i ≤ b := by
  classical
  let B : Finset (Fin (n + 1)) := Finset.univ.filter fun i =>
    endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary
  have hne : B.Nonempty := by
    obtain ⟨i, hi⟩ := hboundary
    exact ⟨i, by simp [B, hi]⟩
  let a := B.min' hne
  let b := B.max' hne
  have ha : a ∈ B := Finset.min'_mem B hne
  have hb : b ∈ B := Finset.max'_mem B hne
  refine ⟨a, b, Finset.min'_le B b hb, ?_, ?_, ?_⟩
  · simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using ha
  · simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hb
  · intro i hi
    have hiB : i ∈ B := by simp [B, hi]
    exact ⟨Finset.min'_le B i hiB, Finset.le_max' B i hiB⟩

/-- Two genuine exterior tails joined by an open boundary arc give the desired
reconnection when the elementary indexed side and contact facts are known. -/
theorem endpoint_arc_reconnect (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hab : a < b) {m : ℕ}
    (ρ : SAW (γ.vertices ⟨a, by omega⟩) m)
    (hend : ρ.vertices (Fin.last m) = γ.vertices ⟨b, by omega⟩)
    (harc : ∀ i, endpointVertexPoint (ρ.vertices i) ∈ C.disk.boundary)
    (hpre : ∀ i : Fin (a + 1),
      endpointVertexPoint ((sawPrefix γ ha).vertices i) ∈ C.disk.boundary → i = Fin.last a)
    (hpost : ∀ i : Fin (n - b + 1),
      endpointVertexPoint ((endpoint_saw_suffix γ b hb).vertices i) ∈ C.disk.boundary → i = 0)
    (houter : ∀ i : Fin n, i.val < a ∨ b ≤ i.val →
      ∃ p ∈ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)), p ∉ C.disk.closedDisk)
    (hinner : ∀ i : Fin n, a ≤ i.val → i.val < b →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk)
    (harc_disk : ∀ e ∈ walkEdges ρ, endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (harc_open : isOpenWalk ω ρ) : EndpointReconnection ω γ C := by
  obtain ⟨hj₁, hj₂⟩ := endpoint_saw_arc_joins γ C a b ha hb hab ρ hend harc hpre hpost
  exact endpoint_splice_reconnect ω γ C a b ha hb ρ hend hj₁ hj₂ houter hinner
    harc_disk harc_open

/-- An adjacent step from outside to a non-boundary lattice vertex stays
outside.  The only non-elementary inputs are the shared segment-intersection
and Jordan separation interfaces. -/
theorem endpoint_outside_step (C : EndpointLatticeCircle) (u v : Vertex)
    (huv : latticeAdj u v) (hu : endpointVertexPoint u ∉ C.disk.closedDisk)
    (hv : endpointVertexPoint v ∉ C.disk.boundary) :
    endpointVertexPoint v ∉ C.disk.closedDisk := by
  have huB : endpointVertexPoint u ∉ C.disk.boundary := by
    rintro ⟨x, _, hx⟩
    exact hu ⟨x, hx⟩
  have hdis : Disjoint (segment ℝ (endpointVertexPoint u) (endpointVertexPoint v))
      C.disk.boundary := by
    apply Set.disjoint_left.mpr
    intro p hp hpb
    rcases segment_circle_hit_endpoint C u v huv p hp hpb with h | h
    · exact huB h
    · exact hv h
  have hseg := C.disk.connected_avoids_boundary_outside
    (segment ℝ (endpointVertexPoint u) (endpointVertexPoint v))
    (convex_segment _ _).isPreconnected hdis
    ⟨endpointVertexPoint u, left_mem_segment ℝ _ _, hu⟩
  exact hseg (right_mem_segment ℝ _ _)

/-- A preconnected set avoiding the circle and meeting the open disk stays
entirely in the open disk. -/
theorem endpoint_inside_of_avoids_boundary (D : JordanDisk) (S : Set Plane)
    (hconn : IsPreconnected S) (havoid : Disjoint S D.boundary)
    (hstart : ∃ p ∈ S, p ∈ D.openDisk) : S ⊆ D.openDisk := by
  have hclosed : IsClosed D.closedDisk := D.closedDisk_isClosed
  have hdis : Disjoint D.closedDiskᶜ D.openDisk := by
    apply Set.disjoint_left.mpr
    rintro p hp ⟨x, _, hx⟩
    exact hp ⟨x, hx⟩
  have hcover : S ⊆ D.closedDiskᶜ ∪ D.openDisk := by
    intro p hp
    by_cases hc : p ∈ D.closedDisk
    · right
      by_contra ho
      have hb : p ∈ D.boundary := by
        rw [D.boundary_eq_closed_sdiff_open]
        exact ⟨hc, ho⟩
      exact Set.disjoint_left.mp havoid hp hb
    · exact Or.inl hc
  exact IsPreconnected.subset_right_of_subset_union hclosed.isOpen_compl D.openDisk_isOpen
    hdis hcover hstart hconn

/-- Between two non-boundary vertices, an actual lattice edge starting inside
lies in the open disk throughout. -/
theorem endpoint_inside_segment (C : EndpointLatticeCircle) (u v : Vertex)
    (huv : latticeAdj u v) (hu : endpointVertexPoint u ∈ C.disk.openDisk)
    (hv : endpointVertexPoint v ∉ C.disk.boundary) :
    segment ℝ (endpointVertexPoint u) (endpointVertexPoint v) ⊆ C.disk.openDisk := by
  have huB : endpointVertexPoint u ∉ C.disk.boundary := by
    rw [C.disk.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 hu
  have hdis : Disjoint (segment ℝ (endpointVertexPoint u) (endpointVertexPoint v))
      C.disk.boundary := by
    apply Set.disjoint_left.mpr
    intro p hp hpb
    rcases segment_circle_hit_endpoint C u v huv p hp hpb with h | h
    · exact huB h
    · exact hv h
  exact endpoint_inside_of_avoids_boundary C.disk _ (convex_segment _ _).isPreconnected
    hdis ⟨endpointVertexPoint u, left_mem_segment ℝ _ _, hu⟩

/-- A segment from a boundary point to an inside point is contained in the
closed disk if its only boundary contact is that endpoint.  This is a genuine
whole-segment conclusion, obtained by connectedness and closure. -/
theorem endpoint_segment_closed_of_unique_contact (D : JordanDisk) (x y : Plane)
    (hxy : x ≠ y) (hy : y ∈ D.openDisk)
    (huniq : ∀ p ∈ segment ℝ x y, p ∈ D.boundary → p = x) :
    segment ℝ x y ⊆ D.closedDisk := by
  have hxnot : x ∉ openSegment ℝ x y := by
    rintro ⟨t, r, ht, hr, htr, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change t * x.1 + r * y.1 = x.1 at h1
    change t * x.2 + r * y.2 = x.2 at h2
    have ht' : t = 1 - r := by linarith
    rw [ht'] at h1 h2
    have heq1 : r * (y.1 - x.1) = 0 := by nlinarith [h1]
    have heq2 : r * (y.2 - x.2) = 0 := by nlinarith [h2]
    have h1' := (mul_eq_zero.mp heq1).resolve_left (ne_of_gt hr)
    have h2' := (mul_eq_zero.mp heq2).resolve_left (ne_of_gt hr)
    apply hxy
    apply Prod.ext <;> linarith
  let S : Set Plane := openSegment ℝ x y ∪ {y}
  have hconn : IsPreconnected S := by
    apply (convex_openSegment (𝕜 := ℝ) x y).isPreconnected.subset_closure
    · exact Set.subset_union_left
    · intro p hp
      rcases hp with hp | hp
      · exact subset_closure hp
      · have hp' : p = y := by simpa using hp
        subst p
        exact segment_subset_closure_openSegment (right_mem_segment ℝ x y)
  have hdis : Disjoint S D.boundary := by
    apply Set.disjoint_left.mpr
    intro p hp hb
    rcases hp with hp | hp
    · have he := huniq p (openSegment_subset_segment ℝ x y hp) hb
      subst p
      exact hxnot hp
    · have hp' : p = y := by simpa using hp
      subst p
      rw [D.boundary_eq_closed_sdiff_open] at hb
      exact hb.2 hy
  have hs_inside : S ⊆ D.openDisk := endpoint_inside_of_avoids_boundary D S hconn hdis
    ⟨y, Or.inr rfl, hy⟩
  have hopen_subset : openSegment ℝ x y ⊆ D.closedDisk := by
    intro p hp
    obtain ⟨z, _, hz⟩ := hs_inside (Or.inl hp)
    exact ⟨z, hz⟩
  exact (segment_subset_closure_openSegment : segment ℝ x y ⊆
    closure (openSegment ℝ x y)).trans (closure_minimal hopen_subset D.closedDisk_isClosed)

/-- The connector is the actual open arc supplied by the circle.  Only the
indexed facts locating the two exterior tails and the intervening disk section
remain to be established from the crossing assumptions. -/
theorem endpoint_circle_arc_reconnect (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (hCopen : C.isOpen ω)
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hab : a < b)
    (haB : endpointVertexPoint (γ.vertices ⟨a, by omega⟩) ∈ C.disk.boundary)
    (hbB : endpointVertexPoint (γ.vertices ⟨b, by omega⟩) ∈ C.disk.boundary)
    (hpre : ∀ i : Fin (a + 1),
      endpointVertexPoint ((sawPrefix γ ha).vertices i) ∈ C.disk.boundary → i = Fin.last a)
    (hpost : ∀ i : Fin (n - b + 1),
      endpointVertexPoint ((endpoint_saw_suffix γ b hb).vertices i) ∈ C.disk.boundary → i = 0)
    (houter : ∀ i : Fin n, i.val < a ∨ b ≤ i.val →
      ∃ p ∈ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)), p ∉ C.disk.closedDisk)
    (hinner : ∀ i : Fin n, a ≤ i.val → i.val < b →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  obtain ⟨m, ρ, hend, harc, hopen, hdisk⟩ :=
    lattice_circle_arc ω C (γ.vertices ⟨a, by omega⟩) (γ.vertices ⟨b, by omega⟩)
      hCopen haB hbB
  exact endpoint_arc_reconnect ω γ C a b ha hb hab ρ hend harc hpre hpost houter hinner
    hdisk hopen

/-- Vertices before the first and after the last boundary index remain
strictly outside, by induction over genuine lattice steps. -/
theorem endpoint_extreme_vertices_outside {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1))
    (hext : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary →
      a ≤ i ∧ i ≤ b)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.closedDisk) :
    (∀ i : Fin (n + 1), i.val < a.val →
      endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk) ∧
    (∀ i : Fin (n + 1), b.val < i.val →
      endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk) := by
  have hsymm : ∀ {u v : Vertex}, latticeAdj u v → latticeAdj v u := by
    intro u v h
    unfold latticeAdj at *
    simpa only [← neg_sub u.1 v.1, ← neg_sub u.2 v.2, Int.natAbs_neg] using h
  have hpre : ∀ k : ℕ, ∀ (hk : k < n + 1), k < a.val →
      endpointVertexPoint (γ.vertices ⟨k, hk⟩) ∉ C.disk.closedDisk := by
    intro k
    induction k with
    | zero =>
      intro hk _
      simpa [γ.start] using hs
    | succ k ih =>
      intro hk hka
      let i : Fin n := ⟨k, by omega⟩
      have hprev := ih (by omega) (by omega)
      have hnot : endpointVertexPoint (γ.vertices i.succ) ∉ C.disk.boundary := by
        intro hm
        have hm' := (hext i.succ hm).1
        change a.val ≤ k + 1 at hm'
        omega
      exact endpoint_outside_step C _ _ (γ.adjacent i) hprev hnot
  have hpost : ∀ d : ℕ, ∀ (hd : d ≤ n), b.val < n - d →
      endpointVertexPoint (γ.vertices ⟨n - d, by omega⟩) ∉ C.disk.closedDisk := by
    intro d
    induction d with
    | zero =>
      intro hd _
      change endpointVertexPoint (γ.vertices ⟨n, by omega⟩) ∉ C.disk.closedDisk
      have hind : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [hind]
      exact ht
    | succ d ih =>
      intro hd hbd
      let i : Fin n := ⟨n - (d + 1), by omega⟩
      have hprev := ih (by omega) (by omega)
      have hnot : endpointVertexPoint (γ.vertices i.castSucc) ∉ C.disk.boundary := by
        intro hm
        have hm' := (hext i.castSucc hm).2
        change n - (d + 1) ≤ b.val at hm'
        omega
      have hprev' : endpointVertexPoint (γ.vertices i.succ) ∉ C.disk.closedDisk := by
        convert hprev using 2
        apply congrArg (fun t : Fin (n + 1) => endpointVertexPoint (γ.vertices t))
        apply Fin.ext
        dsimp [i]
        omega
      exact endpoint_outside_step C _ _ (hsymm (γ.adjacent i)) hprev' hnot
  refine ⟨?_, ?_⟩
  · intro i hi
    exact hpre i.val i.isLt hi
  · intro i hi
    have hh := hpost (n - i.val) (by have := i.isLt; omega) (by have := i.isLt; omega)
    convert hh using 2
    apply congrArg (fun t : Fin (n + 1) => endpointVertexPoint (γ.vertices t))
    apply Fin.ext
    change i.val = n - (n - i.val)
    have := i.isLt
    omega

/-- A genuine crossing cannot be the only boundary vertex when both ends
are outside: its two adjacent off-circle vertices would both be outside,
contradicting the opposite-sides requirement. -/
theorem endpoint_extreme_contacts_distinct {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1))
    (hext : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary →
      a ≤ i ∧ i ≤ b)
    (haB : endpointVertexPoint (γ.vertices a) ∈ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hcontact : ¬ Disjoint (endpointWalkTrace γ) C.disk.boundary)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.closedDisk) :
    a.val < b.val := by
  obtain ⟨hpre, hpost⟩ := endpoint_extreme_vertices_outside γ C a b hext hs ht
  have hab : a.val ≤ b.val := (hext a haB).2
  by_contra hn
  have heq : a.val = b.val := by omega
  obtain ⟨contacts, _, htrue, _, hcover⟩ := hcontacts
  obtain ⟨p, hp⟩ := Set.not_disjoint_iff_nonempty_inter.mp hcontact
  rw [hcover] at hp
  obtain ⟨⟨u, v⟩, huv, _⟩ := hp
  rcases htrue (u, v) huv with ⟨hu, huv', hv, hsection, i, j, hi, hj, hop⟩
  let ui : Fin (n + 1) := ⟨u, by omega⟩
  let vi : Fin (n + 1) := ⟨v, by omega⟩
  have huB : endpointVertexPoint (γ.vertices ui) ∈ C.disk.boundary := by
    apply hsection
    exact Or.inl ⟨ui, by simp [ui], by simpa [ui] using huv', rfl⟩
  have hvB : endpointVertexPoint (γ.vertices vi) ∈ C.disk.boundary := by
    apply hsection
    exact Or.inl ⟨vi, by simpa [vi] using huv', by simp [vi], rfl⟩
  have huMin : a.val ≤ u := (hext ui huB).1
  have hvMax : v ≤ b.val := (hext vi hvB).2
  have hio : endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk := hpre i (by omega)
  have hjo : endpointVertexPoint (γ.vertices j) ∉ C.disk.closedDisk := hpost j (by omega)
  rcases hop with ⟨hin, _⟩ | ⟨hin, _⟩
  · obtain ⟨x, _, hx⟩ := hin
    exact hio ⟨x, hx⟩
  · obtain ⟨x, _, hx⟩ := hin
    exact hjo ⟨x, hx⟩

/-- With both ends outside, the at-most-two true contacts are exactly two,
in chronological order.  The geometric boundary intersection and all
boundary-vertex indices are exactly the corresponding two walk sections. -/
theorem endpoint_two_crossing_sections {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1))
    (hext : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary →
      a ≤ i ∧ i ≤ b)
    (haB : endpointVertexPoint (γ.vertices a) ∈ C.disk.boundary)
    (hbB : endpointVertexPoint (γ.vertices b) ∈ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.closedDisk) :
    ∃ u v : ℕ, a.val ≤ u ∧ u < v ∧ v ≤ b.val ∧
      endpointTrueCrossing C.disk γ a.val u ∧ endpointTrueCrossing C.disk γ v b.val ∧
      endpointWalkTrace γ ∩ C.disk.boundary =
        endpointWalkSection γ a.val u ∪ endpointWalkSection γ v b.val ∧
      ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary ↔
        (a.val ≤ i.val ∧ i.val ≤ u) ∨ (v ≤ i.val ∧ i.val ≤ b.val) := by
  classical
  obtain ⟨hpre, hpost⟩ := endpoint_extreme_vertices_outside γ C a b hext hs ht
  obtain ⟨contacts, hcard, htrue, horder, hcover⟩ := hcontacts
  obtain ⟨⟨u₁, u₂⟩, hu, hua, hau⟩ :=
    (endpoint_boundary_vertex_iff_contact_range γ C contacts htrue hcover a).mp haB
  obtain ⟨⟨v₁, v₂⟩, hv, hvb, hbv⟩ :=
    (endpoint_boundary_vertex_iff_contact_range γ C contacts htrue hcover b).mp hbB
  have hucross := htrue (u₁, u₂) hu
  have hvcross := htrue (v₁, v₂) hv
  have hub : endpointVertexPoint (γ.vertices ⟨u₁, by have := hucross.2.2.1; omega⟩) ∈
      C.disk.boundary := by
    apply hucross.2.2.2.1
    exact Or.inl ⟨⟨u₁, by have := hucross.2.2.1; omega⟩, le_rfl,
      hucross.2.1, rfl⟩
  have hvb' : endpointVertexPoint (γ.vertices ⟨v₂, by have := hvcross.2.2.1; omega⟩) ∈
      C.disk.boundary := by
    apply hvcross.2.2.2.1
    exact Or.inl ⟨⟨v₂, by have := hvcross.2.2.1; omega⟩, hvcross.2.1, le_rfl, rfl⟩
  have hau1 : a.val ≤ u₁ := (hext ⟨u₁, by have := hucross.2.2.1; omega⟩ hub).1
  have hv2b : v₂ ≤ b.val := (hext ⟨v₂, by have := hvcross.2.2.1; omega⟩ hvb').2
  have hfirst : u₁ = a.val := by omega
  have hlast : v₂ = b.val := by omega
  have hab : a.val ≤ b.val := (hext a haB).2
  have hne : (u₁, u₂) ≠ (v₁, v₂) := by
    intro heq
    have h1 : u₁ = v₁ := congrArg Prod.fst heq
    have h2 : u₂ = v₂ := congrArg Prod.snd heq
    obtain ⟨i, j, hi, hj, hop⟩ := hucross.2.2.2.2
    have hiout := hpre i (by omega)
    have hjout := hpost j (by omega)
    rcases hop with ⟨hin, _⟩ | ⟨hin, _⟩
    · obtain ⟨x, _, hx⟩ := hin
      exact hiout ⟨x, hx⟩
    · obtain ⟨x, _, hx⟩ := hin
      exact hjout ⟨x, hx⟩
  have hu_lt_v : u₂ < v₁ := by
    rcases horder (u₁, u₂) hu (v₁, v₂) hv hne with h | h
    · exact h
    · omega
  have hpairsub : ({(u₁, u₂), (v₁, v₂)} : Finset (ℕ × ℕ)) ⊆ contacts := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hpairs_card : ({(u₁, u₂), (v₁, v₂)} : Finset (ℕ × ℕ)).card = 2 := by
    simp [hne]
  have hpairs : contacts = {(u₁, u₂), (v₁, v₂)} := by
    symm
    apply Finset.eq_of_subset_of_card_le hpairsub
    rw [hpairs_card]
    exact hcard
  refine ⟨u₂, v₁, ?_, hu_lt_v, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hfirst] using hucross.2.1
  · simpa [hlast] using hvcross.2.1
  · simpa [hfirst] using hucross
  · simpa [hlast] using hvcross
  · rw [hcover, hpairs]
    ext p
    simp only [Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
    constructor
    · rintro ⟨ab, (rfl | rfl), hp⟩
      · simpa [hfirst] using Or.inl hp
      · simpa [hlast] using Or.inr hp
    · rintro (hp | hp)
      · exact ⟨(u₁, u₂), Or.inl rfl, by simpa [hfirst] using hp⟩
      · exact ⟨(v₁, v₂), Or.inr rfl, by simpa [hlast] using hp⟩
  · intro i
    rw [endpoint_boundary_vertex_iff_contact_range γ C contacts htrue hcover, hpairs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ab, (rfl | rfl), hlo, hhi⟩
      · exact Or.inl ⟨by simpa [hfirst] using hlo, hhi⟩
      · exact Or.inr ⟨hlo, by simpa [hlast] using hhi⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
      · exact ⟨(u₁, u₂), Or.inl rfl, by simpa [hfirst] using hlo, hhi⟩
      · exact ⟨(v₁, v₂), Or.inr rfl, hlo, by simpa [hlast] using hhi⟩

/-- The vertices strictly between the two true contacts are inside.  This
establishes the middle-side induction independently of the boundary-interface
edges, whose full traces require a separate lattice intersection lemma. -/
theorem endpoint_between_crossings_inside {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1)) (u v : ℕ)
    (huv : u < v) (hvb : v ≤ b.val)
    (hfirst : endpointTrueCrossing C.disk γ a.val u)
    (hrange : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary ↔
      (a.val ≤ i.val ∧ i.val ≤ u) ∨ (v ≤ i.val ∧ i.val ≤ b.val))
    (hpre : ∀ i : Fin (n + 1), i.val < a.val →
      endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk) :
    u + 1 < v ∧ ∀ i : Fin (n + 1), u < i.val → i.val < v →
      endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk := by
  rcases hfirst with ⟨_, _, hun, _, i, j, hi, hj, hop⟩
  have hio := hpre i (by omega)
  have hjin : endpointVertexPoint (γ.vertices j) ∈ C.disk.openDisk := by
    rcases hop with ⟨hin, _⟩ | ⟨hin, _⟩
    · obtain ⟨x, _, hx⟩ := hin
      exact (hio ⟨x, hx⟩).elim
    · exact hin
  have hjnot : endpointVertexPoint (γ.vertices j) ∉ C.disk.boundary := by
    rw [C.disk.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 hjin
  have hgap : u + 1 < v := by
    by_contra hh
    apply hjnot
    apply (hrange j).mpr
    right
    constructor <;> omega
  have hstate : ∀ k : ℕ, ∀ (hk : k < n + 1), u < k → k < v →
      endpointVertexPoint (γ.vertices ⟨k, hk⟩) ∈ C.disk.openDisk := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hlow hhigh
      by_cases hbase : k = u + 1
      · have heq : (⟨k, hk⟩ : Fin (n + 1)) = j := Fin.ext (by change k = j.val; omega)
        rw [heq]
        exact hjin
      · let t : Fin n := ⟨k - 1, by omega⟩
        have hprev := ih (k - 1) (by omega) (by omega) (by omega) (by omega)
        have hprev' : endpointVertexPoint (γ.vertices t.castSucc) ∈ C.disk.openDisk := by
          convert hprev using 2
          apply congrArg γ.vertices
          apply Fin.ext
          rfl
        have hnot : endpointVertexPoint (γ.vertices t.succ) ∉ C.disk.boundary := by
          intro hB
          have hr := (hrange t.succ).mp hB
          have hval : t.succ.val = k := by dsimp [t]; omega
          rcases hr with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
        have hseg := endpoint_inside_segment C _ _ (γ.adjacent t) hprev' hnot
        have hcurr := hseg (right_mem_segment ℝ _ _)
        convert hcurr using 2
        apply congrArg γ.vertices
        apply Fin.ext
        dsimp [t]
        omega
  refine ⟨hgap, ?_⟩
  intro t ht ht'
  exact hstate t.val t.isLt ht ht'

/-- The two contact-to-interior lattice steps have complete traces in the
closed disk, once the stated unit-edge boundary-intersection fact is supplied. -/
theorem endpoint_interface_edges_of_lattice_unique {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1)) (u v : ℕ)
    (hgap : u + 1 < v)
    (hfirst : endpointTrueCrossing C.disk γ a.val u)
    (hsecond : endpointTrueCrossing C.disk γ v b.val)
    (hin : ∀ i : Fin (n + 1), u < i.val → i.val < v →
      endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk)
    (hunique : ∀ (x y : Vertex), latticeAdj x y →
      endpointVertexPoint x ∈ C.disk.boundary → endpointVertexPoint y ∉ C.disk.boundary →
      ∀ p ∈ segment ℝ (endpointVertexPoint x) (endpointVertexPoint y),
        p ∈ C.disk.boundary → p = endpointVertexPoint x) :
    (∀ i : Fin n, i.val = u →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) ∧
    (∀ i : Fin n, i.val + 1 = v →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) := by
  have hsymm : ∀ {x y : Vertex}, latticeAdj x y → latticeAdj y x := by
    intro x y h
    unfold latticeAdj at *
    simpa only [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, Int.natAbs_neg] using h
  constructor
  · intro i hi
    have hB : endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.boundary := by
      apply hfirst.2.2.2.1
      exact Or.inl ⟨i.castSucc, by simpa [hi] using hfirst.2.1, by simp [hi], rfl⟩
    have hI : endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk :=
      hin i.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
    have hnot : endpointVertexPoint (γ.vertices i.succ) ∉ C.disk.boundary := by
      rw [C.disk.boundary_eq_closed_sdiff_open]
      exact fun h => h.2 hI
    have hne : endpointVertexPoint (γ.vertices i.castSucc) ≠
        endpointVertexPoint (γ.vertices i.succ) := by
      intro he
      apply hnot
      rw [← he]
      exact hB
    rw [endpoint_edge_trace_adjacent]
    exact endpoint_segment_closed_of_unique_contact C.disk _ _ hne hI
      (hunique _ _ (γ.adjacent i) hB hnot)
  · intro i hi
    have hB : endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.boundary := by
      apply hsecond.2.2.2.1
      exact Or.inl ⟨i.succ, by simp [hi], by simpa [hi] using hsecond.2.1, rfl⟩
    have hI : endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.openDisk :=
      hin i.castSucc (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega)
    have hnot : endpointVertexPoint (γ.vertices i.castSucc) ∉ C.disk.boundary := by
      rw [C.disk.boundary_eq_closed_sdiff_open]
      exact fun h => h.2 hI
    have hne : endpointVertexPoint (γ.vertices i.succ) ≠
        endpointVertexPoint (γ.vertices i.castSucc) := by
      intro he
      apply hnot
      rw [← he]
      exact hB
    rw [endpoint_edge_trace_adjacent, segment_symm]
    exact endpoint_segment_closed_of_unique_contact C.disk _ _ hne hI
      (hunique _ _ (hsymm (γ.adjacent i)) hB hnot)

/-- Every intermediate original edge lies in the closed disk once the two
single boundary--interior interface edges are known to do so.  Contact edges
are on the circle and all other edges lie strictly inside. -/
theorem endpoint_middle_edges_of_interfaces {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1)) (u v : ℕ)
    (hgap : u + 1 < v)
    (hfirst : endpointTrueCrossing C.disk γ a.val u)
    (hsecond : endpointTrueCrossing C.disk γ v b.val)
    (hin : ∀ i : Fin (n + 1), u < i.val → i.val < v →
      endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk)
    (hleft : ∀ i : Fin n, i.val = u →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk)
    (hright : ∀ i : Fin n, i.val + 1 = v →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) :
    ∀ i : Fin n, a.val ≤ i.val → i.val < b.val →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk := by
  intro i hai hib
  by_cases hfirstedge : i.val < u
  · rw [endpoint_edge_trace_adjacent]
    intro p hp
    have hB : p ∈ C.disk.boundary := hfirst.2.2.2.1 (Or.inr ⟨i, hai, hfirstedge, hp⟩)
    obtain ⟨x, _, hx⟩ := hB
    exact ⟨x, hx⟩
  by_cases hsecondedge : v ≤ i.val
  · rw [endpoint_edge_trace_adjacent]
    intro p hp
    have hB : p ∈ C.disk.boundary := hsecond.2.2.2.1 (Or.inr ⟨i, hsecondedge, hib, hp⟩)
    obtain ⟨x, _, hx⟩ := hB
    exact ⟨x, hx⟩
  by_cases heqleft : i.val = u
  · exact hleft i heqleft
  by_cases heqright : i.val + 1 = v
  · exact hright i heqright
  have hstart : endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.openDisk :=
    hin i.castSucc (by simp only [Fin.val_castSucc]; omega)
      (by simp only [Fin.val_castSucc]; omega)
  have hfinish : endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk :=
    hin i.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
  have hfinishB : endpointVertexPoint (γ.vertices i.succ) ∉ C.disk.boundary := by
    rw [C.disk.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 hfinish
  have hseg := endpoint_inside_segment C _ _ (γ.adjacent i) hstart hfinishB
  rw [endpoint_edge_trace_adjacent]
  intro p hp
  obtain ⟨x, _, hx⟩ := hseg hp
  exact ⟨x, hx⟩

/-- Every retained edge has an outside point, including edges that touch the
circle at one endpoint. -/
theorem endpoint_extreme_tails_outside {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1))
    (hext : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary →
      a ≤ i ∧ i ≤ b)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.closedDisk) :
    ∀ i : Fin n, i.val < a.val ∨ b.val ≤ i.val →
      ∃ p ∈ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)), p ∉ C.disk.closedDisk := by
  obtain ⟨hpre, hpost⟩ := endpoint_extreme_vertices_outside γ C a b hext hs ht
  intro i hi
  rw [endpoint_edge_trace_adjacent]
  rcases hi with hi | hi
  · exact ⟨endpointVertexPoint (γ.vertices i.castSucc), left_mem_segment ℝ _ _, hpre i.castSucc hi⟩
  · exact ⟨endpointVertexPoint (γ.vertices i.succ), right_mem_segment ℝ _ _,
      hpost i.succ (by simp only [Fin.val_succ]; omega)⟩

/-- Boundary-index extremality supplies precisely the two local join conditions
for the open-arc construction. -/
theorem endpoint_circle_arc_reconnect_of_extremes (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (hCopen : C.isOpen ω)
    (a b : Fin (n + 1)) (hab : a.val < b.val)
    (haB : endpointVertexPoint (γ.vertices a) ∈ C.disk.boundary)
    (hbB : endpointVertexPoint (γ.vertices b) ∈ C.disk.boundary)
    (hext : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary →
      a ≤ i ∧ i ≤ b)
    (houter : ∀ i : Fin n, i.val < a.val ∨ b.val ≤ i.val →
      ∃ p ∈ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)), p ∉ C.disk.closedDisk)
    (hinner : ∀ i : Fin n, a.val ≤ i.val → i.val < b.val →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  have ha : a.val ≤ n := by have := a.isLt; omega
  have hb : b.val ≤ n := by have := b.isLt; omega
  have hpre : ∀ i : Fin (a.val + 1),
      endpointVertexPoint ((sawPrefix γ ha).vertices i) ∈ C.disk.boundary →
        i = Fin.last a.val := by
    intro i hi
    have hi' : endpointVertexPoint (γ.vertices (i.castLE (by omega))) ∈ C.disk.boundary := hi
    have h := (hext (i.castLE (by omega)) hi').1
    apply Fin.ext
    simp only [Fin.val_last]
    have := i.isLt
    change a.val ≤ i.val at h
    omega
  have hpost : ∀ i : Fin (n - b.val + 1),
      endpointVertexPoint ((endpoint_saw_suffix γ b.val hb).vertices i) ∈ C.disk.boundary →
        i = 0 := by
    intro i hi
    have hi' : endpointVertexPoint (γ.vertices ⟨b.val + i.val, by have := i.isLt; omega⟩) ∈
        C.disk.boundary := hi
    have h := (hext ⟨b.val + i.val, by have := i.isLt; omega⟩ hi').2
    apply Fin.ext
    change i.val = 0
    change b.val + i.val ≤ b.val at h
    omega
  exact endpoint_circle_arc_reconnect ω γ C hCopen a.val b.val ha hb hab haB hbB
    hpre hpost houter hinner

/-- Keeping the input is valid whenever all its disk-contained edges are open. -/
theorem endpoint_keep_of_disk_edges_open (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hopen : ∀ e ∈ walkEdges γ, endpointEdgeTrace e ⊆ C.disk.closedDisk → ω e = true) :
    EndpointReconnection ω γ C := by
  refine ⟨n, γ, ?_, hopen, ?_⟩
  · intro e _; rfl
  · intro e he; rcases he with ⟨he, hn⟩ | ⟨he, hn⟩ <;> exact (hn he).elim

#print axioms endpoint_lattice_circle_unique
#print axioms endpoint_interface_edges_of_lattice_unique
#print axioms endpoint_segment_closed_of_unique_contact
#print axioms endpoint_middle_edges_of_interfaces
#print axioms endpoint_inside_of_avoids_boundary
#print axioms endpoint_inside_segment
#print axioms endpoint_between_crossings_inside
#print axioms endpoint_two_crossing_sections
#print axioms endpoint_vertex_on_section_index
#print axioms endpoint_boundary_vertex_iff_contact_range
#print axioms endpoint_extreme_vertices_outside
#print axioms endpoint_extreme_contacts_distinct
#print axioms endpoint_outside_step
#print axioms endpoint_extreme_tails_outside
#print axioms endpoint_boundary_vertex_of_crossings
#print axioms endpoint_boundary_extremes
#print axioms endpoint_circle_arc_reconnect_of_extremes
#print axioms endpoint_circle_arc_reconnect
#print axioms endpoint_arc_reconnect
#print axioms endpoint_keep_of_disk_edges_open
#print axioms endpoint_saw_tails_disjoint
#print axioms endpoint_saw_arc_joins
#print axioms endpoint_jordan_disk_closed
#print axioms endpoint_outside_of_avoids_boundary
#print axioms endpoint_keep_of_no_boundary
#print axioms endpoint_walk_trace_preconnected
#print axioms endpoint_splice_reconnect
#print axioms endpoint_saw_splice
#print axioms endpoint_saw_prefix_edges
#print axioms endpoint_edge_trace_nonempty
#print axioms endpoint_reconnection_of_changes
#print axioms endpoint_edge_trace_adjacent
#print axioms endpoint_walk_edge_trace_subset
#print axioms endpoint_keep_of_trace_outside
#print axioms endpoint_keep_of_no_internal_edges
#print axioms endpoint_saw_concat
#print axioms endpoint_saw_suffix
#print axioms endpoint_saw_suffix_edges

/-- Lemma 4.3, both endpoints outside: join the two exterior pieces by one
circle arc (or keep the input if it never enters). -/
theorem endpoint_reconnect_oo (ω : Environment) (s : Vertex) (n : ℕ)
    (γ : SAW s n) (C : EndpointLatticeCircle) (hCopen : C.isOpen ω)
    (hstart : endpointVertexPoint (γ.vertices 0) ∉ C.disk.boundary)
    (hfinish : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  by_cases hkeep : ∀ e ∈ walkEdges γ,
      endpointEdgeTrace e ⊆ C.disk.closedDisk → ω e = true
  · exact endpoint_keep_of_disk_edges_open ω γ C hkeep
  · by_cases hzero : Disjoint (endpointWalkTrace γ) C.disk.boundary
    · exact endpoint_keep_of_no_boundary ω γ C C.disk.frontier_closedDisk_subset_boundary hzero hs
    · obtain ⟨a, b, _, haB, hbB, hext⟩ := endpoint_boundary_extremes γ C
        (endpoint_boundary_vertex_of_crossings γ C hcontacts hzero)
      have houter := endpoint_extreme_tails_outside γ C a b hext hs ht
      have hlt := endpoint_extreme_contacts_distinct γ C a b hext haB hcontacts hzero hs ht
      obtain ⟨u, v, _, huv, hvb, hfirst, hsecond, _, hrange⟩ :=
        endpoint_two_crossing_sections γ C a b hext haB hbB hcontacts hs ht
      obtain ⟨hpre, _⟩ := endpoint_extreme_vertices_outside γ C a b hext hs ht
      obtain ⟨hgap, hin⟩ := endpoint_between_crossings_inside γ C a b u v huv hvb
        hfirst hrange hpre
      have hinterfaces := endpoint_interface_edges_of_lattice_unique γ C a b u v hgap
        hfirst hsecond hin (endpoint_lattice_circle_unique C)
      have hmiddle := endpoint_middle_edges_of_interfaces γ C a b u v hgap hfirst hsecond
        hin hinterfaces.1 hinterfaces.2
      exact endpoint_circle_arc_reconnect_of_extremes ω γ C hCopen a b hlt haB hbB
        hext houter hmiddle

end Q23.Repair

#print axioms Q23.Repair.endpoint_reconnect_oo
