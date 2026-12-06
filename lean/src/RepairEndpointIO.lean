import RepairEndpointReconnectionData
import RepairInsideStep
import RepairCircleArc

namespace Q23.Repair

noncomputable section

open Set

/-- The actual edge at a specified step of a self-avoiding walk. -/
private def ioStep {s : Vertex} {n : ℕ} (p : SAW s n) (i : Fin n) : Edge :=
  edgeOfAdjacent (p.vertices i.castSucc) (p.vertices i.succ) (p.adjacent i)

private theorem io_mem_walkEdges {s : Vertex} {n : ℕ} (p : SAW s n) (e : Edge) :
    e ∈ walkEdges p ↔ ∃ i : Fin n, ioStep p i = e := by
  simp [walkEdges, ioStep]

private theorem io_edge_congr (x y x' y' : Vertex)
    (h : latticeAdj x y) (h' : latticeAdj x' y') (hx : x = x') (hy : y = y') :
    edgeOfAdjacent x y h = edgeOfAdjacent x' y' h' := by
  subst x'
  subst y'
  rfl

/-- Transport a walk across an equality of its root, without changing any
vertex, step, or edge. -/
private def ioRebase {s t : Vertex} {n : ℕ} (p : SAW s n) (h : s = t) : SAW t n :=
  ⟨p.vertices, p.start.trans h, p.adjacent, p.injective⟩

private theorem ioRebase_edges {s t : Vertex} {n : ℕ} (p : SAW s n) (h : s = t) :
    walkEdges (ioRebase p h) = walkEdges p := by
  rfl

/-- Cut an actual rooted SAW at a vertex, retaining its initial segment. -/
private def ioPrefix {s : Vertex} {n : ℕ} (p : SAW s n) (k : ℕ) (hk : k ≤ n) : SAW s k where
  vertices i := p.vertices (i.castLE (by omega))
  start := by simpa using p.start
  adjacent i := by
    have h := p.adjacent (i.castLE hk)
    simpa using h
  injective := by
    intro i j h
    exact Fin.castLE_injective _ (p.injective h)

/-- Cut an actual SAW at a vertex, retaining its terminal segment. -/
private def ioSuffix {s : Vertex} {n : ℕ} (p : SAW s n) (k : ℕ) (hk : k ≤ n) :
    SAW (p.vertices ⟨k, by omega⟩) (n - k) where
  vertices i := p.vertices ⟨k + i.val, by omega⟩
  start := by congr 1
  adjacent i := by
    have h := p.adjacent ⟨k + i.val, by omega⟩
    simpa [Nat.add_assoc] using h
  injective := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val (p.injective h)
    simp only at hh
    omega

private theorem ioPrefix_step {s : Vertex} {n : ℕ} (p : SAW s n)
    (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    ioStep (ioPrefix p k hk) i = ioStep p (i.castLE hk) := by
  dsimp only [ioStep, ioPrefix]
  apply io_edge_congr <;> apply congrArg p.vertices <;> apply Fin.ext <;> rfl

private theorem ioSuffix_step {s : Vertex} {n : ℕ} (p : SAW s n)
    (k : ℕ) (hk : k ≤ n) (i : Fin (n - k)) :
    ioStep (ioSuffix p k hk) i = ioStep p ⟨k + i.val, by omega⟩ := by
  dsimp only [ioStep, ioSuffix]
  apply io_edge_congr <;> apply congrArg p.vertices <;> apply Fin.ext <;> simp [Nat.add_assoc]

private theorem ioPrefix_edges {s : Vertex} {n : ℕ} (p : SAW s n)
    (k : ℕ) (hk : k ≤ n) (e : Edge) :
    e ∈ walkEdges (ioPrefix p k hk) ↔
      ∃ i : Fin n, i.val < k ∧ ioStep p i = e := by
  rw [io_mem_walkEdges]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.castLE hk, i.isLt, (ioPrefix_step p k hk i).symm⟩
  · rintro ⟨i, hi, he⟩
    let j : Fin k := ⟨i.val, hi⟩
    refine ⟨j, ?_⟩
    rw [ioPrefix_step]
    have : j.castLE hk = i := Fin.ext rfl
    simpa only [this] using he

private theorem ioSuffix_edges {s : Vertex} {n : ℕ} (p : SAW s n)
    (k : ℕ) (hk : k ≤ n) (e : Edge) :
    e ∈ walkEdges (ioSuffix p k hk) ↔
      ∃ i : Fin n, k ≤ i.val ∧ ioStep p i = e := by
  rw [io_mem_walkEdges]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨k + i.val, by omega⟩, by change k ≤ k + i.val; omega,
      (ioSuffix_step p k hk i).symm⟩
  · rintro ⟨i, hi, he⟩
    let j : Fin (n - k) := ⟨i.val - k, by omega⟩
    refine ⟨j, ?_⟩
    rw [ioSuffix_step]
    have : (⟨k + j.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
    simpa only [this] using he

/-- Concatenate actual self-avoiding lattice walks, with exact edge support.
Only their common join may be shared. The statement includes zero-step walks. -/
private theorem io_concat {s : Vertex} {a b : ℕ} (p : SAW s a)
    (q : SAW (p.vertices (Fin.last a)) b)
    (hdisj : ∀ i : Fin a, ∀ j : Fin (b + 1), p.vertices i.castSucc ≠ q.vertices j) :
    ∃ r : SAW s (a + b),
      r.vertices (Fin.last (a + b)) = q.vertices (Fin.last b) ∧
      Set.range r.vertices = Set.range p.vertices ∪ Set.range q.vertices ∧
      ∀ e : Edge, e ∈ walkEdges r ↔ e ∈ walkEdges p ∨ e ∈ walkEdges q := by
  let v : Fin (a + b + 1) → Vertex :=
    Fin.append (m := a) (n := b + 1) (fun i : Fin a => p.vertices i.castSucc) q.vertices
  have vl (i : Fin (a + 1)) : v (i.castLE (by omega)) = p.vertices i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change v (Fin.natAdd a (0 : Fin (b + 1))) = p.vertices (Fin.last a)
      simpa [v] using q.start
    · change v (Fin.castAdd (b + 1) k) = p.vertices k.castSucc
      simp [v]
  have vr (i : Fin (b + 1)) : v (Fin.natAdd a i) = q.vertices i := by
    simp [v]
  have vinj : Function.Injective v := by
    apply (Fin.append_injective_iff (m := a) (n := b + 1)).mpr
    refine ⟨?_, q.injective, ?_⟩
    · intro i j h
      exact Fin.castSucc_injective _ (p.injective h)
    · exact hdisj
  have vadj : ∀ i : Fin (a + b), latticeAdj (v i.castSucc) (v i.succ) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      have h0 : (Fin.castAdd b k).castSucc = k.castSucc.castLE (by omega) := Fin.ext rfl
      have h1 : (Fin.castAdd b k).succ = k.succ.castLE (by omega) := Fin.ext rfl
      rw [h0, h1, vl, vl]
      exact p.adjacent k
    · intro k
      have h0 : (Fin.natAdd a k).castSucc = Fin.natAdd a k.castSucc := Fin.ext rfl
      have h1 : (Fin.natAdd a k).succ = Fin.natAdd a k.succ := Fin.ext (by simp; omega)
      rw [h0, h1, vr, vr]
      exact q.adjacent k
  let r : SAW s (a + b) := ⟨v, by simpa [p.start] using vl 0, vadj, vinj⟩
  have hstepL (i : Fin a) : ioStep r (Fin.castAdd b i) = ioStep p i := by
    apply io_edge_congr
    · change v (Fin.castAdd b i).castSucc = p.vertices i.castSucc
      have h0 : (Fin.castAdd b i).castSucc = i.castSucc.castLE (by omega) := Fin.ext rfl
      simpa only [h0] using vl i.castSucc
    · change v (Fin.castAdd b i).succ = p.vertices i.succ
      have h1 : (Fin.castAdd b i).succ = i.succ.castLE (by omega) := Fin.ext rfl
      simpa only [h1] using vl i.succ
  have hstepR (i : Fin b) : ioStep r (Fin.natAdd a i) = ioStep q i := by
    apply io_edge_congr
    · change v (Fin.natAdd a i).castSucc = q.vertices i.castSucc
      have h0 : (Fin.natAdd a i).castSucc = Fin.natAdd a i.castSucc := Fin.ext rfl
      simpa only [h0] using vr i.castSucc
    · change v (Fin.natAdd a i).succ = q.vertices i.succ
      have h1 : (Fin.natAdd a i).succ = Fin.natAdd a i.succ := Fin.ext (by simp; omega)
      simpa only [h1] using vr i.succ
  refine ⟨r, ?_, ?_, ?_⟩
  · change v (Fin.last (a + b)) = q.vertices (Fin.last b)
    simpa using vr (Fin.last b)
  · change Set.range v = Set.range p.vertices ∪ Set.range q.vertices
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (m := a) (n := b + 1) ?_ ?_ i
      · intro k; exact Or.inl ⟨k.castSucc, by simp [v]⟩
      · intro k; exact Or.inr ⟨k, (vr k).symm⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i.castLE (by omega), (vl i).trans hi⟩
      · exact ⟨Fin.natAdd a i, (vr i).trans hi⟩
  · intro e
    simp only [io_mem_walkEdges]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.addCases ?_ ?_ i
      · intro j hi; exact Or.inl ⟨j, (hstepL j).symm.trans hi⟩
      · intro j hi; exact Or.inr ⟨j, (hstepR j).symm.trans hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd b i, (hstepL i).trans hi⟩
      · exact ⟨Fin.natAdd a i, (hstepR i).trans hi⟩

/-- The disk's strict interior and boundary are disjoint, directly from the
injective disk parameterization. -/
private theorem io_open_ne_boundary (D : JordanDisk) {x : Plane}
    (hx : x ∈ D.openDisk) : x ∉ D.boundary := by
  rintro ⟨u, hu, hux⟩
  obtain ⟨v, hv, hvx⟩ := hx
  have huv : u = v := D.injective (hux.trans hvx.symm)
  subst u
  dsimp [unitCircle] at hu
  dsimp [unitOpenDisk] at hv
  linarith

private theorem io_open_subset_closed (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rintro x ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

private theorem io_boundary_subset_closed (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
  rintro x ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

/-- The straight lattice-vertex embedding is injective. -/
private theorem io_vertexPoint_injective : Function.Injective endpointVertexPoint := by
  intro x y h
  cases x with
  | mk x₁ x₂ =>
    cases y with
    | mk y₁ y₂ =>
      simp only [endpointVertexPoint, Prod.mk.injEq, Int.cast_inj] at h
      simp only [h.1, h.2]

/-- If a lattice vertex on a unit step must be an endpoint, a vertex lying in
an actual walk section has an index in that section. This also handles a vertex
meeting a section edge without assuming it was written as a vertex term. -/
private theorem io_section_vertex_index {s : Vertex} {n : ℕ} (γ : SAW s n)
    (hvertex : ∀ (x a b : Vertex) (h : latticeAdj a b),
      endpointVertexPoint x ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b) →
      x = a ∨ x = b)
    (a b : ℕ) (j : Fin (n + 1))
    (hj : endpointVertexPoint (γ.vertices j) ∈ endpointWalkSection γ a b) :
    a ≤ j.val ∧ j.val ≤ b := by
  rcases hj with ⟨i, hia, hib, hp⟩ | ⟨i, hia, hib, hp⟩
  · have heq : j = i := γ.injective (io_vertexPoint_injective hp)
    simpa only [heq] using And.intro hia hib
  · rcases hvertex (γ.vertices j) _ _ (γ.adjacent i) hp with h | h
    · have heq : j = i.castSucc := γ.injective h
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castSucc] at hv
      omega
    · have heq : j = i.succ := γ.injective h
      have hv := congrArg Fin.val heq
      simp only [Fin.val_succ] at hv
      omega

/-- Extract exact boundary-index intervals from the original *continuous*
walk/circle intersection, using the genuine crossing-section hypotheses. -/
private theorem io_contacts_marker {s : Vertex} {n : ℕ} (γ : SAW s n)
    (D : JordanDisk) (S : Finset (ℕ × ℕ))
    (hvertex : ∀ (x a b : Vertex) (h : latticeAdj a b),
      endpointVertexPoint x ∈ segment ℝ (endpointVertexPoint a) (endpointVertexPoint b) →
      x = a ∨ x = b)
    (hvalid : ∀ p ∈ S, endpointTrueCrossing D γ p.1 p.2)
    (htrace : endpointWalkTrace γ ∩ D.boundary =
      {p | ∃ ab ∈ S, p ∈ endpointWalkSection γ ab.1 ab.2}) :
    ∀ j : Fin (n + 1), endpointVertexPoint (γ.vertices j) ∈ D.boundary ↔
      ∃ p ∈ S, p.1 ≤ j.val ∧ j.val ≤ p.2 := by
  intro j
  constructor
  · intro hj
    have hw : endpointVertexPoint (γ.vertices j) ∈ endpointWalkTrace γ := by
      left
      exact ⟨j, by omega, by have := j.isLt; omega, rfl⟩
    have hi : endpointVertexPoint (γ.vertices j) ∈
        {p | ∃ ab ∈ S, p ∈ endpointWalkSection γ ab.1 ab.2} := by
      rw [← htrace]
      exact ⟨hw, hj⟩
    obtain ⟨p, hp, hs⟩ := hi
    exact ⟨p, hp, io_section_vertex_index γ hvertex p.1 p.2 j hs⟩
  · rintro ⟨p, hp, hpa, hpb⟩
    have hv := hvalid p hp
    apply hv.2.2.2.1
    left
    exact ⟨j, hpa, hpb, rfl⟩

/-- A discrete side is constant across a boundary-free index interval. -/
private theorem io_side_constant (B O : ℕ → Prop) (n : ℕ)
    (hstep : ∀ i, i < n → ¬ B i → ¬ B (i + 1) → (O i ↔ O (i + 1))) :
    ∀ l r, l ≤ r → r ≤ n → (∀ i, l ≤ i → i ≤ r → ¬ B i) → (O l ↔ O r) := by
  intro l r
  induction r generalizing l with
  | zero =>
    intro hl hr hf
    have : l = 0 := by omega
    subst l
    rfl
  | succ r ih =>
    intro hl hr hf
    by_cases heq : l = r + 1
    · subst l
      rfl
    · have hlr : l ≤ r := by omega
      have hprev := ih l hlr (by omega) (by
        intro i hi hir
        exact hf i hi (by omega))
      have hnext := hstep r (by omega) (hf r hlr (by omega))
        (hf (r + 1) hl (by omega))
      exact hprev.trans hnext

/-- Two genuine ordered contacts cannot connect an inside start to an outside
finish when there are no other contacts. This is a finite-index argument, with
no lattice or planar-separation assumptions hidden in it. -/
private theorem io_two_crossings_impossible (B O : ℕ → Prop) (n a b c d : ℕ)
    (hstep : ∀ i, i < n → ¬ B i → ¬ B (i + 1) → (O i ↔ O (i + 1)))
    (hstart : ¬ O 0) (hfinish : O n)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hd : d < n)
    (hcover : ∀ i, B i → (a ≤ i ∧ i ≤ b) ∨ (c ≤ i ∧ i ≤ d))
    (hcontactc : B c) (haftera : ¬ B (b + 1))
    (hflipa : O (a - 1) ↔ ¬ O (b + 1))
    (hflipc : O (c - 1) ↔ ¬ O (d + 1)) : False := by
  have hgap : b + 1 < c := by
    by_contra hg
    have hc : c = b + 1 := by omega
    exact haftera (by simpa only [← hc] using hcontactc)
  have hfree0 : ∀ i, 0 ≤ i → i ≤ a - 1 → ¬ B i := by
    intro i _ hi hb
    rcases hcover i hb with h | h <;> omega
  have hfree1 : ∀ i, b + 1 ≤ i → i ≤ c - 1 → ¬ B i := by
    intro i hl hr hi
    rcases hcover i hi with h | h <;> omega
  have hfree2 : ∀ i, d + 1 ≤ i → i ≤ n → ¬ B i := by
    intro i hl hr hi
    rcases hcover i hi with h | h <;> omega
  have hs0 := io_side_constant B O n hstep 0 (a - 1) (by omega) (by omega) hfree0
  have hsa : ¬ O (a - 1) := fun h => hstart (hs0.mpr h)
  have hsb : O (b + 1) := by
    by_contra h
    exact hsa (hflipa.mpr h)
  have hs1 := io_side_constant B O n hstep (b + 1) (c - 1) (by omega) (by omega) hfree1
  have hsc : O (c - 1) := hs1.mp hsb
  have hsd : ¬ O (d + 1) := hflipc.mp hsc
  have hs2 := io_side_constant B O n hstep (d + 1) n (by omega) (by omega) hfree2
  exact hsd (hs2.mpr hfinish)

/-- With at most two disjoint genuine contact intervals, opposite endpoint
sides force exactly one contact and determine the side at every other index. -/
private theorem io_unique_contact (B O : ℕ → Prop) (n : ℕ)
    (S : Finset (ℕ × ℕ)) (hcard : S.card ≤ 2)
    (hmarker : ∀ i, B i ↔ ∃ p ∈ S, p.1 ≤ i ∧ i ≤ p.2)
    (hvalid : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < n ∧
      ¬ B (p.1 - 1) ∧ ¬ B (p.2 + 1) ∧ (O (p.1 - 1) ↔ ¬ O (p.2 + 1)))
    (hdisjoint : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 < q.1 ∨ q.2 < p.1)
    (hstep : ∀ i, i < n → ¬ B i → ¬ B (i + 1) → (O i ↔ O (i + 1)))
    (hstart : ¬ O 0) (hfinish : O n) :
    ∃ p ∈ S, S = {p} ∧
      (∀ i, i < p.1 → ¬ B i ∧ ¬ O i) ∧
      (∀ i, p.2 < i → i ≤ n → ¬ B i ∧ O i) := by
  classical
  have hnonempty : S.Nonempty := by
    by_contra hn
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hfree : ∀ i, 0 ≤ i → i ≤ n → ¬ B i := by
      intro i _ _ hi
      obtain ⟨p, hp, _⟩ := (hmarker i).mp hi
      simpa [hempty] using hp
    exact hstart ((io_side_constant B O n hstep 0 n (by omega) (by omega) hfree).mpr hfinish)
  obtain ⟨p, hp⟩ := hnonempty
  have hunique : ∀ q ∈ S, q = p := by
    intro q hq
    by_contra hne
    have hpq : p ≠ q := Ne.symm hne
    have hsub : ({p, q} : Finset (ℕ × ℕ)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpairs : ({p, q} : Finset (ℕ × ℕ)).card = 2 := Finset.card_pair hpq
    have hS : S = {p, q} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hcover : ∀ i, B i → (p.1 ≤ i ∧ i ≤ p.2) ∨ (q.1 ≤ i ∧ i ≤ q.2) := by
      intro i hi
      obtain ⟨t, ht, ht1, ht2⟩ := (hmarker i).mp hi
      have ht' : t = p ∨ t = q := by simpa [hS] using ht
      rcases ht' with rfl | rfl
      · exact Or.inl ⟨ht1, ht2⟩
      · exact Or.inr ⟨ht1, ht2⟩
    have vp := hvalid p hp
    have vq := hvalid q hq
    rcases hdisjoint p hp q hq hpq with hpqorder | hqporder
    · have hqB : B q.1 := (hmarker q.1).mpr ⟨q, hq, le_rfl, vq.2.1⟩
      exact io_two_crossings_impossible B O n p.1 p.2 q.1 q.2 hstep hstart hfinish
        vp.1 vp.2.1 hpqorder vq.2.1 vq.2.2.1 hcover hqB vp.2.2.2.2.1
        vp.2.2.2.2.2 vq.2.2.2.2.2
    · have hpB : B p.1 := (hmarker p.1).mpr ⟨p, hp, le_rfl, vp.2.1⟩
      have hcover' : ∀ i, B i → (q.1 ≤ i ∧ i ≤ q.2) ∨ (p.1 ≤ i ∧ i ≤ p.2) := by
        intro i hi
        exact (hcover i hi).symm
      exact io_two_crossings_impossible B O n q.1 q.2 p.1 p.2 hstep hstart hfinish
        vq.1 vq.2.1 hqporder vp.2.1 vp.2.2.1 hcover' hpB vq.2.2.2.2.1
        vq.2.2.2.2.2 vp.2.2.2.2.2
  have hS : S = {p} := by
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · exact hunique q
    · intro h
      subst q
      exact hp
  have vp := hvalid p hp
  have hfree : ∀ i, (i < p.1 ∨ p.2 < i) → ¬ B i := by
    intro i hi hb
    obtain ⟨q, hq, hq1, hq2⟩ := (hmarker i).mp hb
    have hqp := hunique q hq
    subst q
    omega
  have hfree0 : ∀ i, 0 ≤ i → i ≤ p.1 - 1 → ¬ B i := by
    intro i _ hi
    apply hfree i
    left
    omega
  have hs0 := io_side_constant B O n hstep 0 (p.1 - 1) (by omega) (by omega) hfree0
  have hsa : ¬ O (p.1 - 1) := fun h => hstart (hs0.mpr h)
  have hsb : O (p.2 + 1) := by
    by_contra h
    exact hsa (vp.2.2.2.2.2.mpr h)
  refine ⟨p, hp, hS, ?_, ?_⟩
  · intro i hi
    have hn : ¬ B i := hfree i (Or.inl hi)
    have hf : ∀ j, 0 ≤ j → j ≤ i → ¬ B j := by
      intro j _ hj
      exact hfree j (Or.inl (by omega))
    have hs := io_side_constant B O n hstep 0 i (by omega) (by omega) hf
    exact ⟨hn, fun ho => hstart (hs.mpr ho)⟩
  · intro i hi hin
    have hn : ¬ B i := hfree i (Or.inr hi)
    have hf : ∀ j, p.2 + 1 ≤ j → j ≤ i → ¬ B j := by
      intro j hj _
      exact hfree j (Or.inr (by omega))
    have hs := io_side_constant B O n hstep (p.2 + 1) i (by omega) hin hf
    exact ⟨hn, hs.mp hsb⟩

/-- Given an actual open root-to-boundary walk and the local inside-step
separation fact, cut at its first boundary vertex. No infinite cluster or new
root-connection existence is used. -/
theorem io_first_boundary_prefix (ω : Environment) (s : Vertex)
    (C : EndpointLatticeCircle) (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (hroot : endpointOpenRootConnection ω s C.disk)
    (hstep : ∀ (x y : Vertex) (h : latticeAdj x y),
      endpointVertexPoint x ∈ C.disk.openDisk →
      endpointEdgeTrace (edgeOfAdjacent x y h) ⊆ C.disk.closedDisk ∧
        (endpointVertexPoint y ∈ C.disk.openDisk ∨
          endpointVertexPoint y ∈ C.disk.boundary)) :
    ∃ a : ℕ, ∃ p : SAW s a,
      endpointVertexPoint (p.vertices (Fin.last a)) ∈ C.disk.boundary ∧
      (∀ i : Fin (a + 1), i.val < a →
        endpointVertexPoint (p.vertices i) ∈ C.disk.openDisk) ∧
      isOpenWalk ω p ∧
      (∀ e ∈ walkEdges p, endpointEdgeTrace e ⊆ C.disk.closedDisk) := by
  classical
  obtain ⟨m, ρ, hρopen, hρlast⟩ := hroot
  let Hit (k : ℕ) : Prop := ∃ hk : k ≤ m,
    endpointVertexPoint (ρ.vertices ⟨k, by omega⟩) ∈ C.disk.boundary
  have hex : ∃ k, Hit k := by
    refine ⟨m, le_rfl, ?_⟩
    have heq : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [heq]
    exact hρlast
  let a := Nat.find hex
  obtain ⟨ham, hab⟩ := Nat.find_spec hex
  have hminimal (j : ℕ) (hj : j < a) (hjm : j ≤ m) :
      endpointVertexPoint (ρ.vertices ⟨j, by omega⟩) ∉ C.disk.boundary := by
    intro hb
    have hle := Nat.find_min' hex (show Hit j from ⟨hjm, hb⟩)
    dsimp [a] at hj
    omega
  have hinside : ∀ j : ℕ, ∀ hj : j < a,
      endpointVertexPoint (ρ.vertices ⟨j, by omega⟩) ∈ C.disk.openDisk := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa [ρ.start] using hs
    | succ j ih =>
      intro hj
      have hi := ih (by omega)
      let i : Fin m := ⟨j, by omega⟩
      have hi' : endpointVertexPoint (ρ.vertices i.castSucc) ∈ C.disk.openDisk := by
        simpa [i] using hi
      obtain ⟨_, hn⟩ := hstep _ _ (ρ.adjacent i) hi'
      rcases hn with hn | hn
      · simpa [i] using hn
      · have hnot := hminimal (j + 1) (by omega) (by omega)
        exact False.elim (hnot (by simpa [i] using hn))
  let p := ioPrefix ρ a ham
  refine ⟨a, p, ?_, ?_, ?_, ?_⟩
  · change endpointVertexPoint (ρ.vertices ((Fin.last a).castLE (by omega))) ∈ C.disk.boundary
    change endpointVertexPoint (ρ.vertices ⟨a, by omega⟩) ∈ C.disk.boundary at hab
    have heq : (Fin.last a).castLE (show a + 1 ≤ m + 1 by omega) =
        (⟨a, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
    rw [heq]
    exact hab
  · intro i hi
    change endpointVertexPoint (ρ.vertices (i.castLE (by omega))) ∈ C.disk.openDisk
    have heq : i.castLE (show a + 1 ≤ m + 1 by omega) =
        (⟨i.val, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
    rw [heq]
    exact hinside i.val hi
  · intro e he
    obtain ⟨i, _, hi⟩ := (ioPrefix_edges ρ a ham e).mp he
    apply hρopen e
    exact (io_mem_walkEdges ρ e).mpr ⟨i, hi⟩
  · intro e he
    obtain ⟨i, hi, heq⟩ := (ioPrefix_edges ρ a ham e).mp he
    have hin : endpointVertexPoint (ρ.vertices i.castSucc) ∈ C.disk.openDisk := by
      have heq : i.castSucc = (⟨i.val, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
      rw [heq]
      exact hinside i.val hi
    have hout := (hstep _ _ (ρ.adjacent i) hin).1
    simpa only [← heq, ioStep] using hout

/-- If all but the terminal point of a prefix are strictly interior, a circle
arc can be joined to it without any hidden self-intersections. -/
private theorem io_join_inside_arc (ω : Environment) (C : EndpointLatticeCircle)
    {s : Vertex} {a b : ℕ} (p : SAW s a) (q : SAW (p.vertices (Fin.last a)) b)
    (hpinside : ∀ i : Fin (a + 1), i.val < a →
      endpointVertexPoint (p.vertices i) ∈ C.disk.openDisk)
    (hqboundary : ∀ i, endpointVertexPoint (q.vertices i) ∈ C.disk.boundary)
    (hpopen : isOpenWalk ω p) (hqopen : isOpenWalk ω q)
    (hpin : ∀ e ∈ walkEdges p, endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (hqin : ∀ e ∈ walkEdges q, endpointEdgeTrace e ⊆ C.disk.closedDisk) :
    ∃ r : SAW s (a + b), r.vertices (Fin.last (a + b)) = q.vertices (Fin.last b) ∧
      isOpenWalk ω r ∧
      (∀ e ∈ walkEdges r, endpointEdgeTrace e ⊆ C.disk.closedDisk) ∧
      (∀ i, endpointVertexPoint (r.vertices i) ∈ C.disk.closedDisk) := by
  have hdisj : ∀ i : Fin a, ∀ j : Fin (b + 1), p.vertices i.castSucc ≠ q.vertices j := by
    intro i j heq
    have hi := hpinside i.castSucc (by simpa using i.isLt)
    have hb := hqboundary j
    exact io_open_ne_boundary C.disk hi (by simpa only [heq] using hb)
  obtain ⟨r, hlast, hv, he⟩ := io_concat p q hdisj
  refine ⟨r, hlast, ?_, ?_, ?_⟩
  · intro e hr
    rcases (he e).mp hr with hp | hq
    · exact hpopen e hp
    · exact hqopen e hq
  · intro e hr
    rcases (he e).mp hr with hp | hq
    · exact hpin e hp
    · exact hqin e hq
  · intro i
    have hm : r.vertices i ∈ Set.range p.vertices ∪ Set.range q.vertices := by
      rw [← hv]
      exact ⟨i, rfl⟩
    rcases hm with ⟨j, hj⟩ | ⟨j, hj⟩
    · by_cases hja : j.val < a
      · exact io_open_subset_closed C.disk (by rw [← hj]; exact hpinside j hja)
      · have hjlast : j = Fin.last a := Fin.ext (by simp; have := j.isLt; omega)
        rw [← hj, hjlast, ← q.start]
        exact io_boundary_subset_closed C.disk (hqboundary 0)
    · rw [← hj]
      exact io_boundary_subset_closed C.disk (hqboundary j)

/-- A connector inside the disk and a terminal path outside it meet only at
 their shared endpoint. This is purely set-theoretic, not a separation axiom. -/
private theorem io_connector_tail_disjoint (D : JordanDisk) {s : Vertex} {a b : ℕ}
    (p : SAW s a) (q : SAW (p.vertices (Fin.last a)) b)
    (hpin : ∀ i, endpointVertexPoint (p.vertices i) ∈ D.closedDisk)
    (hqout : ∀ j : Fin (b + 1), 0 < j.val →
      endpointVertexPoint (q.vertices j) ∉ D.closedDisk) :
    ∀ i : Fin a, ∀ j : Fin (b + 1), p.vertices i.castSucc ≠ q.vertices j := by
  intro i j heq
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext (by simpa using hj)
    have hlast : i.castSucc = Fin.last a := p.injective (by simpa [hj0, q.start] using heq)
    have hval := congrArg Fin.val hlast
    simp only [Fin.val_castSucc, Fin.val_last] at hval
    omega
  · exact hqout j (by omega) (by simpa only [← heq] using hpin i.castSucc)

/-- A lattice edge has a nonempty, whole geometric trace. -/
private theorem io_edgeTrace_nonempty (e : Edge) : (endpointEdgeTrace e).Nonempty := by
  obtain ⟨x, y, _, he⟩ := e.property
  exact ⟨endpointVertexPoint x, x, y, he, left_mem_segment ℝ _ _⟩

/-- Once the inside connector and the retained terminal path are constructed,
concatenate them and verify the actual whole-edge editing support. -/
private theorem io_reconnect_of_pieces (ω : Environment) {s : Vertex} {n a b : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (p : SAW s a)
    (q : SAW (p.vertices (Fin.last a)) b)
    (hdisj : ∀ i : Fin a, ∀ j : Fin (b + 1), p.vertices i.castSucc ≠ q.vertices j)
    (hpopen : isOpenWalk ω p)
    (hpin : ∀ e ∈ walkEdges p, endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (hqold : ∀ e ∈ walkEdges q, e ∈ walkEdges γ)
    (hdiscard : ∀ e ∈ walkEdges γ, e ∉ walkEdges q →
      endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (hqoutside : ∀ e ∈ walkEdges q, ¬ endpointEdgeTrace e ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  obtain ⟨r, _, _, hr⟩ := io_concat p q hdisj
  have hchanges : endpointChangesWithin C.disk γ r := by
    intro e he
    rcases he with ⟨heold, henew⟩ | ⟨henew, heold⟩
    · apply hdiscard e heold
      intro heq
      exact henew ((hr e).mpr (Or.inr heq))
    · rcases (hr e).mp henew with hep | heq
      · exact hpin e hep
      · exact False.elim (heold (hqold e heq))
  refine ⟨a + b, r, ?_, ?_, hchanges⟩
  · intro e hout
    have hn : ¬ endpointEdgeTrace e ⊆ C.disk.closedDisk := by
      intro hin
      obtain ⟨x, hx⟩ := io_edgeTrace_nonempty e
      exact (hout hx) (hin hx)
    constructor
    · intro he
      by_contra hnold
      exact hn (hchanges e (Or.inr ⟨he, hnold⟩))
    · intro he
      by_contra hnnew
      exact hn (hchanges e (Or.inl ⟨he, hnnew⟩))
  · intro e he hin
    rcases (hr e).mp he with hep | heq
    · exact hpopen e hep
    · exact False.elim (hqoutside e heq hin)

/-- Geometric-to-path assembly for the inside/outside case. The three extra
parameters are the requested local inside-step, circle-arc, and one-tail-cut
facts; none of them asserts a reconnection. This proof performs first-hit
truncation, both genuine SAW concatenations, and whole-edge support control. -/
private theorem io_reconnect_from_geometry (ω : Environment) (s : Vertex) (n : ℕ)
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (hroot : endpointOpenRootConnection ω s C.disk)
    (hstep : ∀ (x y : Vertex) (h : latticeAdj x y),
      endpointVertexPoint x ∈ C.disk.openDisk →
      endpointEdgeTrace (edgeOfAdjacent x y h) ⊆ C.disk.closedDisk ∧
        (endpointVertexPoint y ∈ C.disk.openDisk ∨
          endpointVertexPoint y ∈ C.disk.boundary))
    (harc : ∀ x y : Vertex, endpointVertexPoint x ∈ C.disk.boundary →
      endpointVertexPoint y ∈ C.disk.boundary →
      ∃ b : ℕ, ∃ q : SAW x b, q.vertices (Fin.last b) = y ∧
        (∀ i, endpointVertexPoint (q.vertices i) ∈ C.disk.boundary) ∧
        isOpenWalk ω q ∧
        (∀ e ∈ walkEdges q, endpointEdgeTrace e ⊆ C.disk.closedDisk))
    (hcut : ∃ k : Fin (n + 1),
      endpointVertexPoint (γ.vertices k) ∈ C.disk.boundary ∧
      (∀ i : Fin n, i.val < k.val → endpointEdgeTrace (ioStep γ i) ⊆ C.disk.closedDisk) ∧
      (∀ i : Fin (n + 1), k.val < i.val →
        endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk)) :
    EndpointReconnection ω γ C := by
  obtain ⟨a, p, hpboundary, hpinside, hpopen, hpin⟩ :=
    io_first_boundary_prefix ω s C hs hroot hstep
  obtain ⟨k, hkboundary, hkprefix, hktail⟩ := hcut
  obtain ⟨b, arc, harclast, harcboundary, harcopen, harcin⟩ :=
    harc (p.vertices (Fin.last a)) (γ.vertices k) hpboundary hkboundary
  obtain ⟨r, hrlast, hropen, hrinside, hrvertices⟩ :=
    io_join_inside_arc ω C p arc hpinside harcboundary hpopen harcopen hpin harcin
  have hk : k.val ≤ n := by have := k.isLt; omega
  let tail := ioSuffix γ k.val hk
  have hjoin : γ.vertices ⟨k.val, by omega⟩ = r.vertices (Fin.last (a + b)) := by
    calc
      γ.vertices ⟨k.val, by omega⟩ = γ.vertices k := congrArg γ.vertices (Fin.ext rfl)
      _ = arc.vertices (Fin.last b) := harclast.symm
      _ = r.vertices (Fin.last (a + b)) := hrlast.symm
  let q := ioRebase tail hjoin
  have hqout : ∀ j : Fin (n - k.val + 1), 0 < j.val →
      endpointVertexPoint (q.vertices j) ∉ C.disk.closedDisk := by
    intro j hj
    change endpointVertexPoint (γ.vertices ⟨k.val + j.val, by omega⟩) ∉ C.disk.closedDisk
    exact hktail ⟨k.val + j.val, by omega⟩ (by change k.val < k.val + j.val; omega)
  have hqold : ∀ e ∈ walkEdges q, e ∈ walkEdges γ := by
    intro e he
    rw [ioRebase_edges] at he
    obtain ⟨i, _, hi⟩ := (ioSuffix_edges γ k.val hk e).mp he
    exact (io_mem_walkEdges γ e).mpr ⟨i, hi⟩
  have hdiscard : ∀ e ∈ walkEdges γ, e ∉ walkEdges q →
      endpointEdgeTrace e ⊆ C.disk.closedDisk := by
    intro e he hnot
    obtain ⟨i, hi⟩ := (io_mem_walkEdges γ e).mp he
    have hil : i.val < k.val := by
      by_contra hn
      have hiq : e ∈ walkEdges tail := (ioSuffix_edges γ k.val hk e).mpr
        ⟨i, by omega, hi⟩
      exact hnot (by simpa [q, ioRebase_edges] using hiq)
    simpa only [hi] using hkprefix i hil
  have hqoutside : ∀ e ∈ walkEdges q,
      ¬ endpointEdgeTrace e ⊆ C.disk.closedDisk := by
    intro e he hin
    rw [ioRebase_edges] at he
    obtain ⟨i, hi, heq⟩ := (ioSuffix_edges γ k.val hk e).mp he
    have hpoint : endpointVertexPoint (γ.vertices i.succ) ∈ endpointEdgeTrace (ioStep γ i) := by
      exact ⟨γ.vertices i.castSucc, γ.vertices i.succ, rfl, right_mem_segment ℝ _ _⟩
    have hout : endpointVertexPoint (γ.vertices i.succ) ∉ C.disk.closedDisk :=
      hktail i.succ (by simp; omega)
    exact hout (hin (by simpa only [heq] using hpoint))
  exact io_reconnect_of_pieces ω γ C r q
    (io_connector_tail_disjoint C.disk r q hrvertices hqout)
    hropen hrinside hqold hdiscard hqoutside

/-- The remaining one-contact geometric classification, separated from the
already-constructed inside connector and exact SAW support assembly. -/
theorem lattice_io_tail_cut (s : Vertex) (n : ℕ) (γ : SAW s n) (C : EndpointLatticeCircle)
    (hstart : endpointVertexPoint (γ.vertices 0) ∉ C.disk.boundary)
    (hfinish : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.closedDisk) :
    ∃ k : Fin (n + 1), endpointVertexPoint (γ.vertices k) ∈ C.disk.boundary ∧
      (∀ i : Fin n, i.val < k.val → endpointEdgeTrace
        (edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) ∧
      (∀ i : Fin (n + 1), k.val < i.val →
        endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk) := by
  classical
  obtain ⟨S, hcard, hcross, hdisjoint, htrace⟩ := hcontacts
  let B : ℕ → Prop := fun j => ∃ i : Fin (n + 1), i.val = j ∧
    endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary
  let O : ℕ → Prop := fun j => ∃ i : Fin (n + 1), i.val = j ∧
    endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk
  have hB (i : Fin (n + 1)) : B i.val ↔
      endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary := by
    constructor
    · rintro ⟨j, hj, hmem⟩
      have heq : j = i := Fin.ext hj
      simpa only [heq] using hmem
    · intro hmem
      exact ⟨i, rfl, hmem⟩
  have hO (i : Fin (n + 1)) : O i.val ↔
      endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk := by
    constructor
    · rintro ⟨j, hj, hmem⟩
      have heq : j = i := Fin.ext hj
      simpa only [heq] using hmem
    · intro hmem
      exact ⟨i, rfl, hmem⟩
  have hmarker : ∀ j, B j ↔ ∃ p ∈ S, p.1 ≤ j ∧ j ≤ p.2 := by
    intro j
    constructor
    · rintro ⟨i, rfl, hi⟩
      exact (io_contacts_marker γ C.disk S lattice_vertex_on_segment_endpoint hcross htrace i).mp hi
    · rintro ⟨p, hp, hpa, hpb⟩
      have hv := hcross p hp
      let i : Fin (n + 1) := ⟨j, by have := hv.2.2.1; omega⟩
      refine ⟨i, rfl, ?_⟩
      exact (io_contacts_marker γ C.disk S lattice_vertex_on_segment_endpoint hcross htrace i).mpr
        ⟨p, hp, hpa, hpb⟩
  have hnotB (i : Fin (n + 1))
      (hi : endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk ∨
        endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk) : ¬ B i.val := by
    rw [hB]
    rcases hi with hin | hout
    · exact io_open_ne_boundary C.disk hin
    · intro hb
      exact hout (io_boundary_subset_closed C.disk hb)
  have hnotO (i : Fin (n + 1))
      (hi : endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk) : ¬ O i.val := by
    rw [hO]
    intro hout
    exact hout (io_open_subset_closed C.disk hi)
  have hvalid : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < n ∧
      ¬ B (p.1 - 1) ∧ ¬ B (p.2 + 1) ∧ (O (p.1 - 1) ↔ ¬ O (p.2 + 1)) := by
    intro p hp
    obtain ⟨ha, hab, hbn, _, i, j, hi, hj, hop⟩ := hcross p hp
    have hi' : i.val = p.1 - 1 := by omega
    have hj' : j.val = p.2 + 1 := by omega
    have hni : ¬ B i.val := by
      rcases hop with ⟨hin, _⟩ | ⟨_, hout⟩
      · exact hnotB i (Or.inl hin)
      · exact hnotB i (Or.inr hout)
    have hnj : ¬ B j.val := by
      rcases hop with ⟨_, hout⟩ | ⟨hin, _⟩
      · exact hnotB j (Or.inr hout)
      · exact hnotB j (Or.inl hin)
    have hflip : O i.val ↔ ¬ O j.val := by
      rcases hop with ⟨hin, hout⟩ | ⟨hin, hout⟩
      · constructor
        · intro ho
          exact False.elim (hnotO i hin ho)
        · intro hn
          exact False.elim (hn ((hO j).mpr hout))
      · constructor
        · intro _
          exact hnotO j hin
        · intro _
          exact (hO i).mpr hout
    exact ⟨ha, hab, hbn, by simpa only [← hi'] using hni,
      by simpa only [← hj'] using hnj, by simpa only [← hi', ← hj'] using hflip⟩
  have hstep : ∀ i, i < n → ¬ B i → ¬ B (i + 1) → (O i ↔ O (i + 1)) := by
    intro i hi hbi hbj
    let t : Fin n := ⟨i, hi⟩
    let x := endpointVertexPoint (γ.vertices t.castSucc)
    let y := endpointVertexPoint (γ.vertices t.succ)
    have hx : x ∉ C.disk.boundary := by
      intro hb
      apply hbi
      exact (hB t.castSucc).mpr hb
    have hy : y ∉ C.disk.boundary := by
      intro hb
      apply hbj
      exact (hB t.succ).mpr hb
    have hseg : Disjoint (segment ℝ x y) C.disk.boundary := by
      apply Set.disjoint_left.mpr
      intro z hz hzb
      have hends := segment_circle_hit_endpoint C _ _ (γ.adjacent t) z hz hzb
      exact hends.elim hx hy
    have hconn : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
    constructor
    · intro ho
      have hox : x ∉ C.disk.closedDisk := (hO t.castSucc).mp ho
      have hsub := C.disk.connected_avoids_boundary_outside (segment ℝ x y) hconn hseg
        ⟨x, left_mem_segment ℝ x y, hox⟩
      exact (hO t.succ).mpr (hsub (right_mem_segment ℝ x y))
    · intro ho
      have hoy : y ∉ C.disk.closedDisk := (hO t.succ).mp ho
      have hsub := C.disk.connected_avoids_boundary_outside (segment ℝ x y) hconn hseg
        ⟨y, right_mem_segment ℝ x y, hoy⟩
      exact (hO t.castSucc).mpr (hsub (left_mem_segment ℝ x y))
  have hstartO : ¬ O 0 := by
    have h := hnotO (0 : Fin (n + 1)) (by simpa only [γ.start] using hs)
    simpa using h
  have hfinishO : O n := by
    exact (hO (Fin.last n)).mpr ht
  obtain ⟨p, hp, _, hbefore, hafter⟩ :=
    io_unique_contact B O n S hcard hmarker hvalid hdisjoint hstep hstartO hfinishO
  have hpdata := hcross p hp
  let k : Fin (n + 1) := ⟨p.2, by have := hpdata.2.2.1; omega⟩
  refine ⟨k, ?_, ?_, ?_⟩
  · apply hpdata.2.2.2.1
    left
    exact ⟨k, hpdata.2.1, le_rfl, rfl⟩
  · intro i hi
    by_cases hia : i.val < p.1
    · have hb := (hbefore i.val hia).1
      have ho := (hbefore i.val hia).2
      have hc : endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.closedDisk := by
        by_contra hc
        exact ho ((hO i.castSucc).mpr hc)
      have hin : endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.openDisk := by
        by_contra hn
        have hboundary : endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.boundary := by
          rw [C.disk.boundary_eq_closed_sdiff_open]
          exact ⟨hc, hn⟩
        exact hb ((hB i.castSucc).mpr hboundary)
      exact (lattice_inside_step C _ _ (γ.adjacent i) hin).1
    · intro z hz
      obtain ⟨u, v, he, hzseg⟩ := hz
      change s(γ.vertices i.castSucc, γ.vertices i.succ) = s(u, v) at he
      have hzseg' : z ∈ segment ℝ (endpointVertexPoint (γ.vertices i.castSucc))
          (endpointVertexPoint (γ.vertices i.succ)) := by
        rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · simpa only [hu, hv] using hzseg
        · simpa only [hu, hv, segment_symm] using hzseg
      apply io_boundary_subset_closed C.disk
      apply hpdata.2.2.2.1
      right
      exact ⟨i, by omega, by simpa [k] using hi, hzseg'⟩
  · intro i hi
    have hout := (hafter i.val (by simpa [k] using hi) (by have := i.isLt; omega)).2
    exact (hO i).mp hout

/-- Lemma 4.3, only the root is inside: join its first-hit open connection to
the unique retained exterior tail via an open circle arc. -/
theorem endpoint_reconnect_io (ω : Environment) (s : Vertex) (n : ℕ)
    (γ : SAW s n) (C : EndpointLatticeCircle) (hCopen : C.isOpen ω)
    (hstart : endpointVertexPoint (γ.vertices 0) ∉ C.disk.boundary)
    (hfinish : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.closedDisk)
    (hroot : endpointOpenRootConnection ω s C.disk) : EndpointReconnection ω γ C := by
  refine io_reconnect_from_geometry ω s n γ C hs hroot ?_ ?_ ?_
  · exact lattice_inside_step C
  · exact fun x y hx hy => lattice_circle_arc ω C x y hCopen hx hy
  · exact lattice_io_tail_cut s n γ C hstart hfinish hcontacts hs ht

#print axioms io_concat
#print axioms io_first_boundary_prefix
#print axioms io_join_inside_arc
#print axioms io_reconnect_of_pieces
#print axioms io_reconnect_from_geometry

end

end Q23.Repair

#print axioms Q23.Repair.lattice_io_tail_cut
#print axioms Q23.Repair.endpoint_reconnect_io
