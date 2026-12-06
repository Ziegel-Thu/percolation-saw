import RepairEndpointReconnectionData
import RepairLatticeSegments
import RepairInsideStep

namespace Q23.Repair

/-- Every edge used by a prefix was used by the original walk. -/
theorem endpoint_oi_prefix_edges_subset {s : Vertex} {n k : ℕ}
    (γ : SAW s n) (hk : k ≤ n) : walkEdges (sawPrefix γ hk) ⊆ walkEdges γ := by
  classical
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  apply Finset.mem_image.mpr
  refine ⟨Fin.castLE hk i, Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  rfl

/-- An original edge whose index is before the cut belongs to the actual prefix. -/
theorem endpoint_oi_step_mem_prefix {s : Vertex} {n k : ℕ}
    (γ : SAW s n) (hk : k ≤ n) (i : Fin n) (hi : i.val < k) :
    edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i) ∈
      walkEdges (sawPrefix γ hk) := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  rfl

/-- A physical lattice edge always has a point in its complete trace. -/
theorem endpoint_oi_edge_trace_nonempty (e : Edge) : (endpointEdgeTrace e).Nonempty := by
  obtain ⟨x, y, hxy, he⟩ := e.property
  refine ⟨endpointVertexPoint x, x, y, he, ?_⟩
  exact left_mem_segment ℝ _ _

/-- The finite-sequence half of the outside-to-inside case.  If a cut has no
whole disk edge before it and every edge after it lies wholly in the closed
 disk, its actual prefix gives all three endpoint conclusions.  In particular
this proves whole-edge support rather than only support at vertices. -/
theorem endpoint_oi_reconnect_of_index_cut (ω : Environment) {s : Vertex} {n k : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (hk : k ≤ n)
    (hbefore : ∀ i : Fin n, i.val < k →
      ¬ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk)
    (hafter : ∀ i : Fin n, k ≤ i.val →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  classical
  let η := sawPrefix γ hk
  have hsub : walkEdges η ⊆ walkEdges γ := endpoint_oi_prefix_edges_subset γ hk
  have hremoved : ∀ e ∈ walkEdges γ, e ∉ walkEdges η →
      endpointEdgeTrace e ⊆ C.disk.closedDisk := by
    intro e he hnot
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    apply hafter i
    by_contra hn
    have hi : i.val < k := by omega
    exact hnot (endpoint_oi_step_mem_prefix γ hk i hi)
  have hprefix : ∀ e ∈ walkEdges η, ¬ endpointEdgeTrace e ⊆ C.disk.closedDisk := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    let j : Fin n := Fin.castLE hk i
    have hi : j.val < k := i.isLt
    have hb := hbefore j hi
    exact hb
  refine ⟨k, η, ?_, ?_, ?_⟩
  · intro e hext
    constructor
    · intro he
      exact hsub he
    · intro he
      by_contra hn
      have hin := hremoved e he hn
      obtain ⟨p, hp⟩ := endpoint_oi_edge_trace_nonempty e
      exact (hext hp) (hin hp)
  · intro e he hinside
    exact False.elim ((hprefix e he) hinside)
  · intro e hdiff
    rcases hdiff with ⟨he, hn⟩ | ⟨he, hn⟩
    · exact hremoved e he hn
    · exact False.elim (hn (hsub he))

/-- The change indices of a finite two-sided sequence. -/
noncomputable def endpoint_oi_side_changes (side : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => side i ≠ side (i + 1))

/-- A two-sided sequence changes side an odd number of times precisely when its
endpoints are on different sides.  This is the finite parity argument, separate
from the Jordan-disk facts needed to obtain such a side sequence. -/
theorem endpoint_oi_side_changes_parity (side : ℕ → Bool) (n : ℕ) :
    (endpoint_oi_side_changes side n).card % 2 =
      if side 0 = side n then 0 else 1 := by
  classical
  induction n with
  | zero => simp [endpoint_oi_side_changes]
  | succ n ih =>
    have hcard : (endpoint_oi_side_changes side (n + 1)).card =
        (endpoint_oi_side_changes side n).card +
          (if side n = side (n + 1) then 0 else 1) := by
      by_cases h : side n = side (n + 1) <;>
        simp [endpoint_oi_side_changes, Finset.range_add_one, Finset.filter_insert, h]
    rw [hcard]
    cases h0 : side 0 <;> cases hn : side n <;> cases hs : side (n + 1) <;>
      simp [h0, hn, hs] at * <;> omega

/-- Opposite endpoint sides and at most two genuine transitions force exactly
one transition. -/
theorem endpoint_oi_unique_side_change (side : ℕ → Bool) (n : ℕ)
    (hends : side 0 ≠ side n) (hbound : (endpoint_oi_side_changes side n).card ≤ 2) :
    ∃ t < n, side t ≠ side (t + 1) ∧
      ∀ i < n, side i ≠ side (i + 1) → i = t := by
  classical
  have hp := endpoint_oi_side_changes_parity side n
  simp [hends] at hp
  have hc : (endpoint_oi_side_changes side n).card = 1 := by omega
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc
  have hmem : t ∈ endpoint_oi_side_changes side n := by rw [ht]; simp
  have htchange : t < n ∧ side t ≠ side (t + 1) := by
    simpa [endpoint_oi_side_changes] using hmem
  refine ⟨t, htchange.1, htchange.2, ?_⟩
  intro i hi hchange
  have himem : i ∈ endpoint_oi_side_changes side n := by
    simp [endpoint_oi_side_changes, hi, hchange]
  simpa [ht] using himem

/-- A side remains constant along any finite interval without changes. -/
theorem endpoint_oi_side_eq_of_no_change (side : ℕ → Bool) (a b : ℕ)
    (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → side i = side (i + 1)) :
    side a = side b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst a
      rfl
    · have hab' : a ≤ b := by omega
      have h' : ∀ i, a ≤ i → i < b → side i = side (i + 1) := by
        intro i hai hib
        exact h i hai (by omega)
      exact (ih hab' h').trans (h b hab' (by omega))

/-- The unique transition divides all indices into an initial segment on the
initial side and a final segment on the final side. -/
theorem endpoint_oi_sides_before_after (side : ℕ → Bool) (n : ℕ)
    (hends : side 0 ≠ side n) (hbound : (endpoint_oi_side_changes side n).card ≤ 2) :
    ∃ t < n, (∀ i ≤ t, side i = side 0) ∧
      (∀ i, t < i → i ≤ n → side i = side n) := by
  obtain ⟨t, ht, _, huniq⟩ := endpoint_oi_unique_side_change side n hends hbound
  refine ⟨t, ht, ?_, ?_⟩
  · intro i hi
    symm
    apply endpoint_oi_side_eq_of_no_change side 0 i (by omega)
    intro j hj hj'
    by_contra hne
    have := huniq j (by omega) hne
    omega
  · intro i hi hin
    apply endpoint_oi_side_eq_of_no_change side i n hin
    intro j hj hj'
    by_contra hne
    have := huniq j hj' hne
    omega

/-- A two-sided edge-classification certificate implies the actual reconnection.
The certificate describes complete edge traces, not just their endpoints. -/
theorem endpoint_oi_reconnect_of_sides (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (side : ℕ → Bool)
    (hzero : side 0 = false) (hlast : side n = true)
    (hbound : (endpoint_oi_side_changes side n).card ≤ 2)
    (hclass : ∀ i : Fin n, side i.val = true ↔
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  have hends : side 0 ≠ side n := by rw [hzero, hlast]; decide
  obtain ⟨t, ht, hbefore, hafter⟩ := endpoint_oi_sides_before_after side n hends hbound
  have hk : t + 1 ≤ n := by omega
  apply endpoint_oi_reconnect_of_index_cut ω γ C hk
  · intro i hi hclosed
    have hs := (hclass i).mpr hclosed
    have hb := hbefore i.val (by omega)
    rw [hzero] at hb
    rw [hb] at hs
    contradiction
  · intro i hi
    apply (hclass i).mp
    have ha := hafter i.val (by omega) (by omega)
    rw [hlast] at ha
    exact ha

/-- Canonical side of each complete step: `true` exactly when the entire
lattice edge lies in the closed disk.  The extra final index is set to `true`
for the inside free endpoint. -/
noncomputable def endpoint_oi_edge_side {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (i : ℕ) : Bool := by
  classical
  exact if hi : i < n then
    if endpointEdgeTrace (edgeOfAdjacent (γ.vertices (⟨i, hi⟩ : Fin n).castSucc)
      (γ.vertices (⟨i, hi⟩ : Fin n).succ) (γ.adjacent ⟨i, hi⟩)) ⊆ C.disk.closedDisk
    then true else false
  else true

/-- The canonical side classifies the entire physical edge. -/
theorem endpoint_oi_edge_side_class {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (i : Fin n) :
    endpoint_oi_edge_side γ C i.val = true ↔
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk := by
  classical
  simp [endpoint_oi_edge_side, i.isLt]

/-- A step's first physical vertex belongs to its whole edge trace. -/
theorem endpoint_oi_step_start_in_trace {s : Vertex} {n : ℕ}
    (γ : SAW s n) (i : Fin n) :
    endpointVertexPoint (γ.vertices i.castSucc) ∈
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) := by
  refine ⟨γ.vertices i.castSucc, γ.vertices i.succ, rfl, ?_⟩
  exact left_mem_segment ℝ _ _

/-- A step's final physical vertex belongs to its whole edge trace. -/
theorem endpoint_oi_step_end_in_trace {s : Vertex} {n : ℕ}
    (γ : SAW s n) (i : Fin n) :
    endpointVertexPoint (γ.vertices i.succ) ∈
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) := by
  refine ⟨γ.vertices i.castSucc, γ.vertices i.succ, rfl, ?_⟩
  exact right_mem_segment ℝ _ _

/-- For a positive-length walk with exterior root, its first entire step cannot
be contained in the closed disk. -/
theorem endpoint_oi_first_edge_outside {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (hn : 0 < n)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk) :
    endpoint_oi_edge_side γ C 0 = false := by
  let i : Fin n := ⟨0, hn⟩
  have hnot : ¬ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
      (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk := by
    intro hinside
    have hs' := hinside (endpoint_oi_step_start_in_trace γ i)
    apply hs
    simpa [i, γ.start] using hs'
  have hf : endpoint_oi_edge_side γ C i.val ≠ true := by
    intro ht
    exact hnot ((endpoint_oi_edge_side_class γ C i).mp ht)
  cases h : endpoint_oi_edge_side γ C 0 <;> simp_all [i]

/-- The straight embedding of lattice vertices is injective. -/
theorem endpoint_oi_vertex_point_injective : Function.Injective endpointVertexPoint := by
  intro x y h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change (x.1 : ℝ) = (y.1 : ℝ) at hx
    exact_mod_cast hx
  · have hy := congrArg Prod.snd h
    change (x.2 : ℝ) = (y.2 : ℝ) at hy
    exact_mod_cast hy

/-- Membership of a walk vertex in a continuous walk section pins down its
index.  This uses the shared actual unit-lattice-segment endpoint theorem and
the injectivity of the original walk. -/
theorem endpoint_oi_vertex_in_section_index {s : Vertex} {n : ℕ}
    (γ : SAW s n) (a b : ℕ) (k : Fin (n + 1))
    (hk : endpointVertexPoint (γ.vertices k) ∈ endpointWalkSection γ a b) :
    a ≤ k.val ∧ k.val ≤ b := by
  rcases hk with ⟨i, hai, hib, heq⟩ | ⟨i, hai, hib, hseg⟩
  · have hki : k = i := γ.injective (endpoint_oi_vertex_point_injective heq)
    simpa [hki] using And.intro hai hib
  · rcases lattice_vertex_on_segment_endpoint (γ.vertices k)
      (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i) hseg with h | h
    · have hki : k = i.castSucc := γ.injective h
      have hv : k.val = i.val := by simpa using congrArg Fin.val hki
      omega
    · have hki : k = i.succ := γ.injective h
      have hv : k.val = i.val + 1 := by simpa using congrArg Fin.val hki
      omega

/-- Conditional on the actual lattice inside-edge fact, a change of complete
edge containment can only occur at a boundary vertex.  This uses the elementary
closed-minus-open identity, not the unproved invariance-of-domain theorem. -/
theorem endpoint_oi_change_vertex_boundary_of_inside_edges {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hfinish : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk)
    (hwhole : ∀ i : Fin n,
      (endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.openDisk ∨
       endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk) →
      endpoint_oi_edge_side γ C i.val = true)
    (i : Fin n)
    (hchange : endpoint_oi_edge_side γ C i.val ≠
      endpoint_oi_edge_side γ C (i.val + 1)) :
    endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.boundary := by
  by_cases hlast : i.val + 1 = n
  · have heq : i.succ = Fin.last n := by apply Fin.ext; simpa using hlast
    have hin : endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk := by
      simpa only [heq] using hfinish
    have hbefore := hwhole i (Or.inr hin)
    have hafter : endpoint_oi_edge_side γ C (i.val + 1) = true := by
      rw [hlast]
      simp [endpoint_oi_edge_side]
    exact False.elim (hchange (hbefore.trans hafter.symm))
  have hjlt : i.val + 1 < n := by have := i.isLt; omega
  let j : Fin n := ⟨i.val + 1, hjlt⟩
  have heq : i.succ = j.castSucc := by apply Fin.ext; rfl
  have hclosed : endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.closedDisk := by
    cases hs : endpoint_oi_edge_side γ C i.val with
    | true =>
      exact ((endpoint_oi_edge_side_class γ C i).mp hs)
        (endpoint_oi_step_end_in_trace γ i)
    | false =>
      have hnext : endpoint_oi_edge_side γ C (i.val + 1) = true := by
        cases hh : endpoint_oi_edge_side γ C (i.val + 1) <;> simp_all
      have hj : endpoint_oi_edge_side γ C j.val = true := by simpa [j] using hnext
      have hmem := ((endpoint_oi_edge_side_class γ C j).mp hj)
        (endpoint_oi_step_start_in_trace γ j)
      simpa only [← heq] using hmem
  have hnotopen : endpointVertexPoint (γ.vertices i.succ) ∉ C.disk.openDisk := by
    intro hin
    have hbefore := hwhole i (Or.inr hin)
    have hin' : endpointVertexPoint (γ.vertices j.castSucc) ∈ C.disk.openDisk := by
      simpa only [← heq] using hin
    have hafter : endpoint_oi_edge_side γ C (i.val + 1) = true := by
      simpa [j] using hwhole j (Or.inl hin')
    exact hchange (hbefore.trans hafter.symm)
  obtain ⟨q, hq⟩ := hclosed
  have hnot : ¬ q.val.1 ^ 2 + q.val.2 ^ 2 < 1 := by
    intro hlt
    exact hnotopen ⟨q, hlt, hq⟩
  exact ⟨q, le_antisymm q.property (le_of_not_gt hnot), hq⟩

/-- A boundary vertex at every side change gives the exact contact-index
cover using the actual continuous intersection, with no new planar input. -/
theorem endpoint_oi_changes_covered_of_boundary {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (contacts : Finset (ℕ × ℕ))
    (hintersection : endpointWalkTrace γ ∩ C.disk.boundary =
      {p | ∃ ab ∈ contacts, p ∈ endpointWalkSection γ ab.1 ab.2})
    (hboundary : ∀ i : Fin n,
      endpoint_oi_edge_side γ C i.val ≠ endpoint_oi_edge_side γ C (i.val + 1) →
      endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.boundary) :
    ∀ i ∈ endpoint_oi_side_changes (endpoint_oi_edge_side γ C) n,
      ∃ ab ∈ contacts, ab.1 ≤ i + 1 ∧ i + 1 ≤ ab.2 := by
  intro i hi
  have hi' : i < n ∧ endpoint_oi_edge_side γ C i ≠
      endpoint_oi_edge_side γ C (i + 1) := by
    simpa [endpoint_oi_side_changes] using hi
  let k : Fin n := ⟨i, hi'.1⟩
  have hb : endpointVertexPoint (γ.vertices k.succ) ∈ C.disk.boundary :=
    hboundary k hi'.2
  have hw : endpointVertexPoint (γ.vertices k.succ) ∈ endpointWalkTrace γ := by
    left
    exact ⟨k.succ, by omega, by have := k.isLt; simp only [Fin.val_succ]; omega, rfl⟩
  have hinter : endpointVertexPoint (γ.vertices k.succ) ∈
      endpointWalkTrace γ ∩ C.disk.boundary := ⟨hw, hb⟩
  rw [hintersection] at hinter
  obtain ⟨ab, hab, hmem⟩ := hinter
  have hidx := endpoint_oi_vertex_in_section_index γ ab.1 ab.2 k.succ hmem
  exact ⟨ab, hab, by simpa [k] using hidx⟩

/-- Every step within a contact section has its complete edge trace on the
boundary, and therefore in the closed disk. -/
theorem endpoint_oi_contact_step_in_disk {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : ℕ)
    (hcontact : endpointWalkSection γ a b ⊆ C.disk.boundary)
    (i : Fin n) (hai : a ≤ i.val) (hib : i.val < b) :
    endpoint_oi_edge_side γ C i.val = true := by
  apply (endpoint_oi_edge_side_class γ C i).mpr
  intro p hp
  obtain ⟨x, y, he, hseg⟩ := hp
  change s(γ.vertices i.castSucc, γ.vertices i.succ) = s(x, y) at he
  have hseg' : p ∈ segment ℝ (endpointVertexPoint (γ.vertices i.castSucc))
      (endpointVertexPoint (γ.vertices i.succ)) := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hseg
    · simpa only [segment_symm ℝ] using hseg
  have hboundary : p ∈ C.disk.boundary := hcontact (Or.inr ⟨i, hai, hib, hseg'⟩)
  rcases hboundary with ⟨q, _, hq⟩
  exact ⟨q, hq⟩

/-- Within one contact, only its two endpoint-adjacent indices can change the
whole-edge side.  The genuine-crossing geometry then rules out both changing. -/
theorem endpoint_oi_contact_change_at_end {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : ℕ)
    (hcontact : endpointWalkSection γ a b ⊆ C.disk.boundary)
    (hbn : b < n) (i : ℕ) (hai : a ≤ i + 1) (hib : i + 1 ≤ b)
    (hchange : endpoint_oi_edge_side γ C i ≠ endpoint_oi_edge_side γ C (i + 1)) :
    i + 1 = a ∨ i + 1 = b := by
  by_contra hends
  have ha : a ≤ i := by omega
  have hb : i + 1 < b := by omega
  let j : Fin n := ⟨i, by omega⟩
  let k : Fin n := ⟨i + 1, by omega⟩
  have hj := endpoint_oi_contact_step_in_disk γ C a b hcontact j
    (by simpa [j] using ha) (by dsimp [j]; omega)
  have hk := endpoint_oi_contact_step_in_disk γ C a b hcontact k
    (by dsimp [k]; omega) (by simpa [k] using hb)
  apply hchange
  simpa [j, k] using hj.trans hk.symm

/-- Once one of the two edges adjacent to a contact is wholly inside the disk,
there is at most one side change in that contact's index interval. -/
theorem endpoint_oi_contact_unique_change_of_inside_arm {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < n)
    (hcontact : endpointWalkSection γ a b ⊆ C.disk.boundary)
    (harm : endpoint_oi_edge_side γ C (a - 1) = true ∨
      endpoint_oi_edge_side γ C b = true)
    (i j : ℕ) (hai : a ≤ i + 1) (hib : i + 1 ≤ b)
    (haj : a ≤ j + 1) (hjb : j + 1 ≤ b)
    (hi : endpoint_oi_edge_side γ C i ≠ endpoint_oi_edge_side γ C (i + 1))
    (hj : endpoint_oi_edge_side γ C j ≠ endpoint_oi_edge_side γ C (j + 1)) : i = j := by
  have hiends := endpoint_oi_contact_change_at_end γ C a b hcontact hb i hai hib hi
  have hjends := endpoint_oi_contact_change_at_end γ C a b hcontact hb j haj hjb hj
  by_cases heq : a = b
  · omega
  have hab' : a < b := by omega
  let u : Fin n := ⟨a, by omega⟩
  let v : Fin n := ⟨b - 1, by omega⟩
  have hfirst : endpoint_oi_edge_side γ C a = true := by
    simpa [u] using endpoint_oi_contact_step_in_disk γ C a b hcontact u
      (by simp [u]) (by dsimp [u]; omega)
  have hlast : endpoint_oi_edge_side γ C (b - 1) = true := by
    simpa [v] using endpoint_oi_contact_step_in_disk γ C a b hcontact v
      (by dsimp [v]; omega) (by dsimp [v]; omega)
  rcases harm with harm | harm
  · have hno (z : ℕ) (hz : z + 1 = a) :
        endpoint_oi_edge_side γ C z = endpoint_oi_edge_side γ C (z + 1) := by
      have hz' : z = a - 1 := by omega
      rw [hz, hz', harm, hfirst]
    have hia : i + 1 ≠ a := fun h => hi (hno i h)
    have hja : j + 1 ≠ a := fun h => hj (hno j h)
    omega
  · have hno (z : ℕ) (hz : z + 1 = b) :
        endpoint_oi_edge_side γ C z = endpoint_oi_edge_side γ C (z + 1) := by
      have hz' : z = b - 1 := by omega
      rw [hz, hz', hlast, harm]
    have hib' : i + 1 ≠ b := fun h => hi (hno i h)
    have hjb' : j + 1 ≠ b := fun h => hj (hno j h)
    omega

/-- A true crossing has an inside arm as soon as lattice edges with an inside
endpoint are known to lie wholly in the closed disk. -/
theorem endpoint_oi_crossing_inside_arm {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : ℕ)
    (hwhole : ∀ i : Fin n,
      (endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.openDisk ∨
       endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk) →
      endpoint_oi_edge_side γ C i.val = true)
    (hcross : endpointTrueCrossing C.disk γ a b) :
    endpoint_oi_edge_side γ C (a - 1) = true ∨
      endpoint_oi_edge_side γ C b = true := by
  obtain ⟨ha, hab, hb, _, i, j, hi, hj, hside⟩ := hcross
  let before : Fin n := ⟨a - 1, by omega⟩
  let after : Fin n := ⟨b, hb⟩
  have hbi : i = before.castSucc := by apply Fin.ext; dsimp [before]; omega
  have haj : j = after.succ := by apply Fin.ext; dsimp [after]; omega
  rcases hside with ⟨hin, _⟩ | ⟨hin, _⟩
  · left
    have hprev : endpointVertexPoint (γ.vertices before.castSucc) ∈ C.disk.openDisk := by
      simpa [hbi] using hin
    simpa [before] using hwhole before (Or.inl hprev)
  · right
    have hnext : endpointVertexPoint (γ.vertices after.succ) ∈ C.disk.openDisk := by
      simpa [haj] using hin
    simpa [after] using hwhole after (Or.inr hnext)

/-- Finite charging: if every side change lies in a contact index interval and
there is at most one change per contact, there are at most as many changes as
contacts.  This is independent of all planar separation arguments. -/
theorem endpoint_oi_changes_le_contacts (side : ℕ → Bool) (n : ℕ)
    (contacts : Finset (ℕ × ℕ))
    (hcover : ∀ i ∈ endpoint_oi_side_changes side n,
      ∃ ab ∈ contacts, ab.1 ≤ i + 1 ∧ i + 1 ≤ ab.2)
    (hone : ∀ ab ∈ contacts, ∀ i ∈ endpoint_oi_side_changes side n,
      ∀ j ∈ endpoint_oi_side_changes side n,
        ab.1 ≤ i + 1 → i + 1 ≤ ab.2 →
        ab.1 ≤ j + 1 → j + 1 ≤ ab.2 → i = j) :
    (endpoint_oi_side_changes side n).card ≤ contacts.card := by
  classical
  let owner : ℕ → ℕ × ℕ := fun i =>
    if hi : i ∈ endpoint_oi_side_changes side n then Classical.choose (hcover i hi)
    else (0, 0)
  have howner (i : ℕ) (hi : i ∈ endpoint_oi_side_changes side n) :
      owner i ∈ contacts ∧ (owner i).1 ≤ i + 1 ∧ i + 1 ≤ (owner i).2 := by
    simpa [owner, hi] using Classical.choose_spec (hcover i hi)
  apply Finset.card_le_card_of_injOn owner
  · intro i hi
    exact (howner i hi).1
  · intro i hi j hj hij
    obtain ⟨hmem, hi₁, hi₂⟩ := howner i hi
    obtain ⟨_, hj₁, hj₂⟩ := howner j hj
    rw [← hij] at hj₁ hj₂
    exact hone (owner i) hmem i hi j hj hi₁ hi₂ hj₁ hj₂

/-- Conditional OI case: all finite crossing, prefix, and whole-edge support
work is discharged, assuming only the actual inside-endpoint edge property. -/
theorem endpoint_reconnect_oi_of_inside_edges (ω : Environment) (s : Vertex) (n : ℕ)
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk)
    (hinside_edge : ∀ i : Fin n,
      (endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.openDisk ∨
       endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk) →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  have hn : 0 < n := by
    by_contra hn
    have hz : n = 0 := by omega
    subst n
    have hs' : endpointVertexPoint (γ.vertices (Fin.last 0)) ∉ C.disk.closedDisk := by
      simpa [γ.start] using hs
    apply hs'
    rcases ht with ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  obtain ⟨contacts, hcard, htrue, hdisjoint, hintersection⟩ := hcontacts
  have hwhole : ∀ i : Fin n,
      (endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.openDisk ∨
       endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk) →
      endpoint_oi_edge_side γ C i.val = true := by
    intro i hi
    exact (endpoint_oi_edge_side_class γ C i).mpr (hinside_edge i hi)
  have hboundary := endpoint_oi_change_vertex_boundary_of_inside_edges γ C ht hwhole
  have hcover := endpoint_oi_changes_covered_of_boundary γ C contacts hintersection hboundary
  have hone : ∀ ab ∈ contacts,
      ∀ i ∈ endpoint_oi_side_changes (endpoint_oi_edge_side γ C) n,
      ∀ j ∈ endpoint_oi_side_changes (endpoint_oi_edge_side γ C) n,
        ab.1 ≤ i + 1 → i + 1 ≤ ab.2 →
        ab.1 ≤ j + 1 → j + 1 ≤ ab.2 → i = j := by
    intro ab hab i hi j hj hai hib haj hjb
    have harm := endpoint_oi_crossing_inside_arm γ C ab.1 ab.2 hwhole (htrue ab hab)
    obtain ⟨ha, hab', hb, hc, _⟩ := htrue ab hab
    apply endpoint_oi_contact_unique_change_of_inside_arm γ C ab.1 ab.2
      ha hab' hb hc harm i j hai hib haj hjb
    · exact (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hj).2
  have hbound : (endpoint_oi_side_changes (endpoint_oi_edge_side γ C) n).card ≤ 2 :=
    (endpoint_oi_changes_le_contacts (endpoint_oi_edge_side γ C) n contacts
      hcover hone).trans hcard
  apply endpoint_oi_reconnect_of_sides ω γ C (endpoint_oi_edge_side γ C)
  · exact endpoint_oi_first_edge_outside γ C hn hs
  · simp [endpoint_oi_edge_side]
  · exact hbound
  · exact endpoint_oi_edge_side_class γ C

/-- Lemma 4.3, only the free endpoint is inside: retain the exterior prefix and
stop at its circle contact, without requiring the old free endpoint infinite. -/
theorem endpoint_reconnect_oi (ω : Environment) (s : Vertex) (n : ℕ)
    (γ : SAW s n) (C : EndpointLatticeCircle) (hCopen : C.isOpen ω)
    (hstart : endpointVertexPoint (γ.vertices 0) ∉ C.disk.boundary)
    (hfinish : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∉ C.disk.closedDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk) :
    EndpointReconnection ω γ C := by
  have hinside_edge : ∀ i : Fin n,
      (endpointVertexPoint (γ.vertices i.castSucc) ∈ C.disk.openDisk ∨
       endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk) →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk := by
    intro i hi
    rcases hi with hfirst | hlast
    · exact (lattice_inside_step C (γ.vertices i.castSucc) (γ.vertices i.succ)
        (γ.adjacent i) hfirst).1
    · have hsymm : latticeAdj (γ.vertices i.succ) (γ.vertices i.castSucc) := by
        have hstep := γ.adjacent i
        unfold latticeAdj at hstep ⊢
        simpa only [← neg_sub (γ.vertices i.castSucc).1 (γ.vertices i.succ).1,
          ← neg_sub (γ.vertices i.castSucc).2 (γ.vertices i.succ).2,
          Int.natAbs_neg] using hstep
      have hedges : edgeOfAdjacent (γ.vertices i.succ) (γ.vertices i.castSucc) hsymm =
          edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i) := by
        apply Subtype.ext
        exact Sym2.eq_swap
      simpa only [hedges] using
        (lattice_inside_step C (γ.vertices i.succ) (γ.vertices i.castSucc) hsymm hlast).1
  exact endpoint_reconnect_oi_of_inside_edges ω s n γ C hcontacts hs ht hinside_edge

end Q23.Repair

#print axioms Q23.Repair.endpoint_oi_prefix_edges_subset
#print axioms Q23.Repair.endpoint_oi_step_mem_prefix
#print axioms Q23.Repair.endpoint_oi_edge_trace_nonempty
#print axioms Q23.Repair.endpoint_oi_reconnect_of_index_cut
#print axioms Q23.Repair.endpoint_oi_side_changes_parity
#print axioms Q23.Repair.endpoint_oi_unique_side_change
#print axioms Q23.Repair.endpoint_oi_side_eq_of_no_change
#print axioms Q23.Repair.endpoint_oi_sides_before_after
#print axioms Q23.Repair.endpoint_oi_reconnect_of_sides
#print axioms Q23.Repair.endpoint_oi_edge_side_class
#print axioms Q23.Repair.endpoint_oi_step_start_in_trace
#print axioms Q23.Repair.endpoint_oi_step_end_in_trace
#print axioms Q23.Repair.endpoint_oi_first_edge_outside
#print axioms Q23.Repair.endpoint_oi_vertex_point_injective
#print axioms Q23.Repair.endpoint_oi_vertex_in_section_index
#print axioms Q23.Repair.endpoint_oi_change_vertex_boundary_of_inside_edges
#print axioms Q23.Repair.endpoint_oi_changes_covered_of_boundary
#print axioms Q23.Repair.endpoint_oi_contact_step_in_disk
#print axioms Q23.Repair.endpoint_oi_contact_change_at_end
#print axioms Q23.Repair.endpoint_oi_contact_unique_change_of_inside_arm
#print axioms Q23.Repair.endpoint_oi_crossing_inside_arm
#print axioms Q23.Repair.endpoint_oi_changes_le_contacts
#print axioms Q23.Repair.endpoint_reconnect_oi_of_inside_edges
#print axioms Q23.Repair.endpoint_reconnect_oi
