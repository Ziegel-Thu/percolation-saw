import RepairEndpointReconnectionData
import RepairEndpointOO
import RepairInsideStep
import RepairEndpointIO

namespace Q23.Repair

open Set

/-- If every original edge is wholly in the disk, the root itself is the
zero-step reconnection. In particular this does not require the original edges
(or the root) to be open. -/
theorem endpoint_ii_zero_of_edges_in_disk (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hγ : ∀ e ∈ walkEdges γ, endpointEdgeTrace e ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  let z : SAW s 0 := ⟨fun _ => s, rfl, fun i => Fin.elim0 i,
    fun i j _ => by apply Fin.ext; have := i.isLt; have := j.isLt; omega⟩
  have hz : walkEdges z = ∅ := by simp [walkEdges]
  apply endpoint_reconnection_of_changes ω γ C z
  · intro e h
    rcases h with ⟨he, _⟩ | ⟨he, _⟩
    · exact hγ e he
    · rw [hz] at he
      simp at he
  · intro e he _
    rw [hz] at he
    simp at he

/-- If the entire actual walk avoids the boundary, connectedness puts its
whole trace inside the disk; the zero-step result then applies. -/
theorem endpoint_ii_zero_of_no_boundary (ω : Environment) {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (havoid : Disjoint (endpointWalkTrace γ) C.disk.boundary) : EndpointReconnection ω γ C := by
  have hin := endpoint_inside_of_avoids_boundary C.disk (endpointWalkTrace γ)
    (endpoint_walk_trace_preconnected γ) havoid
    ⟨endpointVertexPoint s, Or.inl ⟨0, by simp, by simp, by rw [γ.start]⟩, hs⟩
  apply endpoint_ii_zero_of_edges_in_disk ω γ C
  intro e he p hp
  obtain ⟨x, _, hx⟩ := hin (endpoint_walk_edge_trace_subset γ e he hp)
  exact ⟨x, hx⟩

/-- On the actual open circle, walk in one fixed direction and stop at the
first of two distinct prescribed vertices. The other endpoint is not visited,
including when the first stop is the starting vertex. -/
theorem endpoint_ii_circle_first_of_two (ω : Environment) (C : EndpointLatticeCircle)
    (x a b : Vertex) (hopen : C.isOpen ω)
    (hx : endpointVertexPoint x ∈ C.disk.boundary)
    (ha : endpointVertexPoint a ∈ C.disk.boundary)
    (hb : endpointVertexPoint b ∈ C.disk.boundary) (hab : a ≠ b) :
    ∃ m : ℕ, ∃ p : SAW x m,
      ((p.vertices (Fin.last m) = a ∧ b ∉ Set.range p.vertices) ∨
       (p.vertices (Fin.last m) = b ∧ a ∉ Set.range p.vertices)) ∧
      (∀ i, endpointVertexPoint (p.vertices i) ∈ C.disk.boundary) ∧
      isOpenWalk ω p ∧
      (∀ e ∈ walkEdges p, endpointEdgeTrace e ⊆ C.disk.closedDisk) := by
  obtain ⟨m, p, hp, hpB, hpopen, hpdisk⟩ := lattice_circle_arc ω C x a hopen hx ha
  by_cases h : b ∈ Set.range p.vertices
  · obtain ⟨j, hj⟩ := h
    have hjm : j.val ≤ m := by have := j.isLt; omega
    let q := sawPrefix p hjm
    have hlast : q.vertices (Fin.last j.val) = b := by
      change p.vertices ((Fin.last j.val).castLE (by omega)) = b
      have heq : (Fin.last j.val).castLE (by omega : j.val + 1 ≤ m + 1) = j := Fin.ext rfl
      rw [heq, hj]
    refine ⟨j.val, q, Or.inr ⟨hlast, ?_⟩, ?_, sawPrefix_open ω p hjm hpopen, ?_⟩
    · rintro ⟨i, hi⟩
      have he : p.vertices (i.castLE (by omega)) = p.vertices (Fin.last m) := hi.trans hp.symm
      have hindex := congrArg Fin.val (p.injective he)
      simp only [Fin.val_castLE, Fin.val_last] at hindex
      have hjval : j.val = m := by have := i.isLt; omega
      have jeq : j = Fin.last m := Fin.ext (by simpa using hjval)
      apply hab
      rw [← hp, ← hj, jeq]
    · intro i
      exact hpB (i.castLE (by omega))
    · intro e he
      obtain ⟨i, _, hi⟩ := (endpoint_saw_prefix_edges p j.val hjm e).mp he
      exact hpdisk e (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  · exact ⟨m, p, Or.inl ⟨hp, h⟩, hpB, hpopen, hpdisk⟩

/-- Concrete support bookkeeping for a rooted open connector followed by an
actual exterior excursion. All omitted original edges are wholly in the disk;
all retained excursion edges have an outside point. -/
theorem endpoint_ii_reconnect_of_connector_excursion (ω : Environment)
    {s a : Vertex} {n r k : ℕ} (γ : SAW s n) (C : EndpointLatticeCircle)
    (ρ : SAW s r) (q : SAW a k)
    (hend : ρ.vertices (Fin.last r) = a)
    (hjoin : Set.range ρ.vertices ∩ Set.range q.vertices = {ρ.vertices (Fin.last r)})
    (hρopen : isOpenWalk ω ρ)
    (hρdisk : ∀ e ∈ walkEdges ρ, endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (hqoriginal : ∀ e ∈ walkEdges q, e ∈ walkEdges γ)
    (hqoutside : ∀ e ∈ walkEdges q, ¬ endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (homitted : ∀ e ∈ walkEdges γ, e ∉ walkEdges q →
      endpointEdgeTrace e ⊆ C.disk.closedDisk) : EndpointReconnection ω γ C := by
  classical
  obtain ⟨η, _, _, hη⟩ := endpoint_saw_concat ρ q hend hjoin
  apply endpoint_reconnection_of_changes ω γ C η
  · intro e hc
    rcases hc with ⟨heγ, heη⟩ | ⟨heη, heγ⟩
    · apply homitted e heγ
      intro heq
      exact heη (by rw [hη]; exact Finset.mem_union.mpr (Or.inr heq))
    · rw [hη] at heη
      rcases Finset.mem_union.mp heη with heρ | heq
      · exact hρdisk e heρ
      · exact (heγ (hqoriginal e heq)).elim
  · intro e heη hedisk
    rw [hη] at heη
    rcases Finset.mem_union.mp heη with heρ | heq
    · exact hρopen e heρ
    · exact (hqoutside e heq hedisk).elim

/-- The original walk stays inside until its first circle vertex and after its
last circle vertex. This uses only actual adjacent lattice steps. -/
theorem endpoint_ii_extreme_vertices_inside {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1))
    (hext : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary →
      a ≤ i ∧ i ≤ b)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk) :
    (∀ i : Fin (n + 1), i.val < a.val →
      endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk) ∧
    (∀ i : Fin (n + 1), b.val < i.val →
      endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk) := by
  have hsymm : ∀ {u v : Vertex}, latticeAdj u v → latticeAdj v u := by
    intro u v h
    unfold latticeAdj at *
    simpa only [← neg_sub u.1 v.1, ← neg_sub u.2 v.2, Int.natAbs_neg] using h
  have hpre : ∀ k : ℕ, ∀ (hk : k < n + 1), k < a.val →
      endpointVertexPoint (γ.vertices ⟨k, hk⟩) ∈ C.disk.openDisk := by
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
      exact ((lattice_inside_step C _ _ (γ.adjacent i) hprev).2).resolve_right hnot
  have hpost : ∀ d : ℕ, ∀ (hd : d ≤ n), b.val < n - d →
      endpointVertexPoint (γ.vertices ⟨n - d, by omega⟩) ∈ C.disk.openDisk := by
    intro d
    induction d with
    | zero =>
      intro hd _
      change endpointVertexPoint (γ.vertices ⟨n, by omega⟩) ∈ C.disk.openDisk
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
      have hprev' : endpointVertexPoint (γ.vertices i.succ) ∈ C.disk.openDisk := by
        convert hprev using 2
        apply congrArg γ.vertices
        apply Fin.ext
        dsimp [i]
        omega
      exact ((lattice_inside_step C _ _ (hsymm (γ.adjacent i)) hprev').2).resolve_right hnot
  refine ⟨?_, ?_⟩
  · intro i hi
    exact hpre i.val i.isLt hi
  · intro i hi
    have hh := hpost (n - i.val) (by have := i.isLt; omega) (by have := i.isLt; omega)
    convert hh using 2
    apply congrArg γ.vertices
    apply Fin.ext
    change i.val = n - (n - i.val)
    have := i.isLt
    omega

/-- If the path hits the circle with both ends inside, there are exactly two
ordered true contact sections. Their intermediate part is the only possible
exterior excursion. -/
theorem endpoint_ii_two_crossing_sections {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1))
    (hext : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary →
      a ≤ i ∧ i ≤ b)
    (haB : endpointVertexPoint (γ.vertices a) ∈ C.disk.boundary)
    (hbB : endpointVertexPoint (γ.vertices b) ∈ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk) :
    ∃ u v : ℕ, a.val ≤ u ∧ u < v ∧ v ≤ b.val ∧
      endpointTrueCrossing C.disk γ a.val u ∧ endpointTrueCrossing C.disk γ v b.val ∧
      (∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary ↔
        (a.val ≤ i.val ∧ i.val ≤ u) ∨ (v ≤ i.val ∧ i.val ≤ b.val)) := by
  classical
  obtain ⟨hpre, hpost⟩ := endpoint_ii_extreme_vertices_inside γ C a b hext hs ht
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
    have hii := hpre i (by omega)
    have hji := hpost j (by omega)
    rcases hop with ⟨_, hout⟩ | ⟨_, hout⟩
    · obtain ⟨x, _, hx⟩ := hji
      exact hout ⟨x, hx⟩
    · obtain ⟨x, _, hx⟩ := hii
      exact hout ⟨x, hx⟩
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
  refine ⟨u₂, v₁, ?_, hu_lt_v, ?_, ?_, ?_, ?_⟩
  · simpa [hfirst] using hucross.2.1
  · simpa [hlast] using hvcross.2.1
  · simpa [hfirst] using hucross
  · simpa [hlast] using hvcross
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

/-- The vertices strictly between the two true crossings lie outside. -/
theorem endpoint_ii_between_crossings_outside {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1)) (u v : ℕ)
    (huv : u < v) (hvb : v ≤ b.val)
    (hfirst : endpointTrueCrossing C.disk γ a.val u)
    (hrange : ∀ i : Fin (n + 1), endpointVertexPoint (γ.vertices i) ∈ C.disk.boundary ↔
      (a.val ≤ i.val ∧ i.val ≤ u) ∨ (v ≤ i.val ∧ i.val ≤ b.val))
    (hpre : ∀ i : Fin (n + 1), i.val < a.val →
      endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk) :
    u + 1 < v ∧ ∀ i : Fin (n + 1), u < i.val → i.val < v →
      endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk := by
  rcases hfirst with ⟨_, _, hun, _, i, j, hi, hj, hop⟩
  have hii := hpre i (by omega)
  have hjout : endpointVertexPoint (γ.vertices j) ∉ C.disk.closedDisk := by
    rcases hop with ⟨_, hout⟩ | ⟨_, hout⟩
    · exact hout
    · obtain ⟨x, _, hx⟩ := hii
      exact (hout ⟨x, hx⟩).elim
  have hjnot : endpointVertexPoint (γ.vertices j) ∉ C.disk.boundary := by
    rintro ⟨x, _, hx⟩
    exact hjout ⟨x, hx⟩
  have hgap : u + 1 < v := by
    by_contra hh
    apply hjnot
    apply (hrange j).mpr
    right
    constructor <;> omega
  have hstate : ∀ k : ℕ, ∀ (hk : k < n + 1), u < k → k < v →
      endpointVertexPoint (γ.vertices ⟨k, hk⟩) ∉ C.disk.closedDisk := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hlow hhigh
      by_cases hbase : k = u + 1
      · have heq : (⟨k, hk⟩ : Fin (n + 1)) = j := Fin.ext (by change k = j.val; omega)
        rw [heq]
        exact hjout
      · let t : Fin n := ⟨k - 1, by omega⟩
        have hprev := ih (k - 1) (by omega) (by omega) (by omega) (by omega)
        have hprev' : endpointVertexPoint (γ.vertices t.castSucc) ∉ C.disk.closedDisk := by
          convert hprev using 2
          apply congrArg (fun t : Fin (n + 1) => endpointVertexPoint (γ.vertices t))
          apply Fin.ext
          rfl
        have hnot : endpointVertexPoint (γ.vertices t.succ) ∉ C.disk.boundary := by
          intro hB
          have hr := (hrange t.succ).mp hB
          have hval : t.succ.val = k := by dsimp [t]; omega
          rcases hr with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
        have hcurr := endpoint_outside_step C _ _ (γ.adjacent t) hprev' hnot
        convert hcurr using 2
        apply congrArg (fun t : Fin (n + 1) => endpointVertexPoint (γ.vertices t))
        apply Fin.ext
        dsimp [t]
        omega
  exact ⟨hgap, fun t ht ht' => hstate t.val t.isLt ht ht'⟩

/-- All edges omitted by cutting at the two exterior-facing contact vertices
are contained in the closed disk; each retained middle edge has an outside
point, even the boundary-touching ones. -/
theorem endpoint_ii_excursion_edge_facts {s : Vertex} {n : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (a b : Fin (n + 1)) (u v : ℕ)
    (hgap : u + 1 < v)
    (hfirst : endpointTrueCrossing C.disk γ a.val u)
    (hsecond : endpointTrueCrossing C.disk γ v b.val)
    (hpre : ∀ i : Fin (n + 1), i.val < a.val →
      endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk)
    (hpost : ∀ i : Fin (n + 1), b.val < i.val →
      endpointVertexPoint (γ.vertices i) ∈ C.disk.openDisk)
    (hout : ∀ i : Fin (n + 1), u < i.val → i.val < v →
      endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk) :
    (∀ i : Fin n, i.val < u ∨ v ≤ i.val →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) ∧
    (∀ i : Fin n, u ≤ i.val → i.val < v →
      ¬ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) := by
  have hsymm : ∀ {x y : Vertex}, latticeAdj x y → latticeAdj y x := by
    intro x y h
    unfold latticeAdj at *
    simpa only [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, Int.natAbs_neg] using h
  constructor
  · intro i hi
    rcases hi with hi | hi
    · by_cases hia : i.val < a.val
      · exact (lattice_inside_step C _ _ (γ.adjacent i) (hpre i.castSucc hia)).1
      · rw [endpoint_edge_trace_adjacent]
        intro p hp
        have hB := hfirst.2.2.2.1 (Or.inr ⟨i, by omega, hi, hp⟩)
        obtain ⟨x, _, hx⟩ := hB
        exact ⟨x, hx⟩
    · by_cases hib : i.val < b.val
      · rw [endpoint_edge_trace_adjacent]
        intro p hp
        have hB := hsecond.2.2.2.1 (Or.inr ⟨i, hi, hib, hp⟩)
        obtain ⟨x, _, hx⟩ := hB
        exact ⟨x, hx⟩
      · have hh := (lattice_inside_step C _ _ (hsymm (γ.adjacent i))
          (hpost i.succ (by simp only [Fin.val_succ]; omega))).1
        rw [endpoint_edge_trace_adjacent] at hh ⊢
        simpa only [segment_symm] using hh
  · intro i hiu hiv hsub
    rw [endpoint_edge_trace_adjacent] at hsub
    by_cases heq : i.val = u
    · exact hout i.succ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega) (hsub (right_mem_segment ℝ _ _))
    · exact hout i.castSucc (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega) (hsub (left_mem_segment ℝ _ _))

/-- The actual indexed middle section of a self-avoiding walk. -/
def endpoint_ii_middle {s : Vertex} {n : ℕ} (γ : SAW s n)
    (u v : ℕ) (huv : u ≤ v) (hv : v ≤ n) :
    SAW (γ.vertices ⟨u, by omega⟩) (v - u) where
  vertices i := γ.vertices ⟨u + i.val, by have := i.isLt; omega⟩
  start := by congr 1
  adjacent := by
    intro i
    exact γ.adjacent ⟨u + i.val, by have := i.isLt; omega⟩
  injective := by
    intro i j h
    have hh := congrArg Fin.val (γ.injective h)
    apply Fin.ext
    simp only at hh
    omega

theorem endpoint_ii_middle_edges {s : Vertex} {n : ℕ} (γ : SAW s n)
    (u v : ℕ) (huv : u ≤ v) (hv : v ≤ n) (e : Edge) :
    e ∈ walkEdges (endpoint_ii_middle γ u v huv hv) ↔
      ∃ i : Fin n, u ≤ i.val ∧ i.val < v ∧
        edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i) = e := by
  classical
  simp only [walkEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    let j : Fin n := ⟨u + i.val, by have := i.isLt; omega⟩
    refine ⟨j, by simp [j], by dsimp [j]; have := i.isLt; omega, ?_⟩
    apply Eq.trans _ hi
    apply Subtype.ext
    rfl
  · rintro ⟨i, hui, hiv, hi⟩
    let j : Fin (v - u) := ⟨i.val - u, by have := i.isLt; omega⟩
    refine ⟨j, ?_⟩
    apply Eq.trans _ hi
    apply Subtype.ext
    have hval : u + j.val = i.val := by simp only [j]; omega
    dsimp [endpoint_ii_middle, edgeOfAdjacent]
    congr 2 <;> apply Fin.ext <;> simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ] <;> omega

/-- Reverse a real SAW, preserving exactly its vertex and edge sets. -/
theorem endpoint_ii_reverse {s : Vertex} {n : ℕ} (p : SAW s n) :
    ∃ q : SAW (p.vertices (Fin.last n)) n,
      q.vertices (Fin.last n) = s ∧
      Set.range q.vertices = Set.range p.vertices ∧ walkEdges q = walkEdges p := by
  have hsymm : ∀ {x y : Vertex}, latticeAdj x y → latticeAdj y x := by
    intro x y h
    unfold latticeAdj at *
    simpa only [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, Int.natAbs_neg] using h
  let q : SAW (p.vertices (Fin.last n)) n :=
    ⟨fun i => p.vertices i.rev, by simp, by
      intro i
      have h := hsymm (p.adjacent i.rev)
      simpa only [Fin.rev_castSucc, Fin.rev_succ] using h,
      p.injective.comp Fin.rev_injective⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q] using p.start
  · change Set.range (fun i : Fin (n + 1) => p.vertices i.rev) = Set.range p.vertices
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, by simp⟩
  · classical
    ext e
    simp only [walkEdges, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i.rev, ?_⟩
      apply Eq.trans _ hi
      apply Subtype.ext
      simp only [edgeOfAdjacent, q, Fin.rev_castSucc, Fin.rev_succ]
      exact Sym2.eq_swap
    · rintro ⟨i, hi⟩
      refine ⟨i.rev, ?_⟩
      apply Eq.trans _ hi
      apply Subtype.ext
      simp only [edgeOfAdjacent, q, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
      exact Sym2.eq_swap

/-- The inside first-hit prefix, an arc that stops before the other excursion
endpoint, and the entire exterior excursion concatenate without collisions. -/
theorem endpoint_ii_join_first_arc_excursion (ω : Environment)
    {s a : Vertex} {n l m k : ℕ} (γ : SAW s n) (C : EndpointLatticeCircle)
    (p : SAW s l) (α : SAW (p.vertices (Fin.last l)) m) (q : SAW a k)
    (hpB : endpointVertexPoint (p.vertices (Fin.last l)) ∈ C.disk.boundary)
    (hpI : ∀ i : Fin (l + 1), i.val < l →
      endpointVertexPoint (p.vertices i) ∈ C.disk.openDisk)
    (hαend : α.vertices (Fin.last m) = a)
    (hαB : ∀ i, endpointVertexPoint (α.vertices i) ∈ C.disk.boundary)
    (hαavoid : q.vertices (Fin.last k) ∉ Set.range α.vertices)
    (hqB : endpointVertexPoint (q.vertices (Fin.last k)) ∈ C.disk.boundary)
    (hqout : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k →
      endpointVertexPoint (q.vertices i) ∉ C.disk.closedDisk)
    (hpopen : isOpenWalk ω p) (hαopen : isOpenWalk ω α)
    (hpdisk : ∀ e ∈ walkEdges p, endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (hαdisk : ∀ e ∈ walkEdges α, endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (hqoriginal : ∀ e ∈ walkEdges q, e ∈ walkEdges γ)
    (hqoutside : ∀ e ∈ walkEdges q, ¬ endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (homitted : ∀ e ∈ walkEdges γ, e ∉ walkEdges q →
      endpointEdgeTrace e ⊆ C.disk.closedDisk) : EndpointReconnection ω γ C := by
  classical
  have hab : endpointVertexPoint a ∈ C.disk.boundary := by rw [← hαend]; exact hαB _
  have hqnotin (i : Fin (k + 1)) : endpointVertexPoint (q.vertices i) ∉ C.disk.openDisk := by
    by_cases hi : i = 0
    · subst i
      rw [q.start]
      rw [C.disk.boundary_eq_closed_sdiff_open] at hab
      exact hab.2
    by_cases hj : i = Fin.last k
    · subst i
      rw [C.disk.boundary_eq_closed_sdiff_open] at hqB
      exact hqB.2
    · intro hin
      obtain ⟨x, _, hx⟩ := hin
      exact hqout i hi hj ⟨x, hx⟩
  have hjoin1 : Set.range p.vertices ∩ Set.range α.vertices = {p.vertices (Fin.last l)} := by
    ext x
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hbl : endpointVertexPoint (p.vertices i) ∈ C.disk.boundary := by rw [hi, ← hj]; exact hαB j
      have hiL : i = Fin.last l := by
        apply Fin.ext
        simp only [Fin.val_last]
        by_contra h
        have hil : i.val < l := by have := i.isLt; omega
        rw [C.disk.boundary_eq_closed_sdiff_open] at hbl
        exact hbl.2 (hpI i hil)
      simpa only [Set.mem_singleton_iff, ← hi, hiL]
    · intro hx
      have hx' : x = p.vertices (Fin.last l) := by simpa using hx
      constructor
      · exact ⟨Fin.last l, hx'.symm⟩
      · exact ⟨0, α.start.trans hx'.symm⟩
  obtain ⟨ρ, hρlast, hρrange, hρedges⟩ := endpoint_saw_concat p α rfl hjoin1
  have hαq : ∀ i : Fin (m + 1), ∀ j : Fin (k + 1),
      α.vertices i = q.vertices j → α.vertices i = a := by
    intro i j heq
    by_cases hj0 : j = 0
    · simpa [hj0, q.start] using heq
    by_cases hjlast : j = Fin.last k
    · apply False.elim
      apply hαavoid
      exact ⟨i, by simpa [hjlast] using heq⟩
    · have hout := hqout j hj0 hjlast
      have hb := hαB i
      rw [heq] at hb
      obtain ⟨x, _, hx⟩ := hb
      exact (hout ⟨x, hx⟩).elim
  have hjoin2 : Set.range ρ.vertices ∩ Set.range q.vertices = {ρ.vertices (Fin.last (l + m))} := by
    rw [hρrange, hρlast, hαend]
    ext x
    constructor
    · rintro ⟨hleft, ⟨j, hj⟩⟩
      rcases hleft with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hiL : i = Fin.last l := by
          apply Fin.ext
          simp only [Fin.val_last]
          by_contra h
          have hil : i.val < l := by have := i.isLt; omega
          have hin := hpI i hil
          rw [hi, ← hj] at hin
          exact hqnotin j hin
        have heq : α.vertices 0 = q.vertices j := by rw [α.start, ← hiL, hi, ← hj]
        have := hαq 0 j heq
        simpa only [Set.mem_singleton_iff, ← hj] using (heq.symm.trans this)
      · have heq : α.vertices i = q.vertices j := hi.trans hj.symm
        have := hαq i j heq
        simpa only [Set.mem_singleton_iff, ← hi] using this
    · intro hx
      have hx' : x = a := by simpa using hx
      constructor
      · right; exact ⟨Fin.last m, hαend.trans hx'.symm⟩
      · exact ⟨0, q.start.trans hx'.symm⟩
  apply endpoint_ii_reconnect_of_connector_excursion ω γ C ρ q (hρlast.trans hαend) hjoin2
  · intro e he
    rw [hρedges] at he
    rcases Finset.mem_union.mp he with he | he
    · exact hpopen e he
    · exact hαopen e he
  · intro e he
    rw [hρedges] at he
    rcases Finset.mem_union.mp he with he | he
    · exact hpdisk e he
    · exact hαdisk e he
  · exact hqoriginal
  · exact hqoutside
  · exact homitted

/-- Given the two exterior-facing indices, glue the first-hit root prefix to
whichever endpoint is first on the fixed circle arc, then traverse the entire
original indexed excursion in the appropriate direction. -/
theorem endpoint_ii_reconnect_of_indexed_excursion (ω : Environment)
    {s : Vertex} {n l : ℕ} (γ : SAW s n) (C : EndpointLatticeCircle)
    (hCopen : C.isOpen ω) (p : SAW s l)
    (hpB : endpointVertexPoint (p.vertices (Fin.last l)) ∈ C.disk.boundary)
    (hpI : ∀ i : Fin (l + 1), i.val < l →
      endpointVertexPoint (p.vertices i) ∈ C.disk.openDisk)
    (hpopen : isOpenWalk ω p)
    (hpdisk : ∀ e ∈ walkEdges p, endpointEdgeTrace e ⊆ C.disk.closedDisk)
    (a b : Fin (n + 1)) (u v : ℕ) (huv : u < v) (hvb : v ≤ b.val)
    (hfirst : endpointTrueCrossing C.disk γ a.val u)
    (hsecond : endpointTrueCrossing C.disk γ v b.val)
    (hout : ∀ i : Fin (n + 1), u < i.val → i.val < v →
      endpointVertexPoint (γ.vertices i) ∉ C.disk.closedDisk)
    (hremoved : ∀ i : Fin n, i.val < u ∨ v ≤ i.val →
      endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk)
    (hretained : ∀ i : Fin n, u ≤ i.val → i.val < v →
      ¬ endpointEdgeTrace (edgeOfAdjacent (γ.vertices i.castSucc)
        (γ.vertices i.succ) (γ.adjacent i)) ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  classical
  have hv : v ≤ n := by have := b.isLt; omega
  have hu : u ≤ v := by omega
  let A : Vertex := γ.vertices ⟨u, by omega⟩
  let B : Vertex := γ.vertices ⟨v, by omega⟩
  let q : SAW A (v - u) := endpoint_ii_middle γ u v hu hv
  have hqend : q.vertices (Fin.last (v - u)) = B := by
    change γ.vertices ⟨u + (v - u), by omega⟩ = γ.vertices ⟨v, by omega⟩
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  have hAB : A ≠ B := by
    intro he
    have hi := congrArg Fin.val (γ.injective he)
    simp only [Fin.val_mk] at hi
    omega
  have hA : endpointVertexPoint A ∈ C.disk.boundary := by
    apply hfirst.2.2.2.1
    exact Or.inl ⟨⟨u, by omega⟩, hfirst.2.1, le_rfl, rfl⟩
  have hB : endpointVertexPoint B ∈ C.disk.boundary := by
    apply hsecond.2.2.2.1
    exact Or.inl ⟨⟨v, by omega⟩, le_rfl, hsecond.2.1, rfl⟩
  have hqout : ∀ i : Fin (v - u + 1), i ≠ 0 → i ≠ Fin.last (v - u) →
      endpointVertexPoint (q.vertices i) ∉ C.disk.closedDisk := by
    intro i hi0 hilast
    have h0 : 0 < i.val := by
      by_contra hh
      apply hi0
      apply Fin.ext
      simp only [Fin.val_zero]
      omega
    have hlast : i.val < v - u := by
      by_contra hh
      apply hilast
      apply Fin.ext
      simp only [Fin.val_last]
      have := i.isLt
      omega
    change endpointVertexPoint (γ.vertices ⟨u + i.val, by have := i.isLt; omega⟩) ∉
      C.disk.closedDisk
    apply hout ⟨u + i.val, by have := i.isLt; omega⟩ <;> simp only [Fin.val_mk] <;> omega
  have hqoriginal : ∀ e ∈ walkEdges q, e ∈ walkEdges γ := by
    intro e he
    obtain ⟨i, _, _, hi⟩ := (endpoint_ii_middle_edges γ u v hu hv e).mp he
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hqoutside : ∀ e ∈ walkEdges q, ¬ endpointEdgeTrace e ⊆ C.disk.closedDisk := by
    intro e he
    obtain ⟨i, hiu, hiv, hi⟩ := (endpoint_ii_middle_edges γ u v hu hv e).mp he
    rw [← hi]
    exact hretained i hiu hiv
  have homitted : ∀ e ∈ walkEdges γ, e ∉ walkEdges q →
      endpointEdgeTrace e ⊆ C.disk.closedDisk := by
    intro e he hn
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    have hnotmiddle : ¬ (u ≤ i.val ∧ i.val < v) := by
      intro hm
      apply hn
      exact (endpoint_ii_middle_edges γ u v hu hv e).mpr ⟨i, hm.1, hm.2, hi⟩
    rw [← hi]
    exact hremoved i (by omega)
  obtain ⟨m, α, hends, hαB, hαopen, hαdisk⟩ :=
    endpoint_ii_circle_first_of_two ω C (p.vertices (Fin.last l)) A B hCopen hpB hA hB hAB
  rcases hends with ⟨hαend, hαavoid⟩ | ⟨hαend, hαavoid⟩
  · apply endpoint_ii_join_first_arc_excursion ω γ C p α q hpB hpI hαend hαB
    · simpa only [hqend] using hαavoid
    · simpa only [hqend] using hB
    · exact hqout
    · exact hpopen
    · exact hαopen
    · exact hpdisk
    · exact hαdisk
    · exact hqoriginal
    · exact hqoutside
    · exact homitted
  · obtain ⟨qr, hqrend, hqrrange, hqredges⟩ := endpoint_ii_reverse q
    have hqrout : ∀ i : Fin (v - u + 1), i ≠ 0 → i ≠ Fin.last (v - u) →
        endpointVertexPoint (qr.vertices i) ∉ C.disk.closedDisk := by
      intro i hi0 hilast
      have hiRange : qr.vertices i ∈ Set.range q.vertices := by
        rw [← hqrrange]
        exact ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hiRange
      have hj0 : j ≠ 0 := by
        intro he
        have hval : qr.vertices i = qr.vertices (Fin.last (v - u)) := by
          exact (hj.symm.trans (by simpa only [he] using q.start)).trans hqrend.symm
        exact hilast (qr.injective hval)
      have hjlast : j ≠ Fin.last (v - u) := by
        intro he
        have hval : qr.vertices i = qr.vertices 0 := by
          rw [qr.start, ← hj, he]
        exact hi0 (qr.injective hval)
      rw [← hj]
      exact hqout j hj0 hjlast
    apply endpoint_ii_join_first_arc_excursion ω γ C p α qr hpB hpI
      (hαend.trans hqend.symm) hαB
    · simpa only [hqrend] using hαavoid
    · simpa only [hqrend] using hA
    · exact hqrout
    · exact hpopen
    · exact hαopen
    · exact hpdisk
    · exact hαdisk
    · simpa only [hqredges] using hqoriginal
    · simpa only [hqredges] using hqoutside
    · simpa only [hqredges] using homitted

/-- Both-inside reconnection from an actual open first-boundary prefix. -/
theorem endpoint_ii_of_first_boundary_prefix (ω : Environment) {s : Vertex} {n l : ℕ}
    (γ : SAW s n) (C : EndpointLatticeCircle) (hCopen : C.isOpen ω)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk)
    (p : SAW s l)
    (hpB : endpointVertexPoint (p.vertices (Fin.last l)) ∈ C.disk.boundary)
    (hpI : ∀ i : Fin (l + 1), i.val < l →
      endpointVertexPoint (p.vertices i) ∈ C.disk.openDisk)
    (hpopen : isOpenWalk ω p)
    (hpdisk : ∀ e ∈ walkEdges p, endpointEdgeTrace e ⊆ C.disk.closedDisk) :
    EndpointReconnection ω γ C := by
  by_cases hzero : Disjoint (endpointWalkTrace γ) C.disk.boundary
  · exact endpoint_ii_zero_of_no_boundary ω γ C hs hzero
  · obtain ⟨a, b, _, haB, hbB, hext⟩ := endpoint_boundary_extremes γ C
      (endpoint_boundary_vertex_of_crossings γ C hcontacts hzero)
    obtain ⟨hpre, hpost⟩ := endpoint_ii_extreme_vertices_inside γ C a b hext hs ht
    obtain ⟨u, v, _, huv, hvb, hfirst, hsecond, hrange⟩ :=
      endpoint_ii_two_crossing_sections γ C a b hext haB hbB hcontacts hs ht
    obtain ⟨hgap, hout⟩ := endpoint_ii_between_crossings_outside γ C a b u v huv hvb
      hfirst hrange hpre
    obtain ⟨hremoved, hretained⟩ := endpoint_ii_excursion_edge_facts γ C a b u v hgap
      hfirst hsecond hpre hpost hout
    exact endpoint_ii_reconnect_of_indexed_excursion ω γ C hCopen p hpB hpI hpopen hpdisk
      a b u v huv hvb hfirst hsecond hout hremoved hretained

#print axioms endpoint_ii_of_first_boundary_prefix
#print axioms endpoint_ii_reconnect_of_indexed_excursion
#print axioms endpoint_ii_join_first_arc_excursion
#print axioms endpoint_ii_reverse
#print axioms endpoint_ii_middle_edges
#print axioms endpoint_ii_excursion_edge_facts
#print axioms endpoint_ii_between_crossings_outside
#print axioms endpoint_ii_two_crossing_sections
#print axioms endpoint_ii_extreme_vertices_inside
#print axioms endpoint_ii_zero_of_edges_in_disk
#print axioms endpoint_ii_circle_first_of_two
#print axioms endpoint_ii_reconnect_of_connector_excursion

/-- Lemma 4.3, both endpoints inside: preserve the possible middle exterior
excursion; the no-exterior-edge case permits the zero-step output. -/
theorem endpoint_reconnect_ii (ω : Environment) (s : Vertex) (n : ℕ)
    (γ : SAW s n) (C : EndpointLatticeCircle) (hCopen : C.isOpen ω)
    (hstart : endpointVertexPoint (γ.vertices 0) ∉ C.disk.boundary)
    (hfinish : endpointVertexPoint (γ.vertices (Fin.last n)) ∉ C.disk.boundary)
    (hcontacts : endpointAtMostTwoCrossings C.disk γ)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (ht : endpointVertexPoint (γ.vertices (Fin.last n)) ∈ C.disk.openDisk)
    (hroot : endpointOpenRootConnection ω s C.disk) : EndpointReconnection ω γ C := by
  obtain ⟨l, p, hpB, hpI, hpopen, hpdisk⟩ :=
    io_first_boundary_prefix ω s C hs hroot (lattice_inside_step C)
  exact endpoint_ii_of_first_boundary_prefix ω γ C hCopen hcontacts hs ht p hpB hpI hpopen hpdisk

end Q23.Repair

#print axioms Q23.Repair.endpoint_reconnect_ii
