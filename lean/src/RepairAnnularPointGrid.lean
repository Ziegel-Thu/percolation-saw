import RepairAnnularPrescribedLinkage
import RepairDryWellArmOrder

open Set
namespace Q23.Repair

/-- The actual cylindrical graph after contracting the contact paths. The
condition records original vertex identities in circles/tracks, not just a
combinatorial adjacency graph. The topological contraction is not assumed
to follow from the original drawn annulus by this definition. -/
structure AnnularPointGrid (G : FiniteMultigraph) (n : ℕ) where
  row : Fin (2*n+2) → GraphCycle G
  rail : Fin (2*n+2) → GraphPath G
  contact : (r t : Fin (2*n+2)) → Fin ((rail t).length+1)
  contact_exact : ∀ r t, (row r).vertexSet ∩ (rail t).vertexSet =
    {(rail t).vertex (contact r t)}
  contact_order : ∀ r r' t, r.val < r'.val → (contact r t).val < (contact r' t).val
  rows_disjoint : ∀ r r', r ≠ r' → Disjoint (row r).vertexSet (row r').vertexSet
  rails_disjoint : ∀ t t', t ≠ t' → Disjoint (rail t).vertexSet (rail t').vertexSet

namespace AnnularPointGrid
variable {G : FiniteMultigraph} {n : ℕ} (A : AnnularPointGrid G n)

def middle : Fin (2*n+2) := ⟨n,by omega⟩
def outer (i : Fin n) : Fin (2*n+2) := ⟨i.val,by have := i.isLt; omega⟩
def inner (i : Fin n) : Fin (2*n+2) := ⟨n+1+i.val,by have := i.isLt; omega⟩

def point (r t : Fin (2*n+2)) : G.Vertex := (A.rail t).vertex (A.contact r t)

/-- Literal original edges of a cylindrical grid; ambient chords are excluded. -/
def edgeSupport : Set G.Edge := (⋃ i, (A.row i).edgeSet) ∪ ⋃ i, (A.rail i).edgeSet

theorem point_row (r t : Fin (2*n+2)) : A.point r t ∈ (A.row r).vertexSet := by
  have h : A.point r t ∈ (A.row r).vertexSet ∩ (A.rail t).vertexSet := by
    rw [A.contact_exact]
    rfl
  exact h.1

theorem point_rail (r t : Fin (2*n+2)) : A.point r t ∈ (A.rail t).vertexSet :=
  ⟨A.contact r t,rfl⟩

theorem row_rail_unique (r t) {v : G.Vertex} (hr : v ∈ (A.row r).vertexSet)
    (ht : v ∈ (A.rail t).vertexSet) : v = A.point r t := by
  have h : v ∈ (A.row r).vertexSet ∩ (A.rail t).vertexSet := ⟨hr,ht⟩
  rwa [A.contact_exact] at h

end AnnularPointGrid

/-- Record exactly the rail vertex and edge interval; all selected segments
are genuine pieces of one supplied path. -/
structure AnnularRailInterval {G : FiniteMultigraph} (P : GraphPath G)
    (lo hi : Fin (P.length+1)) where
  path : GraphPath G
  starts : path.start = P.vertex lo
  finishes : path.finish = P.vertex hi
  vertices : path.vertexSet =
    {v | ∃ j : Fin (P.length+1), lo.val ≤ j.val ∧ j.val ≤ hi.val ∧ P.vertex j = v}
  edges : path.edgeSet =
    {e | ∃ j : Fin P.length, lo.val ≤ j.val ∧ j.val < hi.val ∧ P.edge j = e}

namespace AnnularRailInterval
variable {G : FiniteMultigraph} {P : GraphPath G} {lo hi : Fin (P.length+1)}

theorem exists_of_le (hle : lo.val ≤ hi.val) : Nonempty (AnnularRailInterval P lo hi) := by
  obtain ⟨Q,_,hs,ht,hV,hE⟩ := P.interval_exact lo hi hle
  exact ⟨⟨Q,hs,ht,hV,hE⟩⟩

theorem vertex_subset (F : AnnularRailInterval P lo hi) : F.path.vertexSet ⊆ P.vertexSet := by
  rw [F.vertices]
  rintro _ ⟨i,_,_,rfl⟩
  exact ⟨i,rfl⟩

theorem edge_subset (F : AnnularRailInterval P lo hi) : F.path.edgeSet ⊆ P.edgeSet := by
  rw [F.edges]
  rintro _ ⟨i,_,_,rfl⟩
  exact ⟨i,rfl⟩

theorem vertex_of_index (F : AnnularRailInterval P lo hi) (i : Fin (P.length+1))
    (hlo : lo.val ≤ i.val) (hhi : i.val ≤ hi.val) : P.vertex i ∈ F.path.vertexSet :=
  F.vertices.symm ▸ ⟨i,hlo,hhi,rfl⟩

theorem index_of_vertex (F : AnnularRailInterval P lo hi) (i : Fin (P.length+1))
    (h : P.vertex i ∈ F.path.vertexSet) : lo.val ≤ i.val ∧ i.val ≤ hi.val := by
  rw [F.vertices] at h
  obtain ⟨j,hlo,hhi,hj⟩ := h
  rw [P.vertex_injective hj] at hlo hhi
  exact ⟨hlo,hhi⟩

theorem disjoint_of_intervals (F : AnnularRailInterval P lo hi)
    {lo' hi' : Fin (P.length+1)} (F' : AnnularRailInterval P lo' hi')
    (h : hi.val < lo'.val) : Disjoint F.path.vertexSet F'.path.vertexSet := by
  refine Set.disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨i,hi⟩ := F.vertex_subset hv
  subst v
  have h₁ := F.index_of_vertex i hv
  have h₂ := F'.index_of_vertex i hw
  omega
end AnnularRailInterval

namespace AnnularPointGrid
variable {G : FiniteMultigraph} {n : ℕ} (A : AnnularPointGrid G n)

theorem interval_hits_row_iff {t r : Fin (2*n+2)} {lo hi : Fin ((A.rail t).length+1)}
    (F : AnnularRailInterval (A.rail t) lo hi) :
    A.point r t ∈ F.path.vertexSet ↔
      lo.val ≤ (A.contact r t).val ∧ (A.contact r t).val ≤ hi.val := by
  constructor
  · exact F.index_of_vertex _
  · rintro ⟨hlo,hhi⟩
    exact F.vertex_of_index _ hlo hhi

theorem row_interval_disjoint {t r : Fin (2*n+2)} {lo hi : Fin ((A.rail t).length+1)}
    (F : AnnularRailInterval (A.rail t) lo hi)
    (h : (A.contact r t).val < lo.val ∨ hi.val < (A.contact r t).val) :
    Disjoint (A.row r).vertexSet F.path.vertexSet := by
  refine Set.disjoint_left.mpr ?_
  intro v hv hw
  have he := A.row_rail_unique r t hv (F.vertex_subset hw)
  subst v
  have ht := (A.interval_hits_row_iff F).mp hw
  rcases h with h | h <;> omega

theorem row_interval_singleton {t r : Fin (2*n+2)} {lo hi : Fin ((A.rail t).length+1)}
    (F : AnnularRailInterval (A.rail t) lo hi)
    (hlo : lo.val ≤ (A.contact r t).val) (hhi : (A.contact r t).val ≤ hi.val) :
    (A.row r).vertexSet ∩ F.path.vertexSet = {A.point r t} := by
  ext v
  constructor
  · rintro ⟨hv,hw⟩
    exact A.row_rail_unique r t hv (F.vertex_subset hw)
  · intro h
    have he : v = A.point r t := h
    subst v
    exact ⟨A.point_row r t,(A.interval_hits_row_iff F).mpr ⟨hlo,hhi⟩⟩

/-- Choose the middle row's actual first-connection arc, and inject n spare
rails into the unused-contact set. -/
theorem select_middle_arc (a b : Fin (2*n+2)) (hab : a ≠ b) :
    ∃ (J : GraphPath G) (spare : Fin n ↪ Fin (2*n+2)),
      J.start = A.point middle a ∧ J.finish = A.point middle b ∧
      J.vertexSet ⊆ (A.row middle).vertexSet ∧ J.edgeSet ⊆ (A.row middle).edgeSet ∧
      ∀ i, Disjoint J.vertexSet (A.rail (spare i)).vertexSet := by
  classical
  have h (t : Fin (2*n+2)) : ∃ j : Fin (A.row middle).length,
      (A.row middle).vertex j = A.point middle t := A.point_row middle t
  choose c hc using h
  let contact : Fin (2*n+2) ↪ Fin (A.row middle).length := ⟨c,by
    intro i j he
    by_contra hne
    have hh := (hc i).symm.trans ((congrArg (A.row middle).vertex he).trans (hc j))
    exact Set.disjoint_left.mp (A.rails_disjoint i j hne)
      (A.point_rail middle i) (hh.symm ▸ A.point_rail middle j)⟩
  obtain ⟨J,F,hJs,hJt,hJV,hJE,hFn,havoid⟩ :=
    annular_middle_arc_spare_contacts (A.row middle) n contact a b hab
  let f : Fin n ↪ Fin F.card := Fin.castLEEmb hFn
  let g : Fin F.card ≃ F := (Fin.castOrderIso (Fintype.card_coe F).symm).toEquiv.trans (Fintype.equivFin F).symm
  let spare := f.trans (g.toEmbedding.trans (Function.Embedding.subtype _))
  refine ⟨J,spare,hJs.trans (hc a),hJt.trans (hc b),hJV,hJE,?_⟩
  intro i
  refine Set.disjoint_left.mpr ?_
  intro v hv hw
  have he := A.row_rail_unique middle (spare i) (hJV hv) hw
  exact havoid (spare i) (g (f i)).property ((he.trans (hc (spare i)).symm) ▸ hv)

end AnnularPointGrid
end Q23.Repair

#print axioms Q23.Repair.AnnularPointGrid.select_middle_arc

namespace Q23.Repair
namespace AnnularPointGrid
variable {G : FiniteMultigraph} {n : ℕ} (A : AnnularPointGrid G n)

/-- If the distinguished endpoints use the same track, the horizontal
piece is the single middle contact. The spare-track conclusion remains
valid, with no graph loop introduced. -/
theorem select_middle_piece (a b : Fin (2*n+2)) :
    ∃ (J : GraphPath G) (spare : Fin n ↪ Fin (2*n+2)),
      J.start = A.point middle a ∧ J.finish = A.point middle b ∧
      J.vertexSet ⊆ (A.row middle).vertexSet ∧ J.edgeSet ⊆ (A.row middle).edgeSet ∧
      ∀ i, Disjoint J.vertexSet (A.rail (spare i)).vertexSet := by
  by_cases h : a = b
  · subst b
    have he : ∃ b : Fin (2*n+2), a ≠ b := by
      by_cases h : a = 0
      · subst a
        exact ⟨⟨1,by omega⟩,fun h => by have hh := congrArg Fin.val h; change 0 = 1 at hh; omega⟩
      · exact ⟨0,h⟩
    obtain ⟨b,hb⟩ := he
    obtain ⟨J,spare,hJs,_,hJV,_,hDis⟩ := A.select_middle_arc a b hb
    let P : GraphPath G :=
      ⟨0,(fun _ => A.point middle a),Fin.elim0,
        (by
          intro i j _
          exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)),(fun i => i.elim0)⟩
    refine ⟨P,spare,rfl,rfl,?_,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact A.point_row _ _
    · rintro _ ⟨i,rfl⟩
      exact i.elim0
    · intro i
      refine Disjoint.mono_left ?_ (hDis i)
      rintro _ ⟨j,rfl⟩
      exact ⟨0,hJs⟩
  · exact A.select_middle_arc a b h

/-- The actual first path, with exact single punctures in the earlier and
later rows and verified avoidance by the spare full tracks and by the two
families of half tracks that will feed the five-object Menger argument. -/
structure ActualPin (a b : Fin (2*n+2)) where
  path : GraphPath G
  start : path.start = (A.rail a).start
  finish : path.finish = (A.rail b).finish
  edges : path.edgeSet ⊆ A.edgeSupport
  spare : Fin n ↪ Fin (2*n+2)
  spare_avoids : ∀ i, Disjoint (A.rail (spare i)).vertexSet path.vertexSet
  row_outer : ∀ i : Fin n, (A.row (outer i)).vertexSet ∩ path.vertexSet =
    {A.point (outer i) a}
  row_inner : ∀ i : Fin n, (A.row (inner i)).vertexSet ∩ path.vertexSet =
    {A.point (inner i) b}
  before_avoids : ∀ (t : Fin (2*n+2)) (lo hi : Fin ((A.rail t).length+1)),
    t ≠ a → hi.val < (A.contact middle t).val →
    ∀ (F : AnnularRailInterval (A.rail t) lo hi), Disjoint F.path.vertexSet path.vertexSet
  after_avoids : ∀ (t : Fin (2*n+2)) (lo hi : Fin ((A.rail t).length+1)),
    t ≠ b → (A.contact middle t).val < lo.val →
    ∀ (F : AnnularRailInterval (A.rail t) lo hi), Disjoint F.path.vertexSet path.vertexSet

/-- Attach the two actual half-rails to the middle arc and derive all row
punctures and untouched-track assertions from singleton ordered contacts. -/
theorem actual_pin (a b : Fin (2*n+2)) : Nonempty (A.ActualPin a b) := by
  classical
  obtain ⟨J,spare,hJs,hJt,hJV,hJE,hJsp⟩ := A.select_middle_piece a b
  obtain ⟨P⟩ := AnnularRailInterval.exists_of_le
    (P := A.rail a) (lo := 0) (hi := A.contact middle a) (Nat.zero_le _)
  obtain ⟨Q⟩ := AnnularRailInterval.exists_of_le
    (P := A.rail b) (lo := A.contact middle b) (hi := Fin.last (A.rail b).length)
      (Nat.le_of_lt_succ (A.contact middle b).isLt)
  have hstart : P.path.finish = J.start := P.finishes.trans hJs.symm
  have hfinish : J.finish = Q.path.start := hJt.trans Q.starts.symm
  have hPJ : P.path.vertexSet ∩ J.vertexSet = {P.path.finish} := by
    ext v
    constructor
    · rintro ⟨hv,hw⟩
      exact (A.row_rail_unique middle a (hJV hw) (P.vertex_subset hv)).trans P.finishes.symm
    · intro h
      have he : v = P.path.finish := h
      subst v
      exact ⟨⟨Fin.last _,rfl⟩,⟨0,hstart.symm⟩⟩
  obtain ⟨K,_,hKs,hKt,hKV,hKE⟩ := graphPath_concat_exists P.path J hstart hPJ
  have hKQ : K.vertexSet ∩ Q.path.vertexSet = {K.finish} := by
    ext v
    constructor
    · rw [hKV]
      rintro ⟨hp | hj,hq⟩
      · by_cases hab : a = b
        · subst b
          obtain ⟨k,rfl⟩ := P.vertex_subset hp
          have h₁ := P.index_of_vertex k hp
          have h₂ := Q.index_of_vertex k hq
          have he : k = A.contact middle a := Fin.ext (by omega)
          exact (congrArg (A.rail a).vertex he).trans (hKt.trans hJt).symm
        · exact (Set.disjoint_left.mp (A.rails_disjoint a b hab) (P.vertex_subset hp) (Q.vertex_subset hq)).elim
      · exact (A.row_rail_unique middle b (hJV hj) (Q.vertex_subset hq)).trans (hKt.trans hJt).symm
    · intro h
      have hh : v = K.finish := h
      subst v
      exact ⟨⟨Fin.last _,rfl⟩,⟨0,(hKt.trans hfinish).symm⟩⟩
  obtain ⟨L,_,hLs,hLt,hLV,hLE⟩ := graphPath_concat_exists K Q.path (hKt.trans hfinish) hKQ
  have hL : L.vertexSet = (P.path.vertexSet ∪ J.vertexSet) ∪ Q.path.vertexSet :=
    hLV.trans (congrArg (· ∪ Q.path.vertexSet) hKV)
  refine ⟨⟨L,hLs.trans (hKs.trans P.starts),hLt.trans Q.finishes,?_,spare,?_,?_,?_,?_,?_⟩⟩
  · rw [hLE,hKE]
    rintro e ((he | he) | he)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨a,P.edge_subset he⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨middle,hJE he⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨b,Q.edge_subset he⟩)
  · intro i
    have hneA : spare i ≠ a := fun h => Set.disjoint_left.mp (hJsp i) ⟨0,hJs⟩
      (h.symm ▸ A.point_rail middle a)
    have hneB : spare i ≠ b := fun h => Set.disjoint_left.mp (hJsp i) ⟨Fin.last _,hJt⟩
      (h.symm ▸ A.point_rail middle b)
    rw [hL]
    refine Set.disjoint_left.mpr ?_
    rintro x hx ((h | h) | h)
    · exact Set.disjoint_left.mp (A.rails_disjoint _ _ hneA) hx (P.vertex_subset h)
    · exact Set.disjoint_left.mp (hJsp i) h hx
    · exact Set.disjoint_left.mp (A.rails_disjoint _ _ hneB) hx (Q.vertex_subset h)
  · intro i
    have ho : (outer i : Fin (2*n+2)).val < (middle : Fin (2*n+2)).val := i.isLt
    have hn : (outer i : Fin (2*n+2)) ≠ middle := fun h => ho.ne (congrArg Fin.val h)
    have hQno := A.row_interval_disjoint (r := outer i) Q
      (Or.inl (A.contact_order (outer i) middle b ho))
    have hP := A.row_interval_singleton (r := outer i) P (Nat.zero_le _)
      (A.contact_order (outer i) middle a ho).le
    rw [hL]
    ext x
    constructor
    · rintro ⟨hx,(h | h) | h⟩
      · exact hP ▸ ⟨hx,h⟩
      · exact (Set.disjoint_left.mp (A.rows_disjoint _ _ hn) hx (hJV h)).elim
      · exact (Set.disjoint_left.mp hQno hx h).elim
    · intro hx
      have h : x ∈ (A.row (outer i)).vertexSet ∩ P.path.vertexSet := hP.symm ▸ hx
      exact ⟨h.1,Or.inl (Or.inl h.2)⟩
  · intro i
    have hi : (middle : Fin (2*n+2)).val < (inner i : Fin (2*n+2)).val := by
      change n < n+1+i.val
      omega
    have hn : (inner i : Fin (2*n+2)) ≠ middle := fun h => hi.ne (congrArg Fin.val h).symm
    have hPno := A.row_interval_disjoint (r := inner i) P
      (Or.inr (A.contact_order middle (inner i) a hi))
    have hQ := A.row_interval_singleton (r := inner i) Q
      (A.contact_order middle (inner i) b hi).le (Nat.le_of_lt_succ (A.contact (inner i) b).isLt)
    rw [hL]
    ext x
    constructor
    · rintro ⟨hx,(h | h) | h⟩
      · exact (Set.disjoint_left.mp hPno hx h).elim
      · exact (Set.disjoint_left.mp (A.rows_disjoint _ _ hn) hx (hJV h)).elim
      · exact hQ ▸ ⟨hx,h⟩
    · intro hx
      have h : x ∈ (A.row (inner i)).vertexSet ∩ Q.path.vertexSet := hQ.symm ▸ hx
      exact ⟨h.1,Or.inr h.2⟩
  · intro t lo hi hne h F
    rw [hL]
    refine Set.disjoint_left.mpr ?_
    rintro v hv ((hp | hj) | hq)
    · exact Set.disjoint_left.mp (A.rails_disjoint _ _ hne) (F.vertex_subset hv) (P.vertex_subset hp)
    · exact Set.disjoint_left.mp (A.row_interval_disjoint F (Or.inr h)) (hJV hj) hv
    · by_cases ht : t = b
      · subst t
        exact Set.disjoint_left.mp (F.disjoint_of_intervals Q h) hv hq
      · exact Set.disjoint_left.mp (A.rails_disjoint _ _ ht) (F.vertex_subset hv) (Q.vertex_subset hq)
  · intro t lo hi hne h F
    rw [hL]
    refine Set.disjoint_left.mpr ?_
    rintro v hv ((hp | hj) | hq)
    · by_cases ht : t = a
      · subst t
        exact Set.disjoint_left.mp (P.disjoint_of_intervals F h) hp hv
      · exact Set.disjoint_left.mp (A.rails_disjoint _ _ ht) (F.vertex_subset hv) (P.vertex_subset hp)
    · exact Set.disjoint_left.mp (A.row_interval_disjoint F (Or.inl h)) (hJV hj) hv
    · exact Set.disjoint_left.mp (A.rails_disjoint _ _ hne) (F.vertex_subset hv) (Q.vertex_subset hq)

end AnnularPointGrid
end Q23.Repair

#print axioms Q23.Repair.AnnularPointGrid.actual_pin

namespace Q23.Repair
namespace AnnularPointGrid
variable {G : FiniteMultigraph} {n : ℕ} (A : AnnularPointGrid G n)

/-- Actual five-carrier instantiation on the point-contact grid. The stems
are the indicated initial and final rail segments, the two circle families
are original earlier/later rows, and bridge paths are whole spare tracks.
The returned first path is the actual L constructed on this grid. -/
theorem instantiate_pinned_rows (x y : Fin (n+1) ↪ Fin (2*n+2)) :
    ∃ (L : GraphPath G) (F : AnnularPinnedRows L n),
      L.start = (A.rail (x 0)).start ∧ L.finish = (A.rail (y 0)).finish ∧
      L.edgeSet ⊆ A.edgeSupport ∧
      (∀ i, (F.outerStem i).start = (A.rail (x i.succ)).start ∧
        (F.innerStem i).finish = (A.rail (y i.succ)).finish ∧
        (F.outerStem i).edgeSet ⊆ A.edgeSupport ∧ (F.innerStem i).edgeSet ⊆ A.edgeSupport ∧
        (F.outerCircle i).edgeSet ⊆ A.edgeSupport ∧ (F.innerCircle i).edgeSet ⊆ A.edgeSupport ∧
        (F.bridge i).edgeSet ⊆ A.edgeSupport) := by
  classical
  obtain ⟨Pin⟩ := A.actual_pin (x 0) (y 0)
  let pre : Fin (2*n+2) := ⟨n-1,by omega⟩
  let post : Fin (2*n+2) := ⟨n+1,by omega⟩
  have hU (i : Fin n) : Nonempty (AnnularRailInterval
      (A.rail (x i.succ)) 0 (A.contact pre (x i.succ))) :=
    AnnularRailInterval.exists_of_le (Nat.zero_le _)
  have hV (i : Fin n) : Nonempty (AnnularRailInterval
      (A.rail (y i.succ)) (A.contact post (y i.succ)) (Fin.last (A.rail (y i.succ)).length)) :=
    AnnularRailInterval.exists_of_le (Nat.le_of_lt_succ (A.contact post (y i.succ)).isLt)
  let U (i : Fin n) := Classical.choice (hU i)
  let V (i : Fin n) := Classical.choice (hV i)
  have hA (i : Fin n) : ∃ k : Fin (A.row (outer i)).length,
      (A.row (outer i)).vertex k = A.point (outer i) (x 0) := A.point_row _ _
  have hB (i : Fin n) : ∃ k : Fin (A.row (inner i)).length,
      (A.row (inner i)).vertex k = A.point (inner i) (y 0) := A.point_row _ _
  choose ka hka using hA
  choose kb hkb using hB
  have Aavoid (i : Fin n) : Disjoint (U i).path.vertexSet Pin.path.vertexSet := by
    refine Pin.before_avoids _ _ _ (fun h => ?_) (A.contact_order pre middle _ (by have := i.isLt; change n-1 < n; omega)) (U i)
    have he := congrArg Fin.val (x.injective h)
    change i.val+1 = 0 at he
    omega
  have Bavoid (i : Fin n) : Disjoint (V i).path.vertexSet Pin.path.vertexSet := by
    refine Pin.after_avoids _ _ _ (fun h => ?_) (A.contact_order middle post _ (by change n < n+1; omega)) (V i)
    have he := congrArg Fin.val (y.injective h)
    change i.val+1 = 0 at he
    omega
  have hRowX (i j : Fin n) :
      (A.contact (outer j) (x i.succ)).val ≤ (A.contact pre (x i.succ)).val := by
    have hh : (outer j : Fin (2*n+2)).val ≤ pre.val := by
      change j.val ≤ n-1
      have := j.isLt
      omega
    rcases lt_or_eq_of_le hh with h | h
    · exact (A.contact_order _ _ _ h).le
    · rw [show outer j = pre from Fin.ext h]
  have hRowY (i j : Fin n) :
      (A.contact post (y i.succ)).val ≤ (A.contact (inner j) (y i.succ)).val := by
    have hh : post.val ≤ (inner j : Fin (2*n+2)).val := by
      change n+1 ≤ n+1+j.val
      omega
    rcases lt_or_eq_of_le hh with h | h
    · exact (A.contact_order _ _ _ h).le
    · rw [show post = inner j from Fin.ext h]
  let F : AnnularPinnedRows Pin.path n :=
    { outerStem := fun i => (U i).path
      outerCircle := fun i => A.row (outer i)
      bridge := fun i => A.rail (Pin.spare i)
      innerCircle := fun i => A.row (inner i)
      innerStem := fun i => (V i).path
      outerPuncture := ka
      innerPuncture := kb
      outer_hit_exact := fun i => (Pin.row_outer i).trans (congrArg Set.singleton (hka i).symm)
      inner_hit_exact := fun i => (Pin.row_inner i).trans (congrArg Set.singleton (hkb i).symm)
      prefix_disjoint := fun i j h => Disjoint.mono (U i).vertex_subset (U j).vertex_subset
        (A.rails_disjoint _ _ (fun he => h (Fin.succ_inj.mp (x.injective he))))
      outer_disjoint := fun i j h => A.rows_disjoint _ _
        (fun he => h (Fin.ext (congrArg (fun k : Fin (2*n+2) => k.val) he)))
      bridge_disjoint := fun i j h => A.rails_disjoint _ _ (fun he => h (Pin.spare.injective he))
      inner_disjoint := fun i j h => A.rows_disjoint _ _ (fun he => h (Fin.ext (by
        have hh := congrArg Fin.val he
        change n+1+i.val = n+1+j.val at hh
        omega)))
      suffix_disjoint := fun i j h => Disjoint.mono (V i).vertex_subset (V j).vertex_subset
        (A.rails_disjoint _ _ (fun he => h (Fin.succ_inj.mp (y.injective he))))
      prefix_avoids_pinned := Aavoid
      bridge_avoids_pinned := Pin.spare_avoids
      suffix_avoids_pinned := Bavoid
      prefix_hits_outer := fun i j => ⟨A.point (outer j) (x i.succ),
        (A.interval_hits_row_iff (U i)).mpr ⟨Nat.zero_le _,hRowX i j⟩, A.point_row _ _⟩
      outer_hits_bridge := fun i j => ⟨A.point (outer i) (Pin.spare j),
        A.point_row _ _,A.point_rail _ _⟩
      bridge_hits_inner := fun i j => ⟨A.point (inner j) (Pin.spare i),
        A.point_rail _ _,A.point_row _ _⟩
      inner_hits_suffix := fun i j => ⟨A.point (inner i) (y j.succ), A.point_row _ _,
        (A.interval_hits_row_iff (V j)).mpr ⟨hRowY j i,Nat.le_of_lt_succ (A.contact (inner i) (y j.succ)).isLt⟩⟩ }
  refine ⟨Pin.path,F,Pin.start,Pin.finish,Pin.edges,fun i => ⟨(U i).starts,(V i).finishes,?_,?_,?_,?_,?_⟩⟩
  · exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨x i.succ,(U i).edge_subset h⟩)
  · exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨y i.succ,(V i).edge_subset h⟩)
  · exact fun _ h => Or.inl (Set.mem_iUnion.mpr ⟨outer i,h⟩)
  · exact fun _ h => Or.inl (Set.mem_iUnion.mpr ⟨inner i,h⟩)
  · exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨Pin.spare i,h⟩)

/-- Point-contact cylindrical pinning and routing, with the actual first
pair fixed and all other endpoints exhausted. Tail order has not been
identified until the annular slit/linear-order step. -/
theorem linkage_before_slit (x y : Fin (n+1) ↪ Fin (2*n+2)) :
    ∃ (out : Fin n ≃ Fin n) (P : Fin (n+1) → GraphPath G),
      (P 0).start = (A.rail (x 0)).start ∧ (P 0).finish = (A.rail (y 0)).finish ∧
      (∀ i, (P i.succ).start = (A.rail (x i.succ)).start ∧
        (P i.succ).finish = (A.rail (y (out i).succ)).finish) ∧
      (∀ i, (P i).edgeSet ⊆ A.edgeSupport) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  obtain ⟨L,F,hL₀,hL₁,hLE,hF⟩ := A.instantiate_pinned_rows x y
  obtain ⟨K,hK₁,hK₂,hK₃,hKU,hKV⟩ := annular_build_pinned_carriers F
  have hK : K.edgeSupport ⊆ A.edgeSupport := by
    intro e he
    rcases he with (((ha | hb) | hc) | hd) | he
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      rw [hK₁] at hi
      exact (hF i).2.2.1 hi
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hb
      rw [(hKU i).2] at hi
      exact (hF i).2.2.2.2.1 hi.1
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
      rw [hK₂] at hi
      exact (hF i).2.2.2.2.2.2 hi
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hd
      rw [(hKV i).2] at hi
      exact (hF i).2.2.2.2.2.1 hi.1
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
      rw [hK₃] at hi
      exact (hF i).2.2.2.1 hi
  obtain ⟨out,P,hP,hD⟩ := annular_pinned_remaining_menger K
  let Q : Fin (n+1) → GraphPath G := Fin.cases L P
  refine ⟨out,Q,hL₀,hL₁,?_,?_,?_⟩
  · intro i
    exact ⟨(hP i).1.trans ((congrArg (fun f : Fin n → GraphPath G => (f i).start) hK₁).trans (hF i).1),
      (hP i).2.1.trans ((congrArg (fun f : Fin n → GraphPath G => (f (out i)).finish) hK₃).trans (hF (out i)).2.1)⟩
  · intro i
    exact Fin.cases hLE (fun i => (hP i).2.2.1.trans hK) i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
      exact (hP j).2.2.2.symm
    · intro j
      refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
      · exact (hP i).2.2.2
      · exact hD i j (fun he => h (congrArg Fin.succ he))

end AnnularPointGrid
end Q23.Repair

#print axioms Q23.Repair.AnnularPointGrid.instantiate_pinned_rows
#print axioms Q23.Repair.AnnularPointGrid.linkage_before_slit
