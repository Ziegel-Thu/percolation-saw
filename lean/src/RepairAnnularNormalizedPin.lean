import RepairAnnularGridCoordinates

open Set
namespace Q23.Repair.AnnularSlit
open AnnularPointGrid

variable {G : FiniteMultigraph} {n : ℕ} {A : AnnularPointGrid G n}

/-- Actual forward middle arc in normalized cyclic coordinates. The first
distinguished column is 0; when the second lies at most n+1 columns later
the remaining n higher columns give the full spare tracks. -/
theorem forward_middle_arc (D : AnnularGridCoordinates A) (k : Fin (2*n+2))
    (hk : k.val ≤ n+1) :
    ∃ (J : GraphPath G) (spare : Fin n ↪ Fin (2*n+2)),
      J.start = A.point middle 0 ∧ J.finish = A.point middle k ∧
      J.vertexSet ⊆ (A.row middle).vertexSet ∧ J.edgeSet ⊆ (A.row middle).edgeSet ∧
      (∀ i, Disjoint J.vertexSet (A.rail (spare i)).vertexSet) ∧
      (∀ t, t.val ≤ k.val → A.point middle t ∈ J.vertexSet) := by
  classical
  let spare : Fin n ↪ Fin (2*n+2) := ⟨fun i => ⟨k.val+1+i.val,by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by have he := congrArg Fin.val h; change k.val+1+i.val = k.val+1+j.val at he; omega)⟩
  have hsp (i) : k < spare i := by
    change k.val < k.val+1+i.val
    omega
  by_cases hzero : k = 0
  · subst k
    let J : GraphPath G := ⟨0,(fun _ => A.point middle 0),Fin.elim0,
      (by intro i j _; exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)),
      (fun i => i.elim0)⟩
    refine ⟨J,spare,rfl,rfl,?_,?_,?_,?_⟩
    · rintro _ ⟨j,rfl⟩
      exact A.point_row _ _
    · rintro _ ⟨j,rfl⟩
      exact j.elim0
    · intro i
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨j,rfl⟩ hu
      exact Set.disjoint_left.mp (A.rails_disjoint _ _ (hsp i).ne) (A.point_rail middle 0) hu
    · intro t ht
      have he : t = 0 := Fin.ext (by simpa using ht)
      subst t
      exact ⟨0,rfl⟩
  · let f := D.rowIndex middle
    obtain ⟨J,_,_,hJs,hJt,hJV,hJE⟩ := graphCycle_forward_arc (A.row middle) (f 0) (f k)
      (fun he => hzero ((D.rowStrict middle).injective he).symm)
    have hDist (j : Fin (A.row middle).length) :
        cycleForwardDistance (A.row middle).length (f 0) j = j.val := by
      unfold cycleForwardDistance
      change (j.val+(A.row middle).length-(D.rowIndex middle 0).val) % _ = _
      rw [D.rowZero,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]
    have hVs : J.vertexSet ⊆ (A.row middle).vertexSet := by
      rw [hJV]
      rintro _ ⟨j,rfl,_⟩
      exact ⟨j,rfl⟩
    refine ⟨J,spare,hJs.trans (D.rowPoint middle 0),hJt.trans (D.rowPoint middle k),hVs,?_,?_,?_⟩
    · rw [hJE]
      rintro _ ⟨j,rfl,_⟩
      exact ⟨j,rfl⟩
    · intro i
      refine Set.disjoint_left.mpr ?_
      intro v hv hw
      have he := A.row_rail_unique middle (spare i) (hVs hv) hw
      rw [he,← D.rowPoint,hJV] at hv
      obtain ⟨j,hj,hj'⟩ := hv
      rw [← (A.row middle).vertex_injective hj,hDist,hDist] at hj'
      exact Nat.not_le_of_lt (D.rowStrict middle (hsp i)) hj'
    · intro t ht
      rw [← D.rowPoint,hJV]
      exact ⟨f t,rfl,by rw [hDist,hDist]; exact (D.rowStrict middle).monotone ht⟩

/-- The constructed normalized pin contains every deleted core vertex:
column 0 above, columns 0 through k in the middle, column k below. -/
theorem normalized_forward_pin (D : AnnularGridCoordinates A) (b : Fin (2*n+2))
    (hk : b.val ≤ n+1) :
    ∃ Pin : A.ActualPin 0 b,
      ∀ w : Fin (2*n+2) × Fin (2*n+2), ¬ survives n b.val w →
        A.point w.1 w.2 ∈ Pin.path.vertexSet := by
  classical
  let a : Fin (2*n+2) := 0
  obtain ⟨J,spare,hJs,hJt,hJV,hJE,hJsp,hJcover⟩ := forward_middle_arc D b hk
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
  have killed (w : Fin (2*n+2) × Fin (2*n+2))
      (hw : ¬ survives n b.val w) : A.point w.1 w.2 ∈ L.vertexSet := by
    rw [hL]
    by_cases hlow : w.1.val < n
    · have h0 : w.2 = 0 := by
        apply Fin.ext
        by_contra! hn
        exact hw (by simp [survives,hlow,Nat.pos_of_ne_zero hn])
      have hmem : A.point w.1 a ∈ P.path.vertexSet :=
        (A.interval_hits_row_iff P).mpr ⟨Nat.zero_le _,(A.contact_order _ _ _ hlow).le⟩
      have he : w.2 = a := h0
      rw [he]
      exact Or.inl (Or.inl hmem)
    · by_cases heq : w.1.val = n
      · have he : w.1 = middle := Fin.ext heq
        have hk : w.2.val ≤ b.val := by
          by_contra! hn
          exact hw (by simp [survives,heq,hn])
        exact Or.inl (Or.inr (he.symm ▸ hJcover w.2 hk))
      · have ht : w.2 = b := by
          by_contra hn
          exact hw (by simp [survives,hlow,heq,show w.2.val ≠ b.val from fun e => hn (Fin.ext e)])
        rw [ht]
        exact Or.inr ((A.interval_hits_row_iff Q).mpr
          ⟨(A.contact_order _ _ _ (by change n < w.1.val; omega)).le,
            Nat.le_of_lt_succ (A.contact w.1 b).isLt⟩)
  refine ⟨⟨L,hLs.trans (hKs.trans P.starts),hLt.trans Q.finishes,?_,spare,?_,?_,?_,?_,?_⟩,killed⟩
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

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.normalized_forward_pin

namespace Q23.Repair.AnnularSlit
open AnnularPointGrid
variable {G : FiniteMultigraph} {n : ℕ} {A : AnnularPointGrid G n}
private theorem instantiate_given_pin (A : AnnularPointGrid G n)
    (x y : Fin (n+1) ↪ Fin (2*n+2)) (Pin : A.ActualPin (x 0) (y 0)) :
    ∃ F : AnnularPinnedRows Pin.path n,
      (∀ i, (F.outerStem i).start = (A.rail (x i.succ)).start ∧
        (F.innerStem i).finish = (A.rail (y i.succ)).finish ∧
        (F.outerStem i).edgeSet ⊆ A.edgeSupport ∧ (F.innerStem i).edgeSet ⊆ A.edgeSupport ∧
        (F.outerCircle i).edgeSet ⊆ A.edgeSupport ∧ (F.innerCircle i).edgeSet ⊆ A.edgeSupport ∧
        (F.bridge i).edgeSet ⊆ A.edgeSupport) := by
  classical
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
  refine ⟨F,fun i => ⟨(U i).starts,(V i).finishes,?_,?_,?_,?_,?_⟩⟩
  · exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨x i.succ,(U i).edge_subset h⟩)
  · exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨y i.succ,(V i).edge_subset h⟩)
  · exact fun _ h => Or.inl (Set.mem_iUnion.mpr ⟨outer i,h⟩)
  · exact fun _ h => Or.inl (Set.mem_iUnion.mpr ⟨inner i,h⟩)
  · exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨Pin.spare i,h⟩)

/-- Prescribed pairing in the forward-normalized case. Every returned
path is a genuine original path supported on the given, arbitrarily
subdivided point-contact grid.  No prescribed pairing is assumed for
the intermediate Menger family. -/
theorem normalized_forward_prescribed_linkage (D : AnnularGridCoordinates A)
    (x y : Fin (n+1) ↪ Fin (2*n+2))
    (hx₀ : x 0 = 0) (hy₀ : (y 0).val ≤ n+1)
    (hx : StrictMono (fun i : Fin n => (x i.succ).val))
    (hy : StrictMono (fun i : Fin n => cycleForwardDistance (2*n+2) (y 0) (y i.succ))) :
    ∃ P : Fin (n+1) → GraphPath G,
      (∀ i, (P i).start = (A.rail (x i)).start ∧ (P i).finish = (A.rail (y i)).finish ∧
        (P i).edgeSet ⊆ A.edgeSupport) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) := by
  classical
  obtain ⟨pin,hKilled⟩ := normalized_forward_pin D (y 0) hy₀
  let Pin : A.ActualPin (x 0) (y 0) := hx₀.symm ▸ pin
  have hKilled' (w : Fin (2*n+2) × Fin (2*n+2)) (hw : ¬ survives n (y 0).val w) :
      AnnularGridCoordinates.core A w ∈ Pin.path.vertexSet := by
    have samePath {u v w : Fin (2*n+2)} (e : u = v) (f : A.ActualPin u w) :
        (e ▸ f : A.ActualPin v w).path = f.path := by cases e; rfl
    have he : Pin.path = pin.path := samePath hx₀.symm pin
    exact he.symm ▸ hKilled w hw
  obtain ⟨F,hF⟩ := instantiate_given_pin A x y Pin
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
  have hsrc (i) : (P i).start = (A.rail (x i.succ)).start :=
    (hP i).1.trans ((congrArg (fun f : Fin n → GraphPath G => (f i).start) hK₁).trans (hF i).1)
  have hdst (i) : (P i).finish = (A.rail (y (out i).succ)).finish :=
    (hP i).2.1.trans ((congrArg (fun f : Fin n → GraphPath G => (f (out i)).finish) hK₃).trans (hF (out i)).2.1)
  have hId (i : Fin n) : out i = i := by
    exact D.point_grid_pin_forces_pairing (y 0) n (by have := i.isLt; omega) (by omega)
      Pin.path hKilled' (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) out P
      (fun j => ⟨(hsrc j).trans (congrArg (A.rail (x j.succ)).vertex (D.railZero _).symm),
        (hdst j).trans (congrArg (A.rail (y (out j).succ)).vertex (D.railLast _).symm),
        (hP j).2.2.1.trans hK,(hP j).2.2.2⟩) hx hy hD i
  let Q : Fin (n+1) → GraphPath G := Fin.cases Pin.path P
  refine ⟨Q,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨Pin.start,Pin.finish,Pin.edges⟩
    · exact ⟨hsrc i,(hdst i).trans (congrArg (fun j : Fin n => (A.rail (y j.succ)).finish) (hId i)),(hP i).2.2.1.trans hK⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
      exact (hP j).2.2.2.symm
    · intro j
      refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
      · exact (hP i).2.2.2
      · exact hD i j (fun he => h (congrArg Fin.succ he))

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.normalized_forward_prescribed_linkage
