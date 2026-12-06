import RepairFiniteSizeData
import RepairFiniteSizeCylinder

namespace Q23.RepairPercolation.FiniteSize

/-- A nearest-neighbour step expands the closed origin box by at most one.
Adapted from the private adjacent-box lemma in RepairFiniteSizePath. -/
private theorem adjacent_origin_box_succ (x y : Vertex) (n : ℕ)
    (hx : x ∈ box (0, 0) (n : ℝ)) (hxy : latticeAdj x y) :
    y ∈ box (0, 0) ((n + 1 : ℕ) : ℝ) := by
  have hn1 : Int.natAbs (x.1 - y.1) ≤ 1 := by unfold latticeAdj at hxy; omega
  have hn2 : Int.natAbs (x.2 - y.2) ≤ 1 := by unfold latticeAdj at hxy; omega
  have hi1 : |x.1 - y.1| ≤ (1 : ℤ) := by
    have h : (Int.natAbs (x.1 - y.1) : ℤ) ≤ 1 := by exact_mod_cast hn1
    simpa only [Int.natCast_natAbs] using h
  have hi2 : |x.2 - y.2| ≤ (1 : ℤ) := by
    have h : (Int.natAbs (x.2 - y.2) : ℤ) ≤ 1 := by exact_mod_cast hn2
    simpa only [Int.natCast_natAbs] using h
  have hr1 : |(x.1 : ℝ) - (y.1 : ℝ)| ≤ 1 := by exact_mod_cast hi1
  have hr2 : |(x.2 : ℝ) - (y.2 : ℝ)| ≤ 1 := by exact_mod_cast hi2
  simp only [box, Set.mem_setOf_eq, Int.cast_zero] at hx ⊢
  constructor
  · have ht := abs_sub_le (y.1 : ℝ) (x.1 : ℝ) (0 : ℝ)
    have hd : |(y.1 : ℝ) - (x.1 : ℝ)| ≤ 1 := by simpa only [abs_sub_comm] using hr1
    push_cast
    linarith
  · have ht := abs_sub_le (y.2 : ℝ) (x.2 : ℝ) (0 : ℝ)
    have hd : |(y.2 : ℝ) - (x.2 : ℝ)| ≤ 1 := by simpa only [abs_sub_comm] using hr2
    push_cast
    linarith

theorem boundary_edge_in_box : BoundaryBoxLaw := by
  intro n S hS xy hxy h
  have hb := Exploration.finiteSetBoundary_mem S xy hxy
  have hxinner : xy.1 ∈ innerBox n := hS hb.1
  have hxbox : xy.1 ∈ box (0, 0) (n : ℝ) :=
    (mem_originBoxVertices n xy.1).1 hxinner
  have hyouter : xy.2 ∈ outerBox n :=
    (mem_originBoxVertices (n + 1) xy.2).2 (adjacent_origin_box_succ xy.1 xy.2 n hxbox h)
  have hxouter : xy.1 ∈ outerBox n := by
    apply (mem_originBoxVertices (n + 1) xy.1).2
    simp only [box, Set.mem_setOf_eq, Int.cast_zero] at hxbox ⊢
    push_cast
    constructor <;> linarith [hxbox.1, hxbox.2]
  apply (mem_boxEdges_iff n _).2
  change ∀ z ∈ s(xy.1, xy.2), z ∈ outerBox n
  exact Sym2.forall_mem_pair.mpr ⟨hxouter, hyouter⟩

theorem boundary_orientation_injective : BoundaryOrientationLaw := by
  intro S xy uv hxy huv heq
  have hxy' := Exploration.finiteSetBoundary_mem S xy hxy
  have huv' := Exploration.finiteSetBoundary_mem S uv huv
  rw [Sym2.eq_iff] at heq
  rcases heq with h | h
  · exact Prod.ext h.1 h.2
  · exact (hxy'.2.1 (h.2 ▸ huv'.1)).elim

/-- A step leaving a finite set is one of its genuinely oriented boundary edges. -/
private theorem boundary_of_step (S : Finset Vertex) (x y : Vertex)
    (hx : x ∈ S) (hy : y ∉ S) (hxy : latticeAdj x y) :
    (x, y) ∈ finiteSetBoundary S := by
  classical
  unfold finiteSetBoundary
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨y, Finset.mem_filter.mpr ⟨?_, hy⟩, rfl⟩
  simpa using hxy

/-- First exit of any finite path: the prefix stays in S, and its next actual
step leaves S. This works also for a zero-length path (where exit is impossible). -/
private theorem path_first_exit (S : Finset Vertex) (R : Vertex → Vertex → Prop)
    {x y : Vertex} (hx : x ∈ S) (hy : y ∉ S) (hp : Relation.ReflTransGen R x y) :
    ∃ u v, u ∈ S ∧ v ∉ S ∧ R u v ∧
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) x u := by
  classical
  have hinv : ∀ z, Relation.ReflTransGen R x z →
      (z ∈ S ∧ Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) x z) ∨
      ∃ u v, u ∈ S ∧ v ∉ S ∧ R u v ∧
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) x u := by
    intro z hz
    induction hz with
    | refl => exact Or.inl ⟨hx, Relation.ReflTransGen.refl⟩
    | @tail v w hv hstep ih =>
      rcases ih with ⟨hvS, hvpath⟩ | hexit
      · by_cases hwS : w ∈ S
        · exact Or.inl ⟨hwS, hvpath.tail ⟨hvS, hwS, hstep⟩⟩
        · exact Or.inr ⟨v, w, hvS, hwS, hstep, hvpath⟩
      · exact Or.inr hexit
  rcases hinv y hp with ⟨hyS, _⟩ | hexit
  · exact (hy hyS).elim
  · exact hexit

/-- Map the steps of a reflexive-transitive path to a weaker relation. -/
private theorem path_rel_mono (R T : Vertex → Vertex → Prop)
    (hRT : ∀ a b, R a b → T a b) {x y : Vertex}
    (hp : Relation.ReflTransGen R x y) : Relation.ReflTransGen T x y := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail hp hstep ih => exact ih.tail (hRT _ _ hstep)

/-- Enlarge the set of permitted vertices without changing the environment. -/
private theorem restricted_mono_region {B C : Finset Vertex} {x y : Vertex} {ω : Environment}
    (hBC : B ⊆ C) (h : ω ∈ RestrictedConnection B x y) :
    ω ∈ RestrictedConnection C x y := by
  obtain ⟨hx, hy, hp⟩ := h
  refine ⟨hBC hx, hBC hy, ?_⟩
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail hp hstep ih =>
    exact (ih hstep.1).tail ⟨hBC hstep.1, hBC hstep.2.1, hstep.2.2⟩

/-- Enlarging the actual origin box by one contains the inner box. -/
private theorem inner_subset_outer (n : ℕ) : innerBox n ⊆ outerBox n := by
  intro x hx
  rw [innerBox, mem_originBoxVertices] at hx
  rw [outerBox, mem_originBoxVertices]
  have h : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  exact ⟨hx.1.trans h, hx.2.trans h⟩

/-- On an outer-cut fiber with root inside S, the only pivotal physical edges
are the genuine uniquely oriented boundary edges whose inner endpoint connects
to the root within S. Changing one physical edge is handled explicitly. -/
theorem pivotal_on_outer_cut_of_characterization
    (hchar : CutCharacterizationLaw) : PivotalCutLaw := by
  classical
  intro n S hS hroot ω hω e
  have hcut : (∀ x ∈ S, ∀ y ∈ outerBox n, y ∉ S → ¬ openAdj ω x y) ∧
      (∀ y ∈ outerBox n, y ∉ S → ∃ z ∈ outerShell n,
        ω ∈ RestrictedConnection (outerBox n \ S) y z) := by
    have h := hchar n S hS
    have hh : ω ∈ {ω | (∀ x ∈ S, ∀ y ∈ outerBox n, y ∉ S → ¬ openAdj ω x y) ∧
        (∀ y ∈ outerBox n, y ∉ S → ∃ z ∈ outerShell n,
          ω ∈ RestrictedConnection (outerBox n \ S) y z)} := h ▸ hω
    exact hh
  obtain ⟨hclosed, houtside⟩ := hcut
  have hrootcut : (0, 0) ∈ outerCut n ω := by
    change outerCut n ω = S at hω
    rw [hω]
    exact hroot
  have hnothit : ω ∉ boxHit n (0, 0) := by
    exact (Finset.mem_filter.mp hrootcut).2
  have hSouter : S ⊆ outerBox n := fun x hx => inner_subset_outer n (hS hx)
  constructor
  · intro hpiv
    change Function.update ω e false ∉ boxHit n (0, 0) ∧
      Function.update ω e true ∈ boxHit n (0, 0) at hpiv
    obtain ⟨z, hz, hrootbox, hzbox, hpath⟩ := hpiv.2
    have hznot : z ∉ S := by
      intro hzS
      exact (Finset.mem_sdiff.mp hz).2 (hS hzS)
    obtain ⟨u, v, hu, hv, hstep, hprefix⟩ := path_first_exit S
      (fun a b => a ∈ outerBox n ∧ b ∈ outerBox n ∧ openAdj (Function.update ω e true) a b)
      hroot hznot hpath
    obtain ⟨hubox, hvbox, hadj, hopen⟩ := hstep
    have he : e = edgeOfAdjacent u v hadj := by
      by_contra hne
      apply hclosed u hu v hvbox hv
      refine ⟨hadj, ?_⟩
      simpa [Function.update, Ne.symm hne] using hopen
    have hnotinternal : e ∉ innerEdges (S : Set Vertex) := by
      rw [he]
      change ¬ (∀ t ∈ s(u, v), t ∈ S)
      intro hh
      exact hv (hh v (by simp))
    have hprefixS : Function.update ω e true ∈ RestrictedConnection S (0, 0) u := by
      refine ⟨hroot, hu, ?_⟩
      apply path_rel_mono _ _ ?_ hprefix
      intro a b hstep
      obtain ⟨ha, hb, haB, hbB, hop⟩ := hstep
      exact ⟨ha, hb, hop⟩
    have hagree : ∀ f ∈ innerEdges (S : Set Vertex),
        ω f = Function.update ω e true f := by
      intro f hf
      have hne : f ≠ e := fun h => hnotinternal (h ▸ hf)
      simp [Function.update, hne, Ne.symm hne]
    have hconn : ω ∈ RestrictedConnection S (0, 0) u :=
      (restrictedConnection_congr_internal S (0, 0) u ω (Function.update ω e true) hagree).2 hprefixS
    refine ⟨(u, v), boundary_of_step S u v hu hv hadj, ?_, hconn⟩
    exact congrArg Subtype.val he
  · rintro ⟨⟨u, v⟩, hb, he, hconn⟩
    have hb' := Exploration.finiteSetBoundary_mem S (u, v) hb
    have hu : u ∈ S := hb'.1
    have hv : v ∉ S := hb'.2.1
    have hadj : latticeAdj u v := hb'.2.2
    have hedge : e = edgeOfAdjacent u v hadj := Subtype.ext he
    have hend : u ∈ outerBox n ∧ v ∈ outerBox n := by
      have hh := (mem_boxEdges_iff n _).1 (boundary_edge_in_box n S hS (u, v) hb hadj)
      exact Sym2.forall_mem_pair.mp hh
    have hupdate_mono : ∀ f : Edge, ω f = true → Function.update ω e true f = true := by
      intro f hf
      by_cases hfe : f = e
      · subst f; simp
      · simpa [Function.update, hfe, Ne.symm hfe] using hf
    have hfalse : Function.update ω e false ∉ boxHit n (0, 0) := by
      intro hhit
      apply hnothit
      apply boxHit_mono_internal n (0, 0) (Function.update ω e false) ω ?_ hhit
      intro f hf hfopen
      by_cases hfe : f = e
      · subst f; simp at hfopen
      · simpa [Function.update, hfe, Ne.symm hfe] using hfopen
    obtain ⟨z, hz, hzconn⟩ := houtside v hend.2 hv
    have hrootconn : Function.update ω e true ∈ RestrictedConnection (outerBox n) (0, 0) u := by
      apply restrictedConnection_mono_internal (outerBox n) (0, 0) u ω
        (Function.update ω e true) ?_ (restricted_mono_region hSouter hconn)
      intro f hf hfopen
      exact hupdate_mono f hfopen
    have hzconn' : Function.update ω e true ∈ RestrictedConnection (outerBox n) v z := by
      apply restrictedConnection_mono_internal (outerBox n) v z ω
        (Function.update ω e true) ?_ (restricted_mono_region Finset.sdiff_subset hzconn)
      intro f hf hfopen
      exact hupdate_mono f hfopen
    have hbridge : openAdj (Function.update ω e true) u v := by
      refine ⟨hadj, ?_⟩
      rw [← hedge]
      simp
    have htrue : Function.update ω e true ∈ boxHit n (0, 0) := by
      refine ⟨z, hz, hrootconn.1, hzconn'.2.1, ?_⟩
      exact (hrootconn.2.2.tail ⟨hend.1, hend.2, hbridge⟩).trans hzconn'.2.2
    exact ⟨hfalse, htrue⟩

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.boundary_edge_in_box
#print axioms Q23.RepairPercolation.FiniteSize.boundary_orientation_injective
#print axioms Q23.RepairPercolation.FiniteSize.pivotal_on_outer_cut_of_characterization
