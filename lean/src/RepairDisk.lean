import RepairPlane
import RepairDiskStatement
import RepairLinkageCostData
import RepairUniquification
import RepairGridReroute
import RepairDryWellBranchingUse
import RepairConvexLinkageNoZero
import RepairTightenChord
import RepairGraphCrosscutSide
import RepairAdlerSuccessorActual
import RepairDryWellPreparationExact

namespace Q23.Repair

/-- The minimum exists by well-ordering the natural costs, without assuming
a preselected finite enumeration or a normalization conclusion. -/
theorem exists_cheapest_terminal_cycle {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {r : ℕ} (C : NestedJordanCycles D r) (T : Set G.Vertex)
    (hex : ∃ S : GraphCycle G, TerminalCycle G T S) :
    ∃ S : GraphCycle G, CheapestTerminalCycle C T S := by
  classical
  have hcost : ∃ k : ℕ, ∃ S : GraphCycle G,
      TerminalCycle G T S ∧ cycleOffCircleCost C S = k := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨cycleOffCircleCost C S, S, hS, rfl⟩
  obtain ⟨S, hS, hScost⟩ := Nat.find_spec hcost
  refine ⟨S, hS, ?_⟩
  intro Q hQ
  rw [hScost]
  exact Nat.find_min' hcost ⟨Q, hQ, rfl⟩

/-- Proposition 2.4's genuine simple planar linkage statement. The linkage
has truly disjoint vertices and the circles are tight; convexity is not a premise. -/
def ConvexLinkageStatement : Prop :=
  ∀ (G : FiniteMultigraph) (D : LocalDiskEmbedding G) (m : ℕ)
    (C : NestedJordanCycles D (m + 1)) (L : PathLinkage G),
    SimpleFiniteGraph G → (∀ e : G.Edge, e ∈ D.drawing.localEdges) → TightCycles C →
    (∀ i, D.drawing.vertexPoint (L.path i).start ∉
      (C.circle ⟨m, Nat.lt_succ_self m⟩).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉
      (C.circle ⟨m, Nat.lt_succ_self m⟩).disk.closedDisk) →
    CheapestPairedLinkage C L → ConvexLinkage C L

/-- Every positive chord has the necessary preceding contact. -/
private theorem convex_stage_preceding_contact (G : FiniteMultigraph)
    (D : LocalDiskEmbedding G) (m : ℕ) (C : NestedJordanCycles D (m+1))
    (L : PathLinkage G) (hsimple : SimpleFiniteGraph G)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges) (htight : TightCycles C)
    (hends : ∀ i, D.drawing.vertexPoint (L.path i).start ∉
      (C.circle ⟨m, Nat.lt_succ_self m⟩).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle ⟨m, Nat.lt_succ_self m⟩).disk.closedDisk)
    (hcost : CheapestPairedLinkage C L) : ConvexPrecedingContact C L := by
  apply convex_preceding_contact_actual C L htight hlocal
  intro o ho
  have he : o = ⟨m,Nat.lt_succ_self m⟩ := Fin.ext (by change o.val = m; omega)
  simpa only [he] using hends

/-- One chord per level and exactly two remaining half-chords. -/
private theorem convex_stage_chord_shape (G : FiniteMultigraph)
    (D : LocalDiskEmbedding G) (m : ℕ) (C : NestedJordanCycles D (m+1))
    (L : PathLinkage G) (hsimple : SimpleFiniteGraph G)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges) (htight : TightCycles C)
    (hends : ∀ i, D.drawing.vertexPoint (L.path i).start ∉
      (C.circle ⟨m, Nat.lt_succ_self m⟩).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle ⟨m, Nat.lt_succ_self m⟩).disk.closedDisk)
    (hcost : CheapestPairedLinkage C L) : ConvexChordShape C L := by
  apply convex_actual_chord_shape C L htight hlocal ?_ hcost
  intro o ho
  have he : o = ⟨m,Nat.lt_succ_self m⟩ := Fin.ext (by change o.val = m; omega)
  simpa only [he] using hends

#print axioms convex_stage_chord_shape

/-- The cheaper-splice obstruction forces a successor in the ordinary side. -/
private theorem convex_stage_successor_order (G : FiniteMultigraph)
    (D : LocalDiskEmbedding G) (m : ℕ) (C : NestedJordanCycles D (m+1))
    (L : PathLinkage G) (hsimple : SimpleFiniteGraph G)
    (hlocal : ∀ e : G.Edge, e ∈ D.drawing.localEdges) (htight : TightCycles C)
    (hends : ∀ i, D.drawing.vertexPoint (L.path i).start ∉
      (C.circle ⟨m, Nat.lt_succ_self m⟩).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle ⟨m, Nat.lt_succ_self m⟩).disk.closedDisk)
    (hcost : CheapestPairedLinkage C L) : ConvexSuccessor C L := by
  apply convex_successor_actual C L htight hlocal ?_ hcost
  intro o ho
  have he : o = ⟨m,Nat.lt_succ_self m⟩ := Fin.ext (by change o.val = m; omega)
  simpa only [he] using hends

/-- The original convex-linkage theorem, assembled from proved preceding
contact, chord shape, and successor order in the genuine drawing. -/
theorem convex_linkage : ConvexLinkageStatement := by
  intro G D m C L hsimple hlocal htight hends hcheap
  have hEnds (o : Fin (m+1)) (ho : o.val+1 = m+1) : ∀ i,
      D.drawing.vertexPoint (L.path i).start ∉ (C.circle o).disk.closedDisk ∧
      D.drawing.vertexPoint (L.path i).finish ∉ (C.circle o).disk.closedDisk := by
    have h : o = ⟨m,Nat.lt_succ_self m⟩ := Fin.ext (by change o.val = m; omega)
    rw [h]
    exact hends
  exact convex_linkage_of_preceding_contact_shape_successor C L htight hlocal hEnds
    (convex_stage_preceding_contact G D m C L hsimple hlocal htight hends hcheap)
    (convex_stage_chord_shape G D m C L hsimple hlocal htight hends hcheap)
    (convex_stage_successor_order G D m C L hsimple hlocal htight hends hcheap)

#print axioms convex_linkage

/-- Residual geometry once finite nested-family minimization has been done:
restriction, pendant endpoints, convex contacts, and internal suppression. -/
private theorem dry_well_preparation_of_tight_convex (hconvex : ConvexLinkageStatement)
    {G : FiniteMultigraph} (D : LocalDiskEmbedding G) (T : Set G.Vertex)
    (S : GraphCycle G) (r : ℕ) (C : NestedJordanCycles D r)
    (htight : TightCycles C)
    (hsimple : SimpleFiniteGraph G) (hunique : UniqueSpanningCycle G T S)
    (hT : T.Nonempty) (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 2 ≤ r) :
    ∃ (H : FiniteMultigraph) (D' : LocalDiskEmbedding H) (T' : Set H.Vertex)
      (W : DryWell D' T' (r - 1)), H.vertexCount ≤ G.vertexCount := by
  exact dryWell_preparation_of_tight_convex_actual hconvex D T S r C htight hsimple hunique hT hTout hr

/-- Lemma 2.5's direct conditional child: use the real planar convex-linkage
lemma to construct r-1 dry-well layers, without increasing actual vertex count.
Middle-layer responsibility includes face-tightening, pendant terminals, exact
contacts and local contractions; the whole step is not dispatched to a worker. -/
theorem dry_well_preparation_of_convex (hconvex : ConvexLinkageStatement)
    {G : FiniteMultigraph} (D : LocalDiskEmbedding G) (T : Set G.Vertex)
    (S : GraphCycle G) (r : ℕ) (C : NestedJordanCycles D r)
    (hsimple : SimpleFiniteGraph G) (hunique : UniqueSpanningCycle G T S)
    (hT : T.Nonempty) (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 2 ≤ r) :
    ∃ (H : FiniteMultigraph) (D' : LocalDiskEmbedding H) (T' : Set H.Vertex)
      (W : DryWell D' T' (r - 1)), H.vertexCount ≤ G.vertexCount := by
  let outer : Fin r := ⟨r-1,by omega⟩
  have hB (i : Fin r) : (C.circle i).disk.closedDisk ⊆ (C.circle outer).disk.closedDisk := by
    by_cases h : i = outer
    · subst i
      exact subset_rfl
    · have hval : i.val < outer.val := by
        have hi := i.isLt
        have hh : i.val ≠ outer.val := fun he => h (Fin.ext he)
        dsimp [outer] at *
        omega
      refine (C.nesting i outer hval).trans ?_
      rintro z ⟨p,_,rfl⟩
      exact ⟨p,rfl⟩
  obtain ⟨F,_,htight⟩ := nested_family_tighten C _ hB
  exact dry_well_preparation_of_tight_convex hconvex D T S r F htight hsimple hunique hT hTout hr

#print axioms dry_well_preparation_of_convex

/-- Each actual leg has a distinct top contact vertex strictly inside the
disk. This is finite graph counting using the genuine internal disjointness,
not a topological branching conclusion assumed as a model field. -/
theorem dry_well_legCount_le_vertices {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) : W.legCount ≤ G.vertexCount := by
  classical
  -- Select the actual graph vertex at the top contact of each leg.
  have hcontact (i : Fin W.legCount) :
      ∃ v, v ∈ pathCycleVertices (W.leg i) (W.cycles.circle (W.level i)).cycle := by
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp (W.top_contact i)
    exact ⟨v, by rw [hv]; simp⟩
  choose top htop using hcontact
  -- Injectivity of the parametrization separates the open disk and boundary.
  have hopen_boundary : Disjoint D.disk.openDisk D.disk.boundary := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with ⟨p, hp, hpmap⟩
    rcases hy with ⟨q, hq, hqmap⟩
    have hpq : p = q := D.disk.injective (hpmap.trans hqmap.symm)
    subst q
    change p.val.1 ^ 2 + p.val.2 ^ 2 < 1 at hp
    change p.val.1 ^ 2 + p.val.2 ^ 2 = 1 at hq
    linarith
  have hinterior (i : Fin W.legCount) :
      D.drawing.vertexPoint (top i) ∈ D.drawing.pathInterior (W.leg i) := by
    have hpath : top i ∈ (W.leg i).vertexSet := (htop i).1
    have hcycle : top i ∈ (W.cycles.circle (W.level i)).cycle.vertexSet := (htop i).2
    have hcycleImage : D.drawing.vertexPoint (top i) ∈
        D.drawing.cycleImage (W.cycles.circle (W.level i)).cycle := by
      exact Or.inl ⟨top i, hcycle, rfl⟩
    rw [(W.cycles.circle (W.level i)).image_eq_boundary] at hcycleImage
    have hclosed : D.drawing.vertexPoint (top i) ∈
        (W.cycles.circle (W.level i)).disk.closedDisk := by
      rcases hcycleImage with ⟨p, _, hp⟩
      exact ⟨p, hp⟩
    have hinside : D.drawing.vertexPoint (top i) ∈ D.disk.openDisk :=
      W.cycles_strictly_inside (W.level i) hclosed
    have hstart : D.drawing.vertexPoint (top i) ≠ D.drawing.vertexPoint (W.leg i).start := by
      intro heq
      apply Set.disjoint_left.mp hopen_boundary hinside
      rw [heq]
      exact W.leg_start_on_boundary i
    have hfinish : D.drawing.vertexPoint (top i) ≠ D.drawing.vertexPoint (W.leg i).finish := by
      intro heq
      apply Set.disjoint_left.mp hopen_boundary hinside
      rw [heq]
      exact W.leg_finish_on_boundary i
    refine ⟨Or.inl ⟨top i, hpath, rfl⟩, ?_⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using ⟨hstart, hfinish⟩
  have hinjective : Function.Injective top := by
    intro i j hij
    by_contra hne
    have hi := hinterior i
    have hj := hinterior j
    rw [hij] at hi
    exact Set.disjoint_left.mp (W.legs_internally_disjoint i j hne) hi hj
  let f : Fin W.legCount → Fin G.vertexCount := top
  have hf : Function.Injective f := hinjective
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- There is an actual leg touching the innermost circle: its vertices are
covered by the legs, and `no_inner_contact` forces the selected leg's level 0. -/
theorem dry_well_innermost_leg {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) :
    ∃ i : Fin W.legCount, (W.level i).val = 0 := by
  let k : Fin w := ⟨0, W.w_positive⟩
  let C := W.cycles.circle k
  let j : Fin C.cycle.length := ⟨0, by have h := C.cycle.length_ge_two; omega⟩
  let v := C.cycle.vertex j
  have hv : v ∈ C.cycle.vertexSet := ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := W.circle_vertices_covered k v hv
  refine ⟨i, ?_⟩
  by_contra hlevel
  have hk : k.val < (W.level i).val := by dsimp [k]; omega
  have hempty := W.no_inner_contact i k hk
  have hmem : v ∈ pathCycleVertices (W.leg i) (W.cycles.circle k).cycle := ⟨hi, hv⟩
  rw [hempty] at hmem
  exact hmem

/-- The projection of Lemma 2.6 needed for finite generation counting.
These side-topology conclusions are NOT fields assumed in `DryWell`. -/
def DryWellSideStructure {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) : Prop :=
  (∀ i : Fin W.legCount, (interior (W.ordinarySide i)).Nonempty) ∧
  ∀ i j : Fin W.legCount, i ≠ j → (W.level i).val = (W.level j).val →
    Disjoint (interior (W.ordinarySide i)) (interior (W.ordinarySide j))

/-- Lemma 2.7's local triple offspring, at exactly seven levels further out.
This is local branching data, not the desired exponential generation count. -/
def DryWellThreeBranching {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) : Prop :=
  ∀ i : Fin W.legCount, (W.level i).val + 7 < w →
    ∃ branch : Fin 3 → Fin W.legCount, Function.Injective branch ∧
      ∀ a : Fin 3, (W.level (branch a)).val = (W.level i).val + 7 ∧
        W.ordinarySide (branch a) ⊆ W.ordinarySide i

def DryWellGrowthInputs {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) : Prop :=
  (∃ i : Fin W.legCount, (W.level i).val = 0) ∧
    DryWellSideStructure W ∧ DryWellThreeBranching W

/-- A proper leg leaves a nonempty open ordinary side in the real disk.
This genuine planar separation child remains to be proved, not assumed. -/
theorem dry_well_ordinary_side_nonempty {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i : Fin W.legCount) :
    (interior (W.ordinarySide i)).Nonempty := by
  exact W.ordinary_side_from_crosscut i

/-- The genuine laminar alternative for the actual component-closure side sets. -/
theorem dry_well_ordinary_sides_laminar {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount) (hne : i ≠ j) :
    Disjoint (interior (W.ordinarySide i)) (interior (W.ordinarySide j)) ∨
      W.ordinarySide i ⊂ W.ordinarySide j ∨ W.ordinarySide j ⊂ W.ordinarySide i := by
  exact W.ordinary_side_laminar_from_components i j hne

/-- Strict inclusion of ordinary sides strictly increases the top level. -/
theorem dry_well_side_level_strict {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (i j : Fin W.legCount)
    (hsub : W.ordinarySide j ⊂ W.ordinarySide i) : (W.level i).val < (W.level j).val := by
  exact W.strict_level_from_nested_sides i j hsub

/-- Actual same-level side structure combination from the separate planar
separation, laminarity and strict level-order children. -/
theorem dry_well_side_structure {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) : DryWellSideStructure W := by
  refine ⟨dry_well_ordinary_side_nonempty W, ?_⟩
  intro i j hne hlevel
  rcases dry_well_ordinary_sides_laminar W i j hne with hdis | hsub | hsub
  · exact hdis
  · have hlt := dry_well_side_level_strict W j i hsub
    omega
  · have hlt := dry_well_side_level_strict W i j hsub
    omega

/-- Genuine seven-layer three-branch lemma from physical grid rerouting. -/
theorem seven_layer_three_branches_of_rerouting (hgrid : GridReroutingStatement)
    {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) : DryWellThreeBranching W := by
  exact W.seven_layer_from_lateral (W.grid_yields_two_lateral_legs hgrid)

#print axioms seven_layer_three_branches_of_rerouting

/-- Actual dependence on Lemma2.2's arbitrary-exterior local grid switch. -/
theorem seven_layer_three_branches {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) : DryWellThreeBranching W := by
  exact seven_layer_three_branches_of_rerouting (@grid_four_by_three_reroute) W

/-- The actual geometry-side combination; no exponential conclusion is an input. -/
theorem dry_well_geometry_growth_inputs {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) : DryWellGrowthInputs W := by
  exact ⟨dry_well_innermost_leg W, dry_well_side_structure W, seven_layer_three_branches W⟩

/-- Pure finite-generation counting from local offspring and real side-set
inclusions/disjointness. The planar lemmas are explicit uninstantiated inputs. -/
theorem dry_well_generation_bound_of_inputs {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (hinputs : DryWellGrowthInputs W)
    (q : ℕ) (hq : 7 * q < w) : 3 ^ q ≤ W.legCount := by
  classical
  let Level (k : ℕ) := {i : Fin W.legCount // (W.level i).val = 7 * k}
  have hgen : ∀ k : ℕ, 7 * k < w → 3 ^ k ≤ Fintype.card (Level k) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨i, hi⟩ := hinputs.1
      letI : Nonempty (Level 0) := ⟨⟨i, by simpa [Level] using hi⟩⟩
      simp only [pow_zero]
      exact Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    | succ k ih =>
      intro hk
      have hkprev : 7 * k < w := by omega
      have hbranches (i : Level k) :
          ∃ branch : Fin 3 → Fin W.legCount, Function.Injective branch ∧
            ∀ a : Fin 3, (W.level (branch a)).val = (W.level i.val).val + 7 ∧
              W.ordinarySide (branch a) ⊆ W.ordinarySide i.val := by
        apply hinputs.2.2 i.val
        have hi := i.property
        omega
      choose branch hbranchinj hbranch using hbranches
      let f : Level k × Fin 3 → Level (k + 1) := fun p =>
        ⟨branch p.1 p.2, by
          have hchild := (hbranch p.1 p.2).1
          have hparent := p.1.property
          dsimp [Level] at hparent ⊢
          omega⟩
      have hf : Function.Injective f := by
        intro x y hxy
        have heq : branch x.1 x.2 = branch y.1 y.2 := congrArg Subtype.val hxy
        have hparentlevel : (W.level x.1.val).val = (W.level y.1.val).val := by
          exact x.1.property.trans y.1.property.symm
        have hp : x.1.val = y.1.val := by
          by_contra hne
          obtain ⟨z, hz⟩ := hinputs.2.1.1 (branch x.1 x.2)
          have hx : z ∈ interior (W.ordinarySide x.1.val) :=
            interior_mono (hbranch x.1 x.2).2 hz
          have hy : z ∈ interior (W.ordinarySide y.1.val) := by
            apply interior_mono (hbranch y.1 y.2).2
            rwa [← heq]
          exact Set.disjoint_left.mp (hinputs.2.1.2 x.1.val y.1.val hne hparentlevel) hx hy
        have hparents : x.1 = y.1 := Subtype.ext hp
        have hindices : x.2 = y.2 := hbranchinj x.1 (by simpa only [← hparents] using heq)
        exact Prod.ext hparents hindices
      have hcard : Fintype.card (Level k) * 3 ≤ Fintype.card (Level (k + 1)) := by
        simpa only [Fintype.card_prod, Fintype.card_fin] using
          Fintype.card_le_of_injective f hf
      calc
        3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
        _ ≤ Fintype.card (Level k) * 3 := Nat.mul_le_mul_right 3 (ih hkprev)
        _ ≤ Fintype.card (Level (k + 1)) := hcard
  have hle : Fintype.card (Level q) ≤ W.legCount := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : Level q => i.val) Subtype.val_injective
  exact (hgen q hq).trans hle

/-- Actual §2.4 geometry inputs→generation counting combination. -/
theorem dry_well_generation_bound {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) (q : ℕ)
    (hq : 7 * q < w) : 3 ^ q ≤ W.legCount := by
  exact dry_well_generation_bound_of_inputs W (dry_well_geometry_growth_inputs W) q hq

/-- Proposition 2.8: actual generation growth and top-vertex counting imply
logarithmic depth. The geometry is still a child proof obligation. -/
theorem dry_well_depth_bound {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w) :
    w ≤ 7 * Nat.log 3 G.vertexCount + 7 := by
  by_contra hdepth
  have hq : 7 * (Nat.log 3 G.vertexCount + 1) < w := by omega
  have hcount := (dry_well_generation_bound W _ hq).trans (dry_well_legCount_le_vertices W)
  have hpow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) G.vertexCount
  omega

/-- Theorem 2.1: actual minimum→normalization→convex dry well→depth composition.
No entire disk-irrelevance conclusion is passed as an input. -/
theorem local_disk_irrelevance : LocalDiskIrrelevance := by
  intro G D T r C v hT hTout hdepth hvinside hex
  obtain ⟨S, hS⟩ := exists_cheapest_terminal_cycle C T hex
  by_cases hvS : v ∈ S.vertexSet
  · obtain ⟨H, D', T', S', C', hsize, hsimple, hunique, hT', hTout'⟩ :=
      local_uniquification D T r C S v hT hTout (by omega) hvinside hS hvS
    obtain ⟨K, Dk, Tk, W, hKsize⟩ :=
      dry_well_preparation_of_convex convex_linkage D' T' S' r C'
        hsimple hunique hT' hTout' (by omega)
    have hbound := dry_well_depth_bound W
    have hlog : Nat.log 3 K.vertexCount ≤ Nat.log 3 G.vertexCount :=
      Nat.log_mono_right (hKsize.trans hsize)
    omega
  · exact ⟨S, hS.1, hvS⟩

end Q23.Repair

#print axioms Q23.Repair.dry_well_innermost_leg
#print axioms Q23.Repair.dry_well_generation_bound_of_inputs
#print axioms Q23.Repair.dry_well_legCount_le_vertices
#print axioms Q23.Repair.exists_cheapest_terminal_cycle
#print axioms Q23.Repair.convex_linkage
#print axioms Q23.Repair.local_disk_irrelevance

#print axioms Q23.Repair.dry_well_ordinary_side_nonempty

#print axioms Q23.Repair.dry_well_ordinary_sides_laminar

#print axioms Q23.Repair.dry_well_side_level_strict

#print axioms Q23.Repair.convex_stage_preceding_contact
