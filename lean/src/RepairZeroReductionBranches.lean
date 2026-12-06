import RepairZeroReductionQuotient
import Mathlib.Data.Nat.Find

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable (C : NestedJordanCycles D r) (S : GraphCycle G)

/-- Physical zero components on the original cycle, before choosing routes
or drawing a quotient. Every original zero S-edge belongs to one component. -/
structure ContactBranchPartition where
  count : ℕ
  branch : Fin count → GraphPath G
  branch_in_S : ∀ x, (branch x).vertexSet ⊆ S.vertexSet
  branch_zero : ∀ x, (branch x).edgeSet ⊆ S.edgeSet ∩ circleEdges C
  branch_disjoint : ∀ x y, x ≠ y → Disjoint (branch x).vertexSet (branch y).vertexSet
  covers_S : ∀ u ∈ S.vertexSet, ∃ x, u ∈ (branch x).vertexSet
  covers_contact : ∀ e ∈ S.edgeSet ∩ circleEdges C, ∃ x, e ∈ (branch x).edgeSet

namespace ContactBranchPartition

variable {C S} (B : ContactBranchPartition C S)

private theorem edge_src_mem (P : GraphPath G) (e : G.Edge) (h : e ∈ P.edgeSet) :
    G.src e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := h
  rcases P.incidence i with ⟨h,_⟩ | ⟨h,_⟩
  · exact ⟨i.castSucc,h.symm⟩
  · exact ⟨i.succ,h.symm⟩

private theorem edge_dst_mem (P : GraphPath G) (e : G.Edge) (h : e ∈ P.edgeSet) :
    G.dst e ∈ P.vertexSet := by
  obtain ⟨i,rfl⟩ := h
  rcases P.incidence i with ⟨_,h⟩ | ⟨_,h⟩
  · exact ⟨i.succ,h.symm⟩
  · exact ⟨i.castSucc,h.symm⟩

/-- Any zero S-edge incident to a component belongs to that same component.
This is the maximality condition for true contact components, already before
the remaining route data have been constructed. -/
theorem contact_maximal (x : Fin B.count) (e : G.Edge)
    (he : e ∈ S.edgeSet ∩ circleEdges C)
    (hinc : G.src e ∈ (B.branch x).vertexSet ∨ G.dst e ∈ (B.branch x).vertexSet) :
    e ∈ (B.branch x).edgeSet := by
  obtain ⟨y,hy⟩ := B.covers_contact e he
  have hxy : x = y := by
    by_contra hne
    have dis := Set.disjoint_left.mp (B.branch_disjoint x y hne)
    rcases hinc with h | h
    · exact dis h (edge_src_mem (B.branch y) e hy)
    · exact dis h (edge_dst_mem (B.branch y) e hy)
  exact hxy.symm ▸ hy

#print axioms contact_maximal

/-- The exact physical quotient composition requires routes only for the
remaining edges. The branch versus route edge ownership is proved here. -/
noncomputable def withRoutes (m : ℕ) (Q : Fin m → GraphPath G)
    (hpositive : ∀ f, 0 < (Q f).length)
    (hallowed : ∀ f, (Q f).edgeSet ⊆ retainedEdges C S)
    (hstart : ∀ f, (Q f).start ∈ S.vertexSet)
    (hfinish : ∀ f, (Q f).finish ∈ S.vertexSet)
    (hinner : ∀ f j, pathInside (Q f) j → (Q f).vertex j ∉ S.vertexSet)
    (havoid : ∀ f g, f ≠ g → ∀ j, pathInside (Q f) j →
      (Q f).vertex j ∉ (Q g).vertexSet)
    (hnot : ∀ f e, e ∈ (Q f).edgeSet → e ∉ S.edgeSet ∩ circleEdges C)
    (hcover : ∀ e ∈ retainedEdges C S \ (S.edgeSet ∩ circleEdges C),
      ∃! f, e ∈ (Q f).edgeSet) : PhysicalPiecePartition C S where
  branchCount := B.count
  routeCount := m
  branch := B.branch
  route := Q
  branch_in_S := B.branch_in_S
  branch_zero := B.branch_zero
  branch_disjoint := B.branch_disjoint
  covers_S := B.covers_S
  route_nonempty := hpositive
  route_allowed := hallowed
  route_start_on_S := hstart
  route_finish_on_S := hfinish
  route_inner_off_S := hinner
  route_inner_avoids_routes := havoid
  route_contains_no_contact_edge := hnot
  edge_owner := by
    classical
    intro e he
    by_cases hz : e ∈ S.edgeSet ∩ circleEdges C
    · obtain ⟨x,hx⟩ := B.covers_contact e hz
      refine ⟨Sum.inl x,hx,?_⟩
      intro y hy
      cases y with
      | inl y =>
        congr 1
        by_contra hne
        exact Set.disjoint_left.mp (B.branch_disjoint y x hne)
          (edge_src_mem (B.branch y) e hy) (edge_src_mem (B.branch x) e hx)
      | inr f => exact (hnot f e hy hz).elim
    · obtain ⟨f,hf,hu⟩ := hcover e ⟨he,hz⟩
      refine ⟨Sum.inr f,hf,?_⟩
      intro y hy
      cases y with
      | inl y => exact (hz (B.branch_zero y hy)).elim
      | inr g => exact congrArg Sum.inr (hu g hy)

#print axioms withRoutes
end ContactBranchPartition
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set

variable {G : FiniteMultigraph}

private def startsRun (good : ℕ → Prop) (a : ℕ) : Prop := a = 0 ∨ ¬ good (a-1)
private def staysRun (good : ℕ → Prop) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → good i

private noncomputable def runEnd (good : ℕ → Prop) (n a : ℕ) : ℕ :=
  open Classical in Nat.findGreatest (staysRun good a) n

private theorem runEnd_bounds (good : ℕ → Prop) (n a : ℕ) (ha : a ≤ n) :
    a ≤ runEnd good n a ∧ runEnd good n a ≤ n ∧ staysRun good a (runEnd good n a) := by
  classical
  have hs : staysRun good a a := fun i h₁ h₂ => (by omega : False).elim
  exact ⟨Nat.le_findGreatest ha hs,Nat.findGreatest_le _,Nat.findGreatest_spec ha hs⟩

private theorem belongs_run (good : ℕ → Prop) (n k : ℕ) (hk : k ≤ n) :
    ∃ a ≤ k, startsRun good a ∧ k ≤ runEnd good n a := by
  classical
  let a := Nat.findGreatest (startsRun good) k
  have ha : a ≤ k := Nat.findGreatest_le _
  have haS : startsRun good a := Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)
  have haK : staysRun good a k := by
    intro i hi hik
    by_contra hn
    have hstart : startsRun good (i+1) := Or.inr (by simpa using hn)
    have hbound : i+1 ≤ a := Nat.le_findGreatest (by omega) hstart
    omega
  exact ⟨a,ha,haS,Nat.le_findGreatest hk haK⟩

private theorem runs_disjoint (good : ℕ → Prop) (n a b k : ℕ)
    (ha : a ≤ n) (hb : b ≤ n) (haS : startsRun good a) (hbS : startsRun good b)
    (haK : a ≤ k ∧ k ≤ runEnd good n a) (hbK : b ≤ k ∧ k ≤ runEnd good n b) :
    a = b := by
  have dir (u v : ℕ) (hu : u ≤ n) (huv : u < v) (hvS : startsRun good v)
      (hvK : v ≤ k) (hkU : k ≤ runEnd good n u) : False := by
    rcases hvS with h | h
    · omega
    · exact h ((runEnd_bounds good n u hu).2.2 (v-1) (by omega) (by omega))
  by_contra h
  rcases lt_or_gt_of_ne h with hab | hba
  · exact dir a b ha hab hbS hbK.1 haK.2
  · exact dir b a hb hba haS haK.1 hbK.2

private def slicePath (P : GraphPath G) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P.length) :
    GraphPath G where
  length := b-a
  vertex j := P.vertex ⟨a+j.val,by have := j.isLt; omega⟩
  edge j := P.edge ⟨a+j.val,by have := j.isLt; omega⟩
  vertex_injective := by
    intro i j h
    have he := congrArg Fin.val (P.vertex_injective h)
    apply Fin.ext
    change a+i.val = a+j.val at he
    omega
  incidence := by
    intro i
    exact P.incidence ⟨a+i.val,by have := i.isLt; omega⟩

private theorem slicePath_vertices (P : GraphPath G) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ P.length) :
    (slicePath P a b hab hb).vertexSet =
      {u | ∃ i : Fin (P.length+1), a ≤ i.val ∧ i.val ≤ b ∧ P.vertex i = u} := by
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    change i.val < b-a+1 at hi
    refine ⟨⟨a+i.val,by omega⟩,?_,?_,rfl⟩
    · change a ≤ a+i.val
      omega
    · change a+i.val ≤ b
      omega
  · rintro ⟨i,hi,hi',rfl⟩
    let k : Fin (b-a+1) := ⟨i.val-a,by omega⟩
    refine ⟨k,?_⟩
    apply congrArg P.vertex
    apply Fin.ext
    change a+(i.val-a) = i.val
    omega

private theorem slicePath_edges (P : GraphPath G) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ P.length) :
    (slicePath P a b hab hb).edgeSet =
      {e | ∃ i : Fin P.length, a ≤ i.val ∧ i.val < b ∧ P.edge i = e} := by
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    change i.val < b-a at hi
    refine ⟨⟨a+i.val,by omega⟩,?_,?_,rfl⟩
    · change a ≤ a+i.val
      omega
    · change a+i.val < b
      omega
  · rintro ⟨i,hi,hi',rfl⟩
    let k : Fin (b-a) := ⟨i.val-a,by omega⟩
    refine ⟨k,?_⟩
    apply congrArg P.edge
    apply Fin.ext
    change a+(i.val-a) = i.val
    omega

private def pathGood (P : GraphPath G) (Z : Set G.Edge) (i : ℕ) : Prop :=
  ∃ h : i < P.length, P.edge ⟨i,h⟩ ∈ Z

private abbrev RunStart (P : GraphPath G) (Z : Set G.Edge) :=
  {a : Fin (P.length + 1) // startsRun (pathGood P Z) a.val}

private noncomputable def runPath (P : GraphPath G) (Z : Set G.Edge) (x : RunStart P Z) :
    GraphPath G :=
  let a := x.val.val
  let b := runEnd (pathGood P Z) P.length a
  let h := runEnd_bounds (pathGood P Z) P.length a (Nat.le_of_lt_succ x.val.isLt)
  slicePath P a b h.1 h.2.1

private theorem run_path_on_P (P : GraphPath G) (Z : Set G.Edge) (x : RunStart P Z) :
    (runPath P Z x).vertexSet ⊆ P.vertexSet := by
  unfold runPath
  rw [slicePath_vertices]
  rintro u ⟨i,_,_,hi⟩
  exact ⟨i,hi⟩

private theorem run_path_edges_zero (P : GraphPath G) (Z : Set G.Edge) (x : RunStart P Z) :
    (runPath P Z x).edgeSet ⊆ P.edgeSet ∩ Z := by
  unfold runPath
  rw [slicePath_edges]
  rintro e ⟨i,hlo,hhi,rfl⟩
  have hGood := (runEnd_bounds (pathGood P Z) P.length x.val.val
    (Nat.le_of_lt_succ x.val.isLt)).2.2 i.val hlo hhi
  obtain ⟨_,hz⟩ := hGood
  exact ⟨⟨i,rfl⟩,hz⟩

private theorem run_paths_vertex_disjoint (P : GraphPath G) (Z : Set G.Edge)
    (x y : RunStart P Z) (hne : x ≠ y) :
    Disjoint (runPath P Z x).vertexSet (runPath P Z y).vertexSet := by
  apply Set.disjoint_left.mpr
  intro u hx hy
  unfold runPath at hx hy
  rw [slicePath_vertices] at hx hy
  obtain ⟨i,hix,hix',rfl⟩ := hx
  obtain ⟨j,hjy,hjy',hji⟩ := hy
  have hij := P.vertex_injective hji
  subst j
  exact hne (Subtype.ext (Fin.ext (runs_disjoint (pathGood P Z) P.length x.val.val y.val.val
    i.val (Nat.le_of_lt_succ x.val.isLt) (Nat.le_of_lt_succ y.val.isLt)
    x.property y.property ⟨hix,hix'⟩ ⟨hjy,hjy'⟩)))

private theorem run_paths_cover_vertices (P : GraphPath G) (Z : Set G.Edge)
    (u : G.Vertex) (hu : u ∈ P.vertexSet) :
    ∃ x : RunStart P Z, u ∈ (runPath P Z x).vertexSet := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨a,ha,has,hei⟩ := belongs_run (pathGood P Z) P.length i.val (Nat.le_of_lt_succ i.isLt)
  refine ⟨⟨⟨a,by have := i.isLt; omega⟩,has⟩,?_⟩
  unfold runPath
  rw [slicePath_vertices]
  exact ⟨i,ha,hei,rfl⟩

private theorem run_paths_cover_edges (P : GraphPath G) (Z : Set G.Edge)
    (e : G.Edge) (he : e ∈ P.edgeSet ∩ Z) :
    ∃ x : RunStart P Z, e ∈ (runPath P Z x).edgeSet := by
  obtain ⟨⟨i,rfl⟩,heZ⟩ := he
  obtain ⟨a,ha,has,hei⟩ := belongs_run (pathGood P Z) P.length i.val (Nat.le_of_lt i.isLt)
  let b := runEnd (pathGood P Z) P.length a
  have hlt : i.val < b := by
    by_contra! hle
    have heq : i.val = b := le_antisymm hei hle
    have hall := (runEnd_bounds (pathGood P Z) P.length a (Nat.le_trans ha
      (Nat.le_of_lt i.isLt))).2.2
    have hnext : staysRun (pathGood P Z) a (i.val + 1) := by
      intro j hja hj
      by_cases hj' : j = i.val
      · subst j
        exact ⟨i.isLt,heZ⟩
      · exact hall j hja (by omega)
    classical
    have hbound : i.val + 1 ≤ b := Nat.le_findGreatest i.isLt hnext
    omega
  refine ⟨⟨⟨a,by have := i.isLt; omega⟩,has⟩,?_⟩
  unfold runPath
  rw [slicePath_edges]
  exact ⟨i,ha,hlt,rfl⟩

/-- Cutting the input cycle at any positive edge gives a spanning path
containing every zero (circle) edge of that cycle. -/
theorem cutSpanningPath_of_offCircleEdge {D : LocalDiskEmbedding G} {r : ℕ}
    (C : NestedJordanCycles D r) (S : GraphCycle G) (b : Fin S.length)
    (hb : S.edge b ∉ circleEdges C) :
    ∃ P : GraphPath G, P.vertexSet = S.vertexSet ∧ P.edgeSet ⊆ S.edgeSet ∧
      S.edgeSet ∩ circleEdges C ⊆ P.edgeSet := by
  let a := cycleNext S.length (by have := S.length_ge_two; omega) b
  have hn := S.length_ge_two
  have ha : a.val = (b.val+1)%S.length := rfl
  have hab : a ≠ b := by
    intro he
    have hv := congrArg Fin.val he
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      omega
    · have hh : b.val+1=S.length := by have := b.isLt; omega
      rw [hh,Nat.mod_self] at ha
      omega
  have hd : cycleForwardDistance S.length a b = S.length - 1 := by
    unfold cycleForwardDistance
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha,show b.val + S.length - (b.val+1) = S.length - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    · have hh : b.val+1=S.length := by have := b.isLt; omega
      rw [hh,Nat.mod_self] at ha
      rw [ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]
      omega
  obtain ⟨P,_,_,_,_,hV,hE⟩ := graphCycle_forward_arc S a b hab
  refine ⟨P,?_,?_,?_⟩
  · rw [hV]
    ext u
    constructor
    · rintro ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨i,rfl,?_⟩
      rw [hd]
      unfold cycleForwardDistance
      have hmod := Nat.mod_lt (i.val + S.length - a.val) (show 0 < S.length by omega)
      omega
  · rw [hE]
    rintro e ⟨i,rfl,_⟩
    exact ⟨i,rfl⟩
  · rw [hE]
    rintro e ⟨⟨i,rfl⟩,he⟩
    refine ⟨i,rfl,?_⟩
    rw [hd]
    have hin : i ≠ b := fun h => hb (h ▸ he)
    have hi := i.isLt
    have hb' := b.isLt
    have ha' := a.isLt
    have hne : i.val ≠ b.val := fun h => hin (Fin.ext h)
    unfold cycleForwardDistance
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha]
      by_cases hi' : i.val < b.val+1
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show i.val+S.length-(b.val+1) = S.length + (i.val-(b.val+1)) by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega
    · have hh : b.val+1=S.length := by omega
      rw [hh,Nat.mod_self] at ha
      rw [ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
      omega

private theorem contactBranches_of_cutPath {D : LocalDiskEmbedding G} {r : ℕ}
    (C : NestedJordanCycles D r) (S : GraphCycle G) (P : GraphPath G)
    (hV : P.vertexSet = S.vertexSet) (hE : P.edgeSet ⊆ S.edgeSet)
    (hZ : S.edgeSet ∩ circleEdges C ⊆ P.edgeSet) :
    Nonempty (ContactBranchPartition C S) := by
  classical
  let Z := circleEdges C
  let R := RunStart P Z
  letI : Fintype R := Fintype.ofFinite R
  let E : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let B := fun k => runPath P Z (E k)
  refine ⟨⟨Fintype.card R,B,?_,?_,?_,?_,?_⟩⟩
  · intro x
    rw [← hV]
    exact run_path_on_P P Z (E x)
  · intro x e he
    have h := run_path_edges_zero P Z (E x) he
    exact ⟨hE h.1,h.2⟩
  · intro x y hne
    exact run_paths_vertex_disjoint P Z _ _ (fun h => hne (E.injective h))
  · intro u hu
    obtain ⟨x,hx⟩ := run_paths_cover_vertices P Z u (hV.symm ▸ hu)
    exact ⟨E.symm x,by simpa only [B,Equiv.apply_symm_apply] using hx⟩
  · intro e he
    obtain ⟨x,hx⟩ := run_paths_cover_edges P Z e ⟨hZ he,he.2⟩
    exact ⟨E.symm x,by simpa only [B,Equiv.apply_symm_apply] using hx⟩

/-- Original input hypothesis: the chosen exterior terminal lies on S, so
some S edge is outside the specified circle edge union. The cut and the
maximal zero-run partition are completely actual. -/
theorem original_contact_branch_partition {D : LocalDiskEmbedding G} {r : ℕ}
    (C : NestedJordanCycles D r) (S : GraphCycle G) (t : G.Vertex)
    (ht : t ∈ S.vertexSet) (hout : D.drawing.vertexPoint t ∉ D.disk.closedDisk) :
    Nonempty (ContactBranchPartition C S) := by
  obtain ⟨b,rfl⟩ := ht
  have he : S.edge b ∉ circleEdges C := by
    intro he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    obtain ⟨j,hj⟩ := hi
    have hinc : S.vertex b ∈ (C.circle i).cycle.vertexSet := by
      have hh := (C.circle i).cycle.incidence j
      rw [hj] at hh
      rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        rcases S.incidence b with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
      · exact ⟨j,h₁.symm.trans h₃⟩
      · exact ⟨_,h₂.symm.trans h₄⟩
      · exact ⟨_,h₁.symm.trans h₃⟩
      · exact ⟨j,h₂.symm.trans h₄⟩
    have hboundary := ((C.circle i).mem_boundary_iff_vertex _).mpr hinc
    rw [(C.circle i).disk.boundary_eq_closed_sdiff_open] at hboundary
    exact hout (C.disks_in_disk i hboundary.1)
  obtain ⟨P,hV,hE,hZ⟩ := cutSpanningPath_of_offCircleEdge C S b he
  exact contactBranches_of_cutPath C S P hV hE hZ

/-- The exact exterior-terminal assumptions of local zero-cost reduction
already produce its physical branch family. -/
theorem contact_branch_partition_of_reduction_inputs
    {D : LocalDiskEmbedding G} {r : ℕ} (C : NestedJordanCycles D r) (S : GraphCycle G)
    (T : Set G.Vertex) (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hS : CheapestTerminalCycle C T S) :
    Nonempty (ContactBranchPartition C S) := by
  obtain ⟨t,ht⟩ := hT
  exact original_contact_branch_partition C S t (hS.1 ht) (hTout t ht)

#print axioms contact_branch_partition_of_reduction_inputs
#print axioms cutSpanningPath_of_offCircleEdge
#print axioms original_contact_branch_partition
end Q23.Repair.Normalization
