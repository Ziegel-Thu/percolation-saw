import RepairZeroReductionRoutes
import RepairPathIndexInterval
import Mathlib.Data.Finset.Sort

open Set
namespace Q23.Repair.Normalization

variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

/-- A cyclic arrangement of the actual contact branches, with the original
positive seam edges. There is no quotient cycle or route order in this input. -/
structure SpanningSeams where
  length : ℕ
  long : 2 ≤ length
  vertex : Fin length ≃ P.quotientGraph.Vertex
  seam : Fin length → G.Edge
  seam_injective : Function.Injective seam
  seam_exact : Set.range seam = S.edgeSet \ circleEdges C
  seam_touches : ∀ i, let j := cycleNext length (by omega) i
    ((G.src (seam i) ∈ (P.branch (vertex i)).vertexSet ∧
      G.dst (seam i) ∈ (P.branch (vertex j)).vertexSet) ∨
     (G.src (seam i) ∈ (P.branch (vertex j)).vertexSet ∧
      G.dst (seam i) ∈ (P.branch (vertex i)).vertexSet))

private theorem singletonRoute_incides {Q : GraphPath G} {e : G.Edge}
    (h : Q.length = 1) (he : Q.edgeSet = {e}) : G.Incident e Q.start Q.finish := by
  let j : Fin Q.length := ⟨0,by omega⟩
  have hj : Q.edge j = e := Set.mem_singleton_iff.mp (he ▸ (show Q.edge j ∈ Q.edgeSet from ⟨j,rfl⟩))
  have h₀ : j.castSucc = 0 := Fin.ext rfl
  have h₁ : j.succ = Fin.last Q.length := Fin.ext h.symm
  have hi := Q.incidence j
  rw [hj,h₀,h₁] at hi
  exact hi

namespace SpanningSeams
variable {P} (A : SpanningSeams P)

private theorem seam_positive (i : Fin A.length) :
    A.seam i ∈ S.edgeSet \ circleEdges C := by
  rw [← A.seam_exact]
  exact ⟨i,rfl⟩

noncomputable def routeOf (i : Fin A.length) : P.quotientGraph.Edge :=
  Classical.choose (P.exists_unique_route_for_off_circle_S_edge (A.seam i)
    (A.seam_positive i).1 (A.seam_positive i).2)

theorem routeOf_spec (i : Fin A.length) :
    (P.route (A.routeOf i)).length = 1 ∧ (P.route (A.routeOf i)).edgeSet = {A.seam i} :=
  (Classical.choose_spec (P.exists_unique_route_for_off_circle_S_edge (A.seam i)
    (A.seam_positive i).1 (A.seam_positive i).2)).1

theorem routeOf_injective : Function.Injective A.routeOf := by
  intro i j h
  apply A.seam_injective
  have hi := (A.routeOf_spec i).2
  rw [h] at hi
  have he : ({A.seam i} : Set G.Edge) = {A.seam j} := hi.symm.trans (A.routeOf_spec j).2
  exact Set.mem_singleton_iff.mp (he ▸ (show A.seam i ∈ ({A.seam i} : Set G.Edge) from rfl))

/-- First exact composition: physical seam incidence implies an actual
graph-cycle order in the already computed quotient. -/
noncomputable def toCycleOrder : P.CycleOrder where
  length := A.length
  length_ge_two := A.long
  vertex := A.vertex
  edge := A.routeOf
  vertex_injective := A.vertex.injective
  edge_injective := A.routeOf_injective
  touches := by
    intro i
    have hroute := A.routeOf_spec i
    have hinc := singletonRoute_incides hroute.1 hroute.2
    rcases A.seam_touches i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      rcases hinc with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
    · exact Or.inl ⟨h₃ ▸ h₁,h₄ ▸ h₂⟩
    · exact Or.inr ⟨h₄ ▸ h₂,h₃ ▸ h₁⟩
    · exact Or.inr ⟨h₃ ▸ h₁,h₄ ▸ h₂⟩
    · exact Or.inl ⟨h₄ ▸ h₂,h₃ ▸ h₁⟩

theorem toCycleOrder_spans : A.toCycleOrder.toGraphCycle.vertexSet = Set.univ :=
  Set.range_eq_univ.mpr A.vertex.surjective

theorem toCycleOrder_exact_image (f : P.quotientGraph.Edge) :
    f ∈ A.toCycleOrder.toGraphCycle.edgeSet ↔
      ∃ e ∈ S.edgeSet, e ∉ circleEdges C ∧
        (P.route f).length = 1 ∧ (P.route f).edgeSet = {e} := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨A.seam i,(A.seam_positive i).1,(A.seam_positive i).2,A.routeOf_spec i⟩
  · rintro ⟨e,heS,heC,h₁,h₂⟩
    have he : e ∈ Set.range A.seam := A.seam_exact.symm ▸ (⟨heS,heC⟩ : e ∈ S.edgeSet \ circleEdges C)
    obtain ⟨i,rfl⟩ := he
    obtain ⟨g,_,hg⟩ := P.exists_unique_route_for_off_circle_S_edge (A.seam i) heS heC
    exact ⟨i,(hg _ (A.routeOf_spec i)).trans (hg f ⟨h₁,h₂⟩).symm⟩

#print axioms toCycleOrder
#print axioms toCycleOrder_spans
#print axioms toCycleOrder_exact_image
end SpanningSeams
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable (P : PhysicalPiecePartition C S)

private structure SpanningCut (S : GraphCycle G) (e : G.Edge) where
  path : GraphPath G
  vertices : path.vertexSet = S.vertexSet
  edges : path.edgeSet = S.edgeSet \ {e}
  seam : G.Incident e path.finish path.start

private theorem spanningCut_exists (S : GraphCycle G) (b : Fin S.length) :
    Nonempty (SpanningCut S (S.edge b)) := by
  let a := cycleNext S.length (by have := S.length_ge_two; omega) b
  have hn := S.length_ge_two
  have ha : a.val = (b.val+1)%S.length := rfl
  have hdist (i : Fin S.length) : cycleForwardDistance S.length a i =
      if i.val < b.val+1 then i.val+S.length-(b.val+1) else i.val-(b.val+1) := by
    unfold cycleForwardDistance
    have hi := i.isLt
    have hb := b.isLt
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha]
      split_ifs with hi'
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show i.val+S.length-(b.val+1) = S.length + (i.val-(b.val+1)) by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    · have he : b.val+1=S.length := by omega
      rw [he,Nat.mod_self] at ha
      rw [he,ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi,if_pos hi]
      omega
  have hd : cycleForwardDistance S.length a b = S.length-1 := by
    rw [hdist,if_pos (by omega)]
    omega
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    have hb := b.isLt
    by_cases hb' : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt hb'] at ha
      omega
    · have he : b.val+1=S.length := by omega
      rw [he,Nat.mod_self] at ha
      omega
  obtain ⟨Q,_,_,hstart,hfinish,hV,hE⟩ := graphCycle_forward_arc S a b hab
  refine ⟨⟨Q,?_,?_,?_⟩⟩
  · rw [hV]
    ext u
    constructor
    · rintro ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨i,rfl,?_⟩
      rw [hd]
      unfold cycleForwardDistance
      have := Nat.mod_lt (i.val+S.length-a.val) (show 0 < S.length by omega)
      omega
  · rw [hE]
    ext e
    constructor
    · rintro ⟨i,rfl,h⟩
      refine ⟨⟨i,rfl⟩,?_⟩
      intro hi
      have he := S.edge_injective (Set.mem_singleton_iff.mp hi)
      subst i
      omega
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,rfl,?_⟩
      have hi' : i.val ≠ b.val := fun he => hi (Set.mem_singleton_iff.mpr (congrArg S.edge (Fin.ext he)))
      have := i.isLt
      rw [hd,hdist]
      split_ifs <;> omega
  · rw [hstart,hfinish]
    exact S.incidence b

/-- Exact description of branch intervals in the linear sequence obtained
by cutting one positive edge. Intervals use the unmodified path vertices
and edge identities, allow singleton branches, and carry no quotient order. -/
structure LinearBranchLayout (Q : GraphPath G) where
  lo : P.quotientGraph.Vertex → Fin (Q.length+1)
  hi : P.quotientGraph.Vertex → Fin (Q.length+1)
  nonempty : ∀ x, (lo x).val ≤ (hi x).val
  vertices : ∀ x, (P.branch x).vertexSet =
    {v | ∃ i : Fin (Q.length+1), v = Q.vertex i ∧ (lo x).val ≤ i.val ∧ i.val ≤ (hi x).val}
  edges : ∀ x, (P.branch x).edgeSet =
    {e | ∃ i : Fin Q.length, e = Q.edge i ∧ (lo x).val ≤ i.val ∧ i.val < (hi x).val}
  covers : ∀ i : Fin (Q.length+1), ∃ x, (lo x).val ≤ i.val ∧ i.val ≤ (hi x).val

private theorem linearBranchLayout_exists {e : G.Edge} (Z : SpanningCut S e)
    (he : e ∉ circleEdges C) : Nonempty (LinearBranchLayout P Z.path) := by
  have hbV (x : P.quotientGraph.Vertex) : (P.branch x).vertexSet ⊆ Z.path.vertexSet :=
    Z.vertices.symm ▸ P.branch_in_S x
  have hbE (x : P.quotientGraph.Vertex) : (P.branch x).edgeSet ⊆ Z.path.edgeSet := by
    rw [Z.edges]
    intro f hf
    refine ⟨(P.branch_zero x hf).1,?_⟩
    intro heq
    exact he ((Set.mem_singleton_iff.mp heq) ▸ (P.branch_zero x hf).2)
  choose a b ha hb hV hE using fun x : P.quotientGraph.Vertex =>
    graphPath_subpath_index_interval (P.branch x) Z.path (hbV x) (hbE x)
  let lo (x : P.quotientGraph.Vertex) : Fin (Z.path.length+1) :=
    ⟨min (a x).val (b x).val,by have := (a x).isLt; omega⟩
  let hi (x : P.quotientGraph.Vertex) : Fin (Z.path.length+1) :=
    ⟨max (a x).val (b x).val,by have := (a x).isLt; have := (b x).isLt; omega⟩
  have hlo (x : P.quotientGraph.Vertex) : (lo x).val = min (a x).val (b x).val := rfl
  have hhi (x : P.quotientGraph.Vertex) : (hi x).val = max (a x).val (b x).val := rfl
  refine ⟨⟨lo,hi,?_,?_,?_,?_⟩⟩
  · intro x
    rw [hlo,hhi]
    exact (min_le_left _ _).trans (le_max_left _ _)
  · intro x
    simpa only [hlo,hhi] using hV x
  · intro x
    simpa only [hlo,hhi] using hE x
  · intro i
    have hx : Z.path.vertex i ∈ S.vertexSet := Z.vertices ▸ ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := P.covers_S _ hx
    rw [hV x] at hx
    obtain ⟨j,he,hj₀,hj₁⟩ := hx
    have heq := Z.path.vertex_injective he
    subst j
    exact ⟨x,hlo x ▸ hj₀,hhi x ▸ hj₁⟩

namespace LinearBranchLayout
variable {P} {Q : GraphPath G} (B : LinearBranchLayout P Q)

theorem disjoint (x y : P.quotientGraph.Vertex) (h : x ≠ y) (i : Fin (Q.length+1))
    (hx : (B.lo x).val ≤ i.val ∧ i.val ≤ (B.hi x).val) :
    ¬ ((B.lo y).val ≤ i.val ∧ i.val ≤ (B.hi y).val) := by
  intro hy
  have hx' : Q.vertex i ∈ (P.branch x).vertexSet := by rw [B.vertices]; exact ⟨i,rfl,hx⟩
  have hy' : Q.vertex i ∈ (P.branch y).vertexSet := by rw [B.vertices]; exact ⟨i,rfl,hy⟩
  exact Set.disjoint_left.mp (P.branch_disjoint x y h) hx' hy' 

theorem lo_injective : Function.Injective B.lo := by
  intro x y h
  by_contra hn
  exact B.disjoint x y hn (B.lo x) ⟨le_rfl,B.nonempty x⟩ (h.symm ▸ ⟨le_rfl,B.nonempty y⟩)

theorem hi_lt_of_lo_lt (x y : P.quotientGraph.Vertex)
    (h : (B.lo x).val < (B.lo y).val) : (B.hi x).val < (B.lo y).val := by
  by_contra! hh
  have hne : x ≠ y := fun he => (lt_irrefl _ (he ▸ h))
  exact B.disjoint x y hne (B.lo y) ⟨h.le,hh⟩ ⟨le_rfl,B.nonempty y⟩

private noncomputable def starts : Finset (Fin (Q.length+1)) :=
  (Finset.univ : Finset (Fin P.branchCount)).map ⟨B.lo,B.lo_injective⟩

private theorem starts_card : B.starts.card = P.branchCount := by
  classical
  simp [starts,FiniteMultigraph.Vertex,PhysicalPiecePartition.quotientGraph]

private noncomputable def startIso : Fin P.branchCount ≃o B.starts :=
  Finset.orderIsoOfFin B.starts B.starts_card

private noncomputable def branchIso : P.quotientGraph.Vertex ≃ B.starts := by
  letI : Fintype P.quotientGraph.Vertex := inferInstanceAs (Fintype (Fin P.branchCount))
  exact
    Equiv.ofBijective (fun x => ⟨B.lo x,by
      unfold starts
      exact Finset.mem_map.mpr ⟨x,Finset.mem_univ (x : Fin P.branchCount),rfl⟩⟩)
    ⟨fun _ _ h => B.lo_injective (congrArg Subtype.val h),by
      rintro ⟨i,hi⟩
      unfold starts at hi
      obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hi
      exact ⟨x,Subtype.ext hx⟩⟩

noncomputable def order : Fin P.branchCount ≃ P.quotientGraph.Vertex :=
  B.startIso.toEquiv.trans B.branchIso.symm

private theorem ordered_lo_eq (i : Fin P.branchCount) :
    B.lo (B.order i) = (B.startIso i).val := by
  have h := congrArg Subtype.val (B.branchIso.apply_symm_apply (B.startIso i))
  exact h

theorem strictly_increasing {i j : Fin P.branchCount} (h : i < j) :
    (B.lo (B.order i)).val < (B.lo (B.order j)).val := by
  rw [B.ordered_lo_eq,B.ordered_lo_eq]
  exact B.startIso.strictMono h

theorem strictly_separated {i j : Fin P.branchCount} (h : i < j) :
    (B.hi (B.order i)).val < (B.lo (B.order j)).val :=
  B.hi_lt_of_lo_lt _ _ (B.strictly_increasing h)

theorem first_starts_zero {h : 0 < P.branchCount} :
    (B.lo (B.order ⟨0,h⟩)).val = 0 := by
  obtain ⟨x,hx,_⟩ := B.covers 0
  let i := B.order.symm x
  have he : B.order i = x := B.order.apply_symm_apply x
  by_cases hi : i.val = 0
  · have hh : (⟨0,h⟩ : Fin P.branchCount) = i := Fin.ext hi.symm
    rw [hh,he]
    exact Nat.eq_zero_of_le_zero hx
  · have hh : (⟨0,h⟩ : Fin P.branchCount) < i := by
      change 0 < i.val
      omega
    have hs := B.strictly_increasing hh
    rw [he] at hs
    change (B.lo x).val ≤ 0 at hx
    omega

theorem last_ends_full {h : 0 < P.branchCount} :
    (B.hi (B.order ⟨P.branchCount-1,by omega⟩)).val = Q.length := by
  let l : Fin P.branchCount := ⟨P.branchCount-1,by omega⟩
  obtain ⟨x,_,hx⟩ := B.covers (Fin.last Q.length)
  let i := B.order.symm x
  have he : B.order i = x := B.order.apply_symm_apply x
  change Q.length ≤ (B.hi x).val at hx
  have hxb := (B.hi x).isLt
  by_cases hi : i = l
  · have hl : B.order l = x := hi ▸ he
    change (B.hi (B.order l)).val = Q.length
    rw [hl]
    omega
  · have hh : i < l := by
      have hin := i.isLt
      have hiv : i.val ≠ l.val := fun h => hi (Fin.ext h)
      change i.val < P.branchCount-1
      change i.val ≠ P.branchCount-1 at hiv
      omega
    have hs := B.strictly_separated hh
    rw [he] at hs
    have := (B.lo (B.order l)).isLt
    omega

theorem consecutive_bounds (i : Fin P.branchCount) (hn : i.val+1 < P.branchCount) :
    (B.hi (B.order i)).val + 1 = (B.lo (B.order ⟨i.val+1,hn⟩)).val := by
  let j : Fin P.branchCount := ⟨i.val+1,hn⟩
  have hlt : i < j := by change i.val < i.val+1; omega
  have hs := B.strictly_separated hlt
  have hbound := (B.lo (B.order j)).isLt
  let k : Fin (Q.length+1) := ⟨(B.hi (B.order i)).val+1,by omega⟩
  obtain ⟨x,hx₀,hx₁⟩ := B.covers k
  let u := B.order.symm x
  have hu : B.order u = x := B.order.apply_symm_apply x
  change (B.lo x).val ≤ (B.hi (B.order i)).val+1 at hx₀
  change (B.hi (B.order i)).val+1 ≤ (B.hi x).val at hx₁
  have hiu : i < u := by
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have hh := B.strictly_separated h
      rw [hu] at hh
      have hn := B.nonempty (B.order i)
      omega
    · have he : B.order i = x := h ▸ hu
      rw [he] at hx₁
      omega
  have hju : j ≤ u := by change i.val+1 ≤ u.val; exact hiu
  have hcomp : (B.lo (B.order j)).val ≤ (B.lo x).val := by
    rcases lt_or_eq_of_le hju with h | h
    · exact (B.strictly_increasing h).le.trans_eq (congrArg (fun y => (B.lo y).val) hu)
    · exact (congrArg (fun y => (B.lo (B.order y)).val) h).le.trans_eq
        (congrArg (fun y => (B.lo y).val) hu)
  change (B.hi (B.order i)).val + 1 = (B.lo (B.order j)).val
  omega

#print axioms linearBranchLayout_exists
#print axioms consecutive_bounds
end LinearBranchLayout
end Q23.Repair.Normalization

namespace Q23.Repair.Normalization
open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
variable {C : NestedJordanCycles D r} {S : GraphCycle G}
variable {P : PhysicalPiecePartition C S}

private theorem path_edge_inj (Q : GraphPath G) : Function.Injective Q.edge := by
  intro i j h
  have hi := Q.incidence i
  have hj := Q.incidence j
  rw [←h] at hj
  rcases hi with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hj with ⟨c,d⟩ | ⟨c,d⟩
  · apply Fin.ext
    have hh := congrArg (fun t : Fin (Q.length+1) => t.val) (Q.vertex_injective (a.symm.trans c))
    simp only [Fin.val_castSucc,Fin.val_succ] at hh
    omega
  · have h₁ := congrArg Fin.val (Q.vertex_injective (a.symm.trans c))
    have h₂ := congrArg Fin.val (Q.vertex_injective (b.symm.trans d))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have h₁ := congrArg Fin.val (Q.vertex_injective (a.symm.trans c))
    have h₂ := congrArg Fin.val (Q.vertex_injective (b.symm.trans d))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · apply Fin.ext
    have hh := congrArg (fun t : Fin (Q.length+1) => t.val) (Q.vertex_injective (a.symm.trans c))
    simp only [Fin.val_castSucc,Fin.val_succ] at hh
    omega

namespace LinearBranchLayout
variable {e : G.Edge} {Z : SpanningCut S e} (B : LinearBranchLayout P Z.path)
variable (hn : 2 ≤ P.branchCount)

private noncomputable def seamIndex (i : Fin P.branchCount) (h : i.val+1 < P.branchCount) : Fin Z.path.length :=
  ⟨(B.hi (B.order i)).val,by
    have he := B.consecutive_bounds i h
    have hb := (B.lo (B.order ⟨i.val+1,h⟩)).isLt
    omega⟩

private noncomputable def originalSeam (i : Fin P.branchCount) : G.Edge :=
  if h : i.val+1 < P.branchCount then Z.path.edge (B.seamIndex i h) else e

private theorem order_hi_inj : Function.Injective (fun i : Fin P.branchCount => (B.hi (B.order i)).val) := by
  intro i j h
  change (B.hi (B.order i)).val = (B.hi (B.order j)).val at h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have hsep := B.strictly_separated hij
    have hn := B.nonempty (B.order j)
    omega
  · have hsep := B.strictly_separated hji
    have hn := B.nonempty (B.order i)
    omega

private theorem originalSeam_injective : Function.Injective B.originalSeam := by
  intro i j he
  unfold originalSeam at he
  by_cases hi : i.val+1 < P.branchCount <;> by_cases hj : j.val+1 < P.branchCount
  · rw [dif_pos hi,dif_pos hj] at he
    exact B.order_hi_inj (congrArg (fun t : Fin Z.path.length => t.val) (path_edge_inj Z.path he))
  · rw [dif_pos hi,dif_neg hj] at he
    have hE : e ∈ Z.path.edgeSet := ⟨_,he⟩
    rw [Z.edges] at hE
    exact (hE.2 rfl).elim
  · rw [dif_neg hi,dif_pos hj] at he
    have hE : e ∈ Z.path.edgeSet := ⟨_,he.symm⟩
    rw [Z.edges] at hE
    exact (hE.2 rfl).elim
  · apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega

private theorem boundaryEdge_positive (i : Fin P.branchCount) (h : i.val+1 < P.branchCount) :
    Z.path.edge (B.seamIndex i h) ∉ circleEdges C := by
  let k := B.seamIndex i h
  let x := B.order i
  have hE₀ : Z.path.edge k ∈ Z.path.edgeSet := ⟨k,rfl⟩
  rw [Z.edges] at hE₀
  have heS := hE₀.1
  have hL : Z.path.vertex k.castSucc ∈ (P.branch x).vertexSet := by
    rw [B.vertices]
    exact ⟨k.castSucc,rfl,B.nonempty x,le_rfl⟩
  intro hz
  have htouch :
      G.src (Z.path.edge k) ∈ (P.branch x).vertexSet ∨
      G.dst (Z.path.edge k) ∈ (P.branch x).vertexSet := by
    rcases Z.path.incidence k with ⟨h₁,_⟩ | ⟨_,h₂⟩
    · exact Or.inl (h₁.symm ▸ hL)
    · exact Or.inr (h₂.symm ▸ hL)
  have hE := P.quotientModel.contact_maximal x (Z.path.edge k) heS hz htouch
  change Z.path.edge k ∈ (P.branch x).edgeSet at hE
  rw [B.edges] at hE
  obtain ⟨j,hjk,_,hj⟩ := hE
  have he := path_edge_inj Z.path hjk
  subst j
  exact (lt_irrefl (B.hi x).val) hj

include hn in
private theorem originalSeam_exact (heS : e ∈ S.edgeSet) (heC : e ∉ circleEdges C) :
    Set.range B.originalSeam = S.edgeSet \ circleEdges C := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i.val+1 < P.branchCount
    · rw [originalSeam,dif_pos h]
      have hf : Z.path.edge (B.seamIndex i h) ∈ Z.path.edgeSet := ⟨_,rfl⟩
      rw [Z.edges] at hf
      exact ⟨hf.1,B.boundaryEdge_positive i h⟩
    · rw [originalSeam,dif_neg h]
      exact ⟨heS,heC⟩
  · intro hf
    by_cases heq : f = e
    · let l : Fin P.branchCount := ⟨P.branchCount-1,by omega⟩
      refine ⟨l,?_⟩
      rw [originalSeam,dif_neg (by change ¬ P.branchCount-1+1<P.branchCount; omega),heq]
    · have hf' : f ∈ Z.path.edgeSet := by
        rw [Z.edges]
        exact ⟨hf.1,heq⟩
      obtain ⟨k,rfl⟩ := hf'
      obtain ⟨x,hx₀,hx₁⟩ := B.covers k.castSucc
      have hhi : k.val = (B.hi x).val := by
        by_contra heq
        have hin : Z.path.edge k ∈ (P.branch x).edgeSet := by
          rw [B.edges]
          refine ⟨k,rfl,hx₀,?_⟩
          change k.val ≤ (B.hi x).val at hx₁
          omega
        exact hf.2 (P.branch_zero x hin).2
      let i := B.order.symm x
      have hi : B.order i = x := B.order.apply_symm_apply x
      have hnext : i.val+1 < P.branchCount := by
        by_contra! hn'
        have hil := i.isLt
        have hiL : i = (⟨P.branchCount-1,by omega⟩ : Fin P.branchCount) :=
          Fin.ext (by change i.val = P.branchCount-1; omega)
        have hh := B.last_ends_full (h := by omega)
        have hh' : (B.hi (B.order i)).val = Z.path.length := hiL.symm ▸ hh
        rw [hi] at hh'
        have hk := k.isLt
        omega
      refine ⟨i,?_⟩
      rw [originalSeam,dif_pos hnext]
      apply congrArg Z.path.edge
      apply Fin.ext
      change (B.hi (B.order i)).val = k.val
      rw [hi,hhi]

include hn in
private theorem originalSeam_touches (i : Fin P.branchCount) :
    let j := cycleNext P.branchCount (by omega) i
    ((G.src (B.originalSeam i) ∈ (P.branch (B.order i)).vertexSet ∧
      G.dst (B.originalSeam i) ∈ (P.branch (B.order j)).vertexSet) ∨
     (G.src (B.originalSeam i) ∈ (P.branch (B.order j)).vertexSet ∧
      G.dst (B.originalSeam i) ∈ (P.branch (B.order i)).vertexSet)) := by
  dsimp only
  by_cases h : i.val+1 < P.branchCount
  · have he : cycleNext P.branchCount (by omega) i = ⟨i.val+1,h⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt h
    rw [he,originalSeam,dif_pos h]
    let k := B.seamIndex i h
    let x := B.order i
    let y := B.order (⟨i.val+1,h⟩ : Fin P.branchCount)
    have hL : Z.path.vertex k.castSucc ∈ (P.branch x).vertexSet := by
      rw [B.vertices]
      exact ⟨k.castSucc,rfl,B.nonempty x,le_rfl⟩
    have hR : Z.path.vertex k.succ ∈ (P.branch y).vertexSet := by
      rw [B.vertices]
      have he := B.consecutive_bounds i h
      change k.succ.val = (B.lo y).val at he
      exact ⟨k.succ,rfl,he.ge,he.symm ▸ B.nonempty y⟩
    rcases Z.path.incidence k with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁.symm ▸ hL,h₂.symm ▸ hR⟩
    · exact Or.inr ⟨h₁.symm ▸ hR,h₂.symm ▸ hL⟩
  · have hi := i.isLt
    have hil : i.val+1=P.branchCount := by omega
    let j : Fin P.branchCount := ⟨0,by omega⟩
    have he : cycleNext P.branchCount (by omega) i = j := by
      apply Fin.ext
      change (i.val+1)%P.branchCount = 0
      rw [hil,Nat.mod_self]
    rw [he,originalSeam,dif_neg h]
    have hL : Z.path.finish ∈ (P.branch (B.order i)).vertexSet := by
      have hiL : i = (⟨P.branchCount-1,by omega⟩ : Fin P.branchCount) := Fin.ext (by change i.val = P.branchCount-1; omega)
      have hh := B.last_ends_full (h := by omega)
      have hh' : (B.hi (B.order i)).val = Z.path.length := hiL.symm ▸ hh
      rw [B.vertices]
      refine ⟨Fin.last Z.path.length,rfl,?_,?_⟩
      · change (B.lo (B.order i)).val ≤ Z.path.length
        exact (B.nonempty _).trans hh'.le
      · exact hh'.ge
    have hR : Z.path.start ∈ (P.branch (B.order j)).vertexSet := by
      rw [B.vertices]
      have hj := B.first_starts_zero (h := by omega)
      exact ⟨0,rfl,hj.le,Nat.zero_le _⟩
    rcases Z.seam with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁.symm ▸ hL,h₂.symm ▸ hR⟩
    · exact Or.inr ⟨h₁.symm ▸ hR,h₂.symm ▸ hL⟩

/-- Close the ordered physical branch sequence with the one original cut
edge, preserving each seam as an actual positive original edge. -/
noncomputable def toSpanningSeams (heS : e ∈ S.edgeSet) (heC : e ∉ circleEdges C) :
    SpanningSeams P where
  length := P.branchCount
  long := hn
  vertex := B.order
  seam := B.originalSeam
  seam_injective := B.originalSeam_injective
  seam_exact := B.originalSeam_exact hn heS heC
  seam_touches := B.originalSeam_touches hn
end LinearBranchLayout

/-- Exact quotient order of the original spanning cycle, from its physical
branch-and-route partition and the unchanged zero-cost reduction inputs. -/
theorem spanning_seams_of_reduction_inputs (T : Set G.Vertex) (v : G.Vertex)
    (hT : T.Nonempty)
    (hTout : ∀ t ∈ T, D.drawing.vertexPoint t ∉ D.disk.closedDisk)
    (hr : 0 < r)
    (hvinside : ∀ i : Fin r, i.val = 0 → D.drawing.vertexPoint v ∈ (C.circle i).disk.openDisk)
    (hS : CheapestTerminalCycle C T S) (hvS : v ∈ S.vertexSet) :
    Nonempty (SpanningSeams P) := by
  obtain ⟨x,y,hne,_,_⟩ := P.two_circle_branches_of_reduction_inputs hT hTout hr hvinside hS hvS
    ⟨0,hr⟩
  have hn : 2 ≤ P.branchCount := by
    have hx : x.val < P.branchCount := x.isLt
    have hy : y.val < P.branchCount := y.isLt
    have he : x.val ≠ y.val := fun h => hne (Fin.ext h)
    omega
  obtain ⟨t,ht⟩ := hT
  obtain ⟨b,hb⟩ := hS.1 ht
  have he : S.edge b ∉ circleEdges C := by
    intro he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    obtain ⟨j,hj⟩ := hi
    have hv : S.vertex b ∈ (C.circle i).cycle.vertexSet := by
      have h := (C.circle i).cycle.incidence j
      rw [hj] at h
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        rcases S.incidence b with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
      · exact ⟨j,h₁.symm.trans h₃⟩
      · exact ⟨_,h₂.symm.trans h₄⟩
      · exact ⟨_,h₁.symm.trans h₃⟩
      · exact ⟨j,h₂.symm.trans h₄⟩
    have hbd := ((C.circle i).mem_boundary_iff_vertex _).mpr hv
    rw [(C.circle i).disk.boundary_eq_closed_sdiff_open] at hbd
    exact hTout t ht (hb ▸ C.disks_in_disk i hbd.1)
  obtain ⟨Z⟩ := spanningCut_exists S b
  obtain ⟨B⟩ := linearBranchLayout_exists P Z he
  exact ⟨B.toSpanningSeams hn ⟨b,rfl⟩ he⟩

#print axioms LinearBranchLayout.toSpanningSeams
#print axioms spanning_seams_of_reduction_inputs
end Q23.Repair.Normalization
