import RepairDryWellPreparationPendantSplice
import RepairPathIndexInterval

open Set
namespace Q23.Repair
namespace PendantGraphInput

variable {G : FiniteMultigraph} {S : GraphCycle G} {M : Set G.Edge}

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
structure LinearBranchLayout (P : ClosedEdgeBranchPartition M S) (Q : GraphPath G) where
  lo : Fin P.count → Fin (Q.length+1)
  hi : Fin P.count → Fin (Q.length+1)
  orient : ∀ x, ((P.branch x).start = Q.vertex (lo x) ∧ (P.branch x).finish = Q.vertex (hi x)) ∨
    ((P.branch x).finish = Q.vertex (lo x) ∧ (P.branch x).start = Q.vertex (hi x))
  nonempty : ∀ x, (lo x).val ≤ (hi x).val
  vertices : ∀ x, (P.branch x).vertexSet =
    {v | ∃ i : Fin (Q.length+1), v = Q.vertex i ∧ (lo x).val ≤ i.val ∧ i.val ≤ (hi x).val}
  edges : ∀ x, (P.branch x).edgeSet =
    {e | ∃ i : Fin Q.length, e = Q.edge i ∧ (lo x).val ≤ i.val ∧ i.val < (hi x).val}
  covers : ∀ i : Fin (Q.length+1), ∃ x, (lo x).val ≤ i.val ∧ i.val ≤ (hi x).val

private theorem linearBranchLayout_exists (P : ClosedEdgeBranchPartition M S) {e : G.Edge} (Z : SpanningCut S e)
    (he : e ∉ M) : Nonempty (LinearBranchLayout P Z.path) := by
  have hbV (x : Fin P.count) : (P.branch x).vertexSet ⊆ Z.path.vertexSet :=
    Z.vertices.symm ▸ P.vertices_on_cycle x
  have hbE (x : Fin P.count) : (P.branch x).edgeSet ⊆ Z.path.edgeSet := by
    rw [Z.edges]
    intro f hf
    refine ⟨(P.edges_on_cycle x hf).1,?_⟩
    intro heq
    exact he ((Set.mem_singleton_iff.mp heq) ▸ (P.edges_on_cycle x hf).2)
  choose a b ha hb hV hE using fun x : Fin P.count =>
    graphPath_subpath_index_interval (P.branch x) Z.path (hbV x) (hbE x)
  let lo (x : Fin P.count) : Fin (Z.path.length+1) :=
    ⟨min (a x).val (b x).val,by have := (a x).isLt; omega⟩
  let hi (x : Fin P.count) : Fin (Z.path.length+1) :=
    ⟨max (a x).val (b x).val,by have := (a x).isLt; have := (b x).isLt; omega⟩
  have hlo (x : Fin P.count) : (lo x).val = min (a x).val (b x).val := rfl
  have hhi (x : Fin P.count) : (hi x).val = max (a x).val (b x).val := rfl
  refine ⟨⟨lo,hi,?_,?_,?_,?_,?_⟩⟩
  · intro x
    by_cases h : (a x).val ≤ (b x).val
    · exact Or.inl ⟨(ha x).symm.trans (congrArg Z.path.vertex
        (Fin.ext ((min_eq_left h).symm))), (hb x).symm.trans (congrArg Z.path.vertex
        (Fin.ext ((max_eq_right h).symm)))⟩
    · have h' : (b x).val ≤ (a x).val := by omega
      exact Or.inr ⟨(hb x).symm.trans (congrArg Z.path.vertex
        (Fin.ext ((min_eq_right h').symm))), (ha x).symm.trans (congrArg Z.path.vertex
        (Fin.ext ((max_eq_left h').symm)))⟩
  · intro x
    rw [hlo,hhi]
    exact (min_le_left _ _).trans (le_max_left _ _)
  · intro x
    simpa only [hlo,hhi] using hV x
  · intro x
    simpa only [hlo,hhi] using hE x
  · intro i
    have hx : Z.path.vertex i ∈ S.vertexSet := Z.vertices ▸ ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := P.cover_vertices _ hx
    rw [hV x] at hx
    obtain ⟨j,he,hj₀,hj₁⟩ := hx
    have heq := Z.path.vertex_injective he
    subst j
    exact ⟨x,hlo x ▸ hj₀,hhi x ▸ hj₁⟩

namespace LinearBranchLayout
variable {P : ClosedEdgeBranchPartition M S} {Q : GraphPath G} (B : LinearBranchLayout P Q)

theorem disjoint (x y : Fin P.count) (h : x ≠ y) (i : Fin (Q.length+1))
    (hx : (B.lo x).val ≤ i.val ∧ i.val ≤ (B.hi x).val) :
    ¬ ((B.lo y).val ≤ i.val ∧ i.val ≤ (B.hi y).val) := by
  intro hy
  have hx' : Q.vertex i ∈ (P.branch x).vertexSet := by rw [B.vertices]; exact ⟨i,rfl,hx⟩
  have hy' : Q.vertex i ∈ (P.branch y).vertexSet := by rw [B.vertices]; exact ⟨i,rfl,hy⟩
  exact Set.disjoint_left.mp (P.vertex_disjoint x y h) hx' hy' 

theorem lo_injective : Function.Injective B.lo := by
  intro x y h
  by_contra hn
  exact B.disjoint x y hn (B.lo x) ⟨le_rfl,B.nonempty x⟩ (h.symm ▸ ⟨le_rfl,B.nonempty y⟩)

theorem hi_lt_of_lo_lt (x y : Fin P.count)
    (h : (B.lo x).val < (B.lo y).val) : (B.hi x).val < (B.lo y).val := by
  by_contra! hh
  have hne : x ≠ y := fun he => (lt_irrefl _ (he ▸ h))
  exact B.disjoint x y hne (B.lo y) ⟨h.le,hh⟩ ⟨le_rfl,B.nonempty y⟩

private noncomputable def starts : Finset (Fin (Q.length+1)) :=
  (Finset.univ : Finset (Fin P.count)).map ⟨B.lo,B.lo_injective⟩

private theorem starts_card : B.starts.card = P.count := by
  classical
  simp [starts]

private noncomputable def startIso : Fin P.count ≃o B.starts :=
  Finset.orderIsoOfFin B.starts B.starts_card

private noncomputable def branchIso : Fin P.count ≃ B.starts := by
  exact
    Equiv.ofBijective (fun x => ⟨B.lo x,by
      unfold starts
      exact Finset.mem_map.mpr ⟨x,Finset.mem_univ (x : Fin P.count),rfl⟩⟩)
    ⟨fun _ _ h => B.lo_injective (congrArg Subtype.val h),by
      rintro ⟨i,hi⟩
      unfold starts at hi
      obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hi
      exact ⟨x,Subtype.ext hx⟩⟩

noncomputable def order : Fin P.count ≃ Fin P.count :=
  B.startIso.toEquiv.trans B.branchIso.symm

private theorem ordered_lo_eq (i : Fin P.count) :
    B.lo (B.order i) = (B.startIso i).val := by
  have h := congrArg Subtype.val (B.branchIso.apply_symm_apply (B.startIso i))
  exact h

theorem strictly_increasing {i j : Fin P.count} (h : i < j) :
    (B.lo (B.order i)).val < (B.lo (B.order j)).val := by
  rw [B.ordered_lo_eq,B.ordered_lo_eq]
  exact B.startIso.strictMono h

theorem strictly_separated {i j : Fin P.count} (h : i < j) :
    (B.hi (B.order i)).val < (B.lo (B.order j)).val :=
  B.hi_lt_of_lo_lt _ _ (B.strictly_increasing h)

theorem first_starts_zero {h : 0 < P.count} :
    (B.lo (B.order ⟨0,h⟩)).val = 0 := by
  obtain ⟨x,hx,_⟩ := B.covers 0
  let i := B.order.symm x
  have he : B.order i = x := B.order.apply_symm_apply x
  by_cases hi : i.val = 0
  · have hh : (⟨0,h⟩ : Fin P.count) = i := Fin.ext hi.symm
    rw [hh,he]
    exact Nat.eq_zero_of_le_zero hx
  · have hh : (⟨0,h⟩ : Fin P.count) < i := by
      change 0 < i.val
      omega
    have hs := B.strictly_increasing hh
    rw [he] at hs
    change (B.lo x).val ≤ 0 at hx
    omega

theorem last_ends_full {h : 0 < P.count} :
    (B.hi (B.order ⟨P.count-1,by omega⟩)).val = Q.length := by
  let l : Fin P.count := ⟨P.count-1,by omega⟩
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
      change i.val < P.count-1
      change i.val ≠ P.count-1 at hiv
      omega
    have hs := B.strictly_separated hh
    rw [he] at hs
    have := (B.lo (B.order l)).isLt
    omega

theorem consecutive_bounds (i : Fin P.count) (hn : i.val+1 < P.count) :
    (B.hi (B.order i)).val + 1 = (B.lo (B.order ⟨i.val+1,hn⟩)).val := by
  let j : Fin P.count := ⟨i.val+1,hn⟩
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
variable {P : ClosedEdgeBranchPartition M S} {e : G.Edge} {Z : SpanningCut S e} (B : LinearBranchLayout P Z.path)
variable (hn : 0 < P.count)

private noncomputable def seamIndex (i : Fin P.count) (h : i.val+1 < P.count) : Fin Z.path.length :=
  ⟨(B.hi (B.order i)).val,by
    have he := B.consecutive_bounds i h
    have hb := (B.lo (B.order ⟨i.val+1,h⟩)).isLt
    omega⟩

private noncomputable def originalSeam (i : Fin P.count) : G.Edge :=
  if h : i.val+1 < P.count then Z.path.edge (B.seamIndex i h) else e

private theorem order_hi_inj : Function.Injective (fun i : Fin P.count => (B.hi (B.order i)).val) := by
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
  by_cases hi : i.val+1 < P.count <;> by_cases hj : j.val+1 < P.count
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

private theorem boundaryEdge_positive (i : Fin P.count) (h : i.val+1 < P.count) :
    Z.path.edge (B.seamIndex i h) ∉ M := by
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
  obtain ⟨y,hy⟩ := P.cover_edges _ ⟨heS,hz⟩
  have hends : G.src (Z.path.edge k) ∈ (P.branch y).vertexSet ∧
      G.dst (Z.path.edge k) ∈ (P.branch y).vertexSet := by
    obtain ⟨i,hi⟩ := hy
    rw [← hi]
    rcases (P.branch y).incidence i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
    · exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩⟩
  have hxy : x = y := by
    by_contra hne
    rcases htouch with h|h
    · exact disjoint_left.mp (P.vertex_disjoint x y hne) h hends.1
    · exact disjoint_left.mp (P.vertex_disjoint x y hne) h hends.2
  have hE := hxy.symm ▸ hy
  rw [B.edges] at hE
  obtain ⟨j,hjk,_,hj⟩ := hE
  have he := path_edge_inj Z.path hjk
  subst j
  exact (lt_irrefl (B.hi x).val) hj

include hn in
private theorem originalSeam_exact (heS : e ∈ S.edgeSet) (heC : e ∉ M) :
    Set.range B.originalSeam = S.edgeSet \ M := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i.val+1 < P.count
    · rw [originalSeam,dif_pos h]
      have hf : Z.path.edge (B.seamIndex i h) ∈ Z.path.edgeSet := ⟨_,rfl⟩
      rw [Z.edges] at hf
      exact ⟨hf.1,B.boundaryEdge_positive i h⟩
    · rw [originalSeam,dif_neg h]
      exact ⟨heS,heC⟩
  · intro hf
    by_cases heq : f = e
    · let l : Fin P.count := ⟨P.count-1,by omega⟩
      refine ⟨l,?_⟩
      rw [originalSeam,dif_neg (by change ¬ P.count-1+1<P.count; omega),heq]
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
        exact hf.2 (P.edges_on_cycle x hin).2
      let i := B.order.symm x
      have hi : B.order i = x := B.order.apply_symm_apply x
      have hnext : i.val+1 < P.count := by
        by_contra! hn'
        have hil := i.isLt
        have hiL : i = (⟨P.count-1,by omega⟩ : Fin P.count) :=
          Fin.ext (by change i.val = P.count-1; omega)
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
private theorem originalSeam_incident (i : Fin P.count) :
    let j := cycleNext P.count hn i
    G.Incident (B.originalSeam i)
      (Z.path.vertex (B.hi (B.order i))) (Z.path.vertex (B.lo (B.order j))) := by
  dsimp only
  by_cases h : i.val+1 < P.count
  · have he : cycleNext P.count hn i = ⟨i.val+1,h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    rw [he,originalSeam,dif_pos h]
    let k := B.seamIndex i h
    have hL : k.castSucc = B.hi (B.order i) := Fin.ext rfl
    have hR : k.succ = B.lo (B.order ⟨i.val+1,h⟩) := Fin.ext (B.consecutive_bounds i h)
    rw [← hL,← hR]
    exact Z.path.incidence k
  · have hi := i.isLt
    have hil : i.val+1 = P.count := by omega
    let j : Fin P.count := ⟨0,hn⟩
    have he : cycleNext P.count hn i = j := by
      apply Fin.ext
      change (i.val+1)%P.count = 0
      rw [hil,Nat.mod_self]
    rw [he,originalSeam,dif_neg h]
    have hL : B.hi (B.order i) = Fin.last Z.path.length := by
      have hiL : i = (⟨P.count-1,by omega⟩ : Fin P.count) := Fin.ext (by change i.val = P.count-1; omega)
      rw [hiL]
      exact Fin.ext (B.last_ends_full (h := hn))
    have hR : B.lo (B.order j) = 0 := Fin.ext (B.first_starts_zero (h := hn))
    rw [hL,hR]
    exact Z.seam

end LinearBranchLayout

/-- The cyclic order of the *actual* maximal old selected runs, including
all omitted physical cycle edges and matching both endpoints of each run.
Orientation is explicit and may reverse its given path indexing. -/
structure SpliceOrder (P : ClosedEdgeBranchPartition M S) where
  geTwo : 2 ≤ P.count
  order : Fin P.count ≃ Fin P.count
  start : Fin P.count → G.Vertex
  finish : Fin P.count → G.Vertex
  orient : ∀ i,
    ((P.branch (order i)).start = start i ∧ (P.branch (order i)).finish = finish i) ∨
    ((P.branch (order i)).finish = start i ∧ (P.branch (order i)).start = finish i)
  seam : Fin P.count → G.Edge
  seam_injective : Function.Injective seam
  exact_seams : range seam = S.edgeSet \ M
  seam_incident : ∀ i, G.Incident (seam i) (finish i)
    (start (cycleNext P.count (by omega) i))

theorem exists_spliceOrder (P : ClosedEdgeBranchPartition M S)
    (hmany : ∃ e ∈ S.edgeSet \ M, ∃ f ∈ S.edgeSet \ M, e ≠ f) :
    Nonempty (SpliceOrder P) := by
  obtain ⟨e,he,f,hf,hef⟩ := hmany
  obtain ⟨b,rfl⟩ := he.1
  obtain ⟨Z⟩ := spanningCut_exists S b
  obtain ⟨B⟩ := linearBranchLayout_exists P Z he.2
  obtain ⟨x,_⟩ := B.covers 0
  have hpos : 0 < P.count := x.pos
  have hcover := B.originalSeam_exact hpos he.1 he.2
  have hcount : 2 ≤ P.count := by
    obtain ⟨i,hi⟩ := hcover.symm ▸ he
    obtain ⟨j,hj⟩ := hcover.symm ▸ hf
    have hne : i ≠ j := fun h => hef (hi.symm.trans (h ▸ hj))
    by_contra! hn
    apply hne
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  exact ⟨⟨hcount,B.order,(fun i => Z.path.vertex (B.lo (B.order i))),
    (fun i => Z.path.vertex (B.hi (B.order i))), (fun i => B.orient (B.order i)),
    B.originalSeam,B.originalSeam_injective,hcover,B.originalSeam_incident hpos⟩⟩

#print axioms exists_spliceOrder
end PendantGraphInput
end Q23.Repair
