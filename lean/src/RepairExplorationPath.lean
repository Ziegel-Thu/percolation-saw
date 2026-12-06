import RepairExplorationData

namespace Q23.RepairPercolation.Exploration

/-- A nearest-neighbour step expands a closed origin box by at most one. -/
private theorem adjacent_box_succ (x y : Vertex) (N : ℕ)
    (hx : x ∈ box (0, 0) (N : ℝ)) (hxy : latticeAdj x y) :
    y ∈ box (0, 0) ((N + 1 : ℕ) : ℝ) := by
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
  simp only [box, Set.mem_setOf_eq, Prod.fst, Prod.snd, Int.cast_zero] at hx ⊢
  constructor
  · have ht := abs_sub_le (y.1 : ℝ) (x.1 : ℝ) (0 : ℝ)
    have hd : |(y.1 : ℝ) - (x.1 : ℝ)| ≤ 1 := by simpa only [abs_sub_comm] using hr1
    push_cast
    linarith
  · have ht := abs_sub_le (y.2 : ℝ) (x.2 : ℝ) (0 : ℝ)
    have hd : |(y.2 : ℝ) - (x.2 : ℝ)| ≤ 1 := by simpa only [abs_sub_comm] using hr2
    push_cast
    linarith

/-- A deterministic scale with slack for all boundary outer endpoints. -/
theorem scale_exists (S : Finset Vertex) : ∃ L : ℕ, ScaleFits S L := by
  classical
  let N : ℕ := S.sup (fun v => Int.natAbs v.1 + Int.natAbs v.2)
  have hbox : ∀ v ∈ S, v ∈ box (0, 0) (N : ℝ) := by
    intro v hv
    have hbound : Int.natAbs v.1 + Int.natAbs v.2 ≤ N := by
      dsimp [N]
      exact Finset.le_sup (f := fun v : Vertex => Int.natAbs v.1 + Int.natAbs v.2) hv
    have h1 : Int.natAbs v.1 ≤ N := by omega
    have h2 : Int.natAbs v.2 ≤ N := by omega
    have hz1 : |v.1| ≤ (N : ℤ) := by
      have h : (Int.natAbs v.1 : ℤ) ≤ N := by exact_mod_cast h1
      simpa only [Int.natCast_natAbs] using h
    have hz2 : |v.2| ≤ (N : ℤ) := by
      have h : (Int.natAbs v.2 : ℤ) ≤ N := by exact_mod_cast h2
      simpa only [Int.natCast_natAbs] using h
    have hr1 : |(v.1 : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hz1
    have hr2 : |(v.2 : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hz2
    simpa [box] using And.intro hr1 hr2
  refine ⟨N + 1, ?_, ?_, ?_⟩
  · omega
  · intro v hv
    simpa using hbox v hv
  · intro xy hxy
    have hb := finiteSetBoundary_mem S xy hxy
    exact adjacent_box_succ xy.1 xy.2 N (hbox xy.1 hb.1) hb.2.2

/-- A literal suffix; indices and edges remain those of the original SAW.
    Adapted from SoftSplit.splitSuffix and RepairEndpointOO.endpoint_saw_suffix,
    without importing either module. -/
private def pathSuffix {v : Vertex} {n : ℕ} (γ : SAW v n)
    (a : Fin (n + 1)) : SAW (γ.vertices a) (n - a.val) where
  vertices j := γ.vertices ⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
  start := by congr 1
  adjacent := by
    intro j
    have h := γ.adjacent ⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
    exact h
  injective := by
    intro i j h
    have hv := congrArg Fin.val (γ.injective h)
    apply Fin.ext
    simp only at hv
    omega

private theorem pathSuffix_edges_subset {v : Vertex} {n : ℕ} (γ : SAW v n)
    (a : Fin (n + 1)) : walkEdges (pathSuffix γ a) ⊆ walkEdges γ := by
  classical
  intro e he
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
  apply Finset.mem_image.mpr
  refine ⟨⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩,
    Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  rfl

private theorem pathSuffix_last {v : Vertex} {n : ℕ} (γ : SAW v n)
    (a : Fin (n + 1)) :
    (pathSuffix γ a).vertices (Fin.last (n - a.val)) = γ.vertices (Fin.last n) := by
  change γ.vertices ⟨a.val + (n - a.val), by have := a.isLt; omega⟩ =
    γ.vertices (Fin.last n)
  congr 1
  apply Fin.ext
  simp only [Fin.val_mk, Fin.val_last]
  have := a.isLt
  omega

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

/-- Last visit of a finite sequence, given a start in C and an end outside C. -/
private theorem last_visit_index {v : Vertex} {n : ℕ} (γ : SAW v n)
    (C : Finset Vertex) (hstart : γ.vertices 0 ∈ C)
    (hend : γ.vertices (Fin.last n) ∉ C) :
    ∃ i : Fin n, γ.vertices i.castSucc ∈ C ∧
      ∀ j : Fin (n + 1), i.val < j.val → γ.vertices j ∉ C := by
  classical
  let A : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => γ.vertices j ∈ C)
  have hA : A.Nonempty := ⟨0, by simp [A, hstart]⟩
  let t := A.max' hA
  have ht : γ.vertices t ∈ C := (Finset.mem_filter.mp (Finset.max'_mem A hA)).2
  have htn : t.val < n := by
    have hle : t.val ≤ n := Nat.le_of_lt_succ t.isLt
    by_contra h
    have heq : t = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    exact hend (heq ▸ ht)
  let i : Fin n := ⟨t.val, htn⟩
  have hit : i.castSucc = t := Fin.ext rfl
  refine ⟨i, hit ▸ ht, ?_⟩
  intro j hij hjC
  have hjA : j ∈ A := by simp [A, hjC]
  have hle := Finset.le_max' A j hjA
  change j.val ≤ t.val at hle
  change t.val < j.val at hij
  omega

private theorem transfer_outside (y z : Vertex) (L r : ℕ)
    (hy : y ∈ box (0, 0) (L : ℝ))
    (hz : z ∉ box (0, 0) ((r + L : ℕ) : ℝ)) : z ∉ box y (r : ℝ) := by
  intro hzy
  apply hz
  simp only [box, Set.mem_setOf_eq, Prod.fst, Prod.snd, Int.cast_zero] at hy ⊢
  constructor
  · have ht := abs_sub_le (z.1 : ℝ) (y.1 : ℝ) (0 : ℝ)
    have ha : |(z.1 : ℝ) - (y.1 : ℝ)| ≤ (r : ℝ) := hzy.1
    have hb : |(y.1 : ℝ) - 0| ≤ (L : ℝ) := hy.1
    push_cast
    linarith
  · have ht := abs_sub_le (z.2 : ℝ) (y.2 : ℝ) (0 : ℝ)
    have ha : |(z.2 : ℝ) - (y.2 : ℝ)| ≤ (r : ℝ) := hzy.2
    have hb : |(y.2 : ℝ) - 0| ≤ (L : ℝ) := hy.2
    push_cast
    linarith

/-- Use the LAST visit to C, obtaining an actual open suffix all of whose
vertices avoid C. Its inner endpoint is S-connected by cluster membership,
not by assuming the original prefix remained in S. -/
theorem last_cluster_exit_cover : LastExitCover := by
  classical
  intro S L r hroot hscale ω hω
  obtain ⟨n, γ, hγ, hfar⟩ := hω
  let C : Finset Vertex := restrictedCluster ω S
  have hCS : C ⊆ S := Finset.filter_subset _ _
  have hrootC : (0, 0) ∈ C := by
    apply Finset.mem_filter.mpr
    exact ⟨hroot, hroot, hroot, Relation.ReflTransGen.refl⟩
  have hendS : γ.vertices (Fin.last n) ∉ S := by
    intro he
    have hb := hscale.2.1 _ he
    have hrad : ((L - 1 : ℕ) : ℝ) ≤ ((r + L : ℕ) : ℝ) := by
      exact_mod_cast (show L - 1 ≤ r + L by omega)
    apply hfar
    exact ⟨hb.1.trans hrad, hb.2.trans hrad⟩
  have hendC : γ.vertices (Fin.last n) ∉ C := fun h => hendS (hCS h)
  have hstartC : γ.vertices 0 ∈ C := by simpa only [γ.start] using hrootC
  obtain ⟨i, hiC, hlater⟩ := last_visit_index γ C hstartC hendC
  let x : Vertex := γ.vertices i.castSucc
  let y : Vertex := γ.vertices i.succ
  have hxC : x ∈ C := hiC
  have hyC : y ∉ C := hlater i.succ (by simp)
  have hopen : openAdj ω x y := by
    refine ⟨γ.adjacent i, ?_⟩
    apply hγ
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hxS : x ∈ S := hCS hxC
  have hyS : y ∉ S := by
    intro hy
    have hconn : ω ∈ RestrictedConnection S (0, 0) x := (Finset.mem_filter.mp hxC).2
    have hconn' : ω ∈ RestrictedConnection S (0, 0) y :=
      ⟨hroot, hy, hconn.2.2.tail ⟨hxS, hy, hopen⟩⟩
    exact hyC (Finset.mem_filter.mpr ⟨hy, hconn'⟩)
  have hboundary : (x, y) ∈ finiteSetBoundary S :=
    boundary_of_step S x y hxS hyS (γ.adjacent i)
  have hybox : y ∈ box (0, 0) (L : ℝ) := hscale.2.2 (x, y) hboundary
  have hfar' : γ.vertices (Fin.last n) ∉ box y (r : ℝ) :=
    transfer_outside y (γ.vertices (Fin.last n)) L r hybox hfar
  let δ := pathSuffix γ i.succ
  have hδopen : isOpenWalk ω δ := fun e he => hγ e (pathSuffix_edges_subset γ i.succ he)
  have hδavoid : ∀ j : Fin (n - i.succ.val + 1), δ.vertices j ∉ C := by
    intro j
    apply hlater ⟨i.succ.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    simp only [Fin.val_mk, Fin.val_succ]
    omega
  have hδfar : δ.vertices (Fin.last (n - i.succ.val)) ∉ box y (r : ℝ) := by
    rw [pathSuffix_last]
    exact hfar'
  refine Set.mem_iUnion.mpr ⟨(x, y), Set.mem_iUnion.mpr ⟨hboundary, ?_⟩⟩
  refine Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCS, hxC⟩
  · exact ⟨⟨rfl, hopen⟩, n - i.succ.val, δ, hδopen, hδavoid, hδfar⟩

end Q23.RepairPercolation.Exploration
#print axioms Q23.RepairPercolation.Exploration.scale_exists
#print axioms Q23.RepairPercolation.Exploration.last_cluster_exit_cover
